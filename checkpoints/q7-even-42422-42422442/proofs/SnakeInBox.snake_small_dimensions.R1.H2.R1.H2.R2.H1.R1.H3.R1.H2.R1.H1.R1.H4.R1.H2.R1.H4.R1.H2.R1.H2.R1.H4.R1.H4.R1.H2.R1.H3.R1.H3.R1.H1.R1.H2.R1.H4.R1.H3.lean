import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s40257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956300009) (lf 1152999578522812430) (lf 57349)) (node (lf 6509813785) (lf 131954482479132) (lf 6509813785) (lf 6509813785)) (node (lf 12819341483) (lf 100059853537308) (lf 12819341483) (lf 12819341483)) (node (lf 6510288921) (lf 950352990869733412) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432583) (lf 3326217) (lf 6936741473815424745508) (lf 84122371432583)) (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1116979577060327454) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1098994319501459506) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124972175) (lf 3547567) (lf 1071947978161717286) (lf 113810124972175)) (node (lf 105015105872015) (lf 810727104206766096) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772246155) (lf 1144013269854847028) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 6936723444023752441864) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 3277173) (lf 846774590507515954) (lf 117108257235077)) (node (lf 64325524299797) (lf 819738699360550936) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843385361) (lf 954875277631717452) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 7674584201973245181964) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1597579) (lf 2007261) (lf 9445471637450629873684) (lf 1597579)) (node (lf 352291) (lf 107213658521640) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 954873077803057180) (lf 4362575901) (lf 4362575901)) (node (lf 1007643) (lf 1153037514090479652) (lf 1007643) (lf 1007643))) (node (node (lf 7379454313395251101828) (lf 3359007) (lf 6936777502612443775012) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 131954482479200) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 954855485616947240) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1004417078730031164) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973581) (lf 3490125) (lf 1044928579018031146) (lf 1140973581)) (node (lf 35737416622097) (lf 7600977371862391160848) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 1144014369366474806) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 936823494652854280) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159251) (lf 3441023) (lf 1153024867290284088) (lf 12282159251)) (node (lf 1098981675319574676) (lf 9150539907251877609496) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1080978823225868432) (lf 1144046255204073568) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 66528306044981) (lf 9002776796880513089548) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 10000343173) (lf 1153061708313116862) (lf 1098959680723877908) (lf 10000343173)) (node (lf 1368103) (lf 1080959579020197934) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 1080980466318344220) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 122606955397162) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624500363) (lf 3424553) (lf 7674692301558441803812) (lf 13624500363)) (node (lf 4093992973) (lf 756683904920027152) (lf 4093992973) (lf 4093992973)) (node (lf 57729796874309) (lf 9372026945722454507560) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1153055659186454644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398537) (lf 3424599) (lf 9445615764733333897258) (lf 44533509398537)) (node (lf 11289650596080848748562) (lf 819738698689249304) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 100949364644899552838074382) (lf 927853678659469376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 8781505937789120135176) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118757524668552) (lf 878297595049787416) (lf 8781532987974186729532) (lf 118757524668552)) (node (lf 105015642742935) (lf 1144001175226662940) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 950349690724188172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205973) (lf 936825693676175372) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208302727) (lf 141304358969585) (lf 9445579723841686962196) (lf 11208302727)) (node (lf 127005875298439) (lf 112161125400640) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738222010417) (lf 8855247890182446678046) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 122608163455024) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112159649513604) (lf 3391797) (lf 9445804912619148918820) (lf 112159649513604)) (node (lf 61026184060943) (lf 6420223621556246741008) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035209) (lf 954858784957300782) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 666607514862911496) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 3178857) (lf 882808885621522480) (lf 12013707411)) (node (lf 31339638579221) (lf 756688304577249304) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 136347495694400) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084202577) (lf 666609713886167052) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 4228112399) (lf 100066497314844) (lf 9445777908613570691140) (lf 4228112399)) (node (lf 66524279136281) (lf 927837185984806940) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 116008006647822) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 9445777877827245113356) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445854497302812360920) (lf 8781496933888400261134) (lf 77978150488493595035746308)) (node (lf 1946361873) (lf 139651063988252) (lf 1946361873) (lf 1946361873)) (node (lf 12684976283) (lf 1080963973643681820) (lf 12684976283) (lf 12684976283)) (node (lf 16711885013) (lf 950357388916310052) (lf 16711885013) (lf 16711885013))) (node (node (lf 110511187370119) (lf 3162383) (lf 9002776810074652622884) (lf 110511187370119)) (node (lf 31338833158153) (lf 1080973874818842696) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 8855220874082240544808) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 116011227922488) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3260741) (lf 8560136018197622521894) (lf 96217938911367)) (node (lf 855780147877691534) (lf 900799095143661584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249052440094493458500) (lf 9150539922645040398388) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943819) (lf 765686706665242632) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087250813074) (lf 3408249) (lf 1153019369732112434) (lf 954862087250813074)) (node (lf 93091568025198314593222676) (lf 918817891968090136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858316945) (lf 9372026965513663807564) (lf 114912858316945) (lf 114912858316945)) (node (lf 17248952529) (lf 6272640659568023879692) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 1089541) (lf 140753864720572) (lf 6567806583544469602324) (lf 1089541)) (node (lf 1400995) (lf 1116985077504344104) (lf 1400995) (lf 1400995)) (node (lf 35738356211759) (lf 1144024264971190300) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810587) (lf 122606686961702) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3490079) (lf 8781451909986754379812) (lf 1138699)) (node (lf 127554691580040) (lf 139651063988320) (lf 127554691580040) (lf 127554691580040)) (node (lf 6912860231) (lf 1144006672785080360) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 1071979319478042684) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3440975) (lf 9002812842170206535722) (lf 26939175854089)) (node (lf 3288670225) (lf 927820694518611984) (lf 3288670225) (lf 3288670225)) (node (lf 14832738501) (lf 927841585239539766) (lf 14832738501) (lf 14832738501)) (node (lf 110621361578709332567834670) (lf 7674647250169005228040) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1253401) (lf 878285499884830736) (lf 1153029265336860728) (lf 1253401)) (node (lf 1499191) (lf 756691601501437980) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 1004393985495842824) (lf 1990867) (lf 1990867)) (node (lf 112434528969722038816768052) (lf 846753699786522636) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 11074117765) (lf 70927023808625) (lf 7674647256766074994708) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 1144021519413788718) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325151) (lf 139646433230876) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 1004406082405629994) (lf 1810637) (lf 1810637))) (node (node (lf 1946296333) (lf 3359023) (lf 9445579732637779984420) (lf 1946296333)) (node (lf 4093943821) (lf 79169132396560) (lf 4093943821) (lf 4093943821)) (node (lf 99135754527527676485877828) (lf 819750796135940142) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 6272523563778688778248) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697059465) (lf 3391835) (lf 9445831937515448074282) (lf 114908697059465)) (node (lf 12282405043) (lf 927825091356753944) (lf 12282405043) (lf 12282405043)) (node (lf 131405532717255) (lf 1117004865827602496) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452463) (lf 9445615746041636225032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671579275) (lf 900827138058944536) (lf 8781587031169715273788) (lf 10671579275)) (node (lf 1107989974220161174) (lf 92363272028188) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974937) (lf 116007872364556) (lf 974937) (lf 974937)) (node (lf 16443547829) (lf 7010609501709550452748) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 9445777882225291624468) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 116559171977280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8657575997) (lf 918821190502973470) (lf 8657575997) (lf 8657575997)) (node (lf 1876163) (lf 122609505796144) (lf 1876163) (lf 1876163))) (node (node (lf 17043571204103) (lf 3424567) (lf 91263223595046) (lf 17043571204103)) (node (lf 61027123585067) (lf 7527028265980833103888) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560226109437932765320) (lf 9150666020136072118318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 6125057697579801018376) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 15944596496403) (lf 3342697) (lf 1098981670956531760) (lf 15944596496403)) (node (lf 64325524299827) (lf 9150341748868272947224) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523123217) (lf 1144050653250650176) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926084153393) (lf 7010429357724455305228) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 105014031999119) (lf 4496818204) (lf 105014031999119) (lf 105014031999119)) (node (lf 31339638497305) (lf 1116988373152940060) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826967) (lf 1153037512614084622) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 6936714440123032567822) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1335429) (lf 1153058410315186392) (lf 738671705970737172) (lf 1335429)) (node (lf 6509797393) (lf 900809546275553310) (lf 6509797393) (lf 6509797393)) (node (lf 104466222563498) (lf 113254932676636) (lf 104466222563498) (lf 104466222563498)) (node (lf 16711884953) (lf 950362886474530852) (lf 16711884953) (lf 16711884953))) (node (node (lf 92919001325701) (lf 3277077) (lf 846766893926055972) (lf 92919001325701)) (node (lf 57728186064937) (lf 1080976073842098252) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 9150395800859894513704) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908965) (lf 134154579509304) (lf 1908965) (lf 1908965))) (node (node (lf 6420178585566483398790) (lf 3375433) (lf 7674728331454972461094) (lf 6420178585566483398790)) (node (lf 1071961176664227982) (lf 79171280175120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12249052438445024641036) (lf 9372062981116543303732) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175161549) (lf 7674611221371986198536) (lf 16175161549) (lf 16175161549))) (node (node (lf 1237015) (lf 3506553) (lf 9003056040948131495986) (lf 1237015)) (node (lf 134702322573477) (lf 1080947480969347096) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 1144027563506270286) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577896691) (lf 6567806579146423091212) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630585349) (lf 115457138711704186634616894) (lf 7674611227969055965204) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 819750794189783086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823350956079) (lf 1117004865827602460) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728667) (lf 950362886608748582) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3309861) (lf 855774093315080228) (lf 9597722763)) (node (lf 15772016811) (lf 1144050657881211000) (lf 15772016811) (lf 15772016811)) (node (lf 15503794375) (lf 918826689403387944) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1153037515701092412) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 3375445) (lf 1098971775351849002) (lf 1140957193)) (node (lf 7583703057) (lf 1116971880478933008) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1144014369366736950) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 1152996279987929096) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3825410057) (lf 819744752043212816) (lf 1153052355081388088) (lf 3825410057)) (node (lf 65424767508519) (lf 86865713807388) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 116007603994632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 1044912086343614476) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13221798021) (lf 70927023743041) (lf 936830091722686484) (lf 13221798021)) (node (lf 96218610196615) (lf 100066497396790) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200551768223) (lf 6715371534432717832222) (lf 140200551768223) (lf 140200551768223)) (node (lf 778271) (lf 1044951123436044330) (lf 778271) (lf 778271))) (node (node (lf 5167620109) (lf 3522863) (lf 8560172045895129923620) (lf 5167620109)) (node (lf 34637904994347) (lf 954842291477118992) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485861384) (lf 927837185984954414) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 7674476113383164837896) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 936828446616682632) (lf 3440993) (lf 1153019369732063280) (lf 936828446616682632)) (node (lf 16308936883) (lf 1116976278524887064) (lf 16308936883) (lf 16308936883)) (node (lf 8781650092566125297862) (lf 1080977167783411776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 9445777875628221857800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4093878299) (lf 1080971123154092056) (lf 9445777904215524180028) (lf 4093878299)) (node (lf 35737953558581) (lf 954855485616750620) (lf 35737953558581) (lf 35737953558581)) (node (lf 974871) (lf 1004406080392364044) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 8781496932788888633356) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1122313) (lf 3293443) (lf 747687701855387684) (lf 1122313)) (node (lf 31338833174565) (lf 6442999872) (lf 31338833174565) (lf 31338833174565)) (node (lf 8657575985) (lf 1080950779504230430) (lf 8657575985) (lf 8657575985)) (node (lf 1892547) (lf 134154579509296) (lf 1892547) (lf 1892547))) (node (node (lf 81605370723237347941498886) (lf 3178809) (lf 1044926379994775590) (lf 81605370723237347941498886)) (node (lf 91277957943850287122137102) (lf 9150341744470226436112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 819754094670823476) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 738665109437841416) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3375473) (lf 1044942872669356080) (lf 46732801187861)) (node (lf 33538930286629) (lf 8855220865286147522584) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395977) (lf 9371864833728054919240) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577380161132323209264) (lf 9445399575458545303564) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 999903581552427150) (lf 112163272884252) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 66524816023593) (lf 900818886352863260) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 122605479002132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621024313) (lf 78069084061710) (lf 70926621024313) (lf 70926621024313))))) (node (node (node (node (lf 1335431) (lf 2105589) (lf 7231862348601457147924) (lf 1335431)) (node (lf 6510092313) (lf 86867861594142) (lf 6510092313) (lf 6510092313)) (node (lf 104465551409306) (lf 136347495432220) (lf 104465551409306) (lf 104465551409306)) (node (lf 1007709) (lf 1044957720103157796) (lf 1007709) (lf 1007709))) (node (node (lf 110512261177481) (lf 3440925) (lf 1044925280483147812) (lf 110512261177481)) (node (lf 89464347826477860678565896) (lf 116559172075604) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7822338331541218279556) (lf 9150404808059149271080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007269) (lf 950363987596787772) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581174406) (lf 3375437) (lf 846770192460939306) (lf 7600842271574581174406)) (node (lf 7583703087) (lf 7527172381168909221904) (lf 7583703087) (lf 7583703087)) (node (lf 13758980293) (lf 954863182198341686) (lf 13758980293) (lf 13758980293)) (node (lf 1974477) (lf 74770549178376) (lf 1974477) (lf 1974477))) (node (node (lf 10671562903) (lf 3416479) (lf 882808885621522488) (lf 10671562903)) (node (lf 134702859460757) (lf 9150485864056349065240) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080978823360118984) (lf 1144030862041153620) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007157) (lf 7231889365801174908940) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 141304358887615) (lf 81367618945044) (lf 2483200005)) (node (lf 1026919682362613922) (lf 900827139535339566) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216672799) (lf 1080977167783411740) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1044951123167608870) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403045515) (lf 3227943) (lf 1098968476816965668) (lf 10403045515)) (node (lf 4094042155) (lf 684626312492679184) (lf 4094042155) (lf 4094042155)) (node (lf 15503777927) (lf 1080956277062631464) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 1099005866588143720) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957261) (lf 3490133) (lf 8560136020396645777450) (lf 5435957261)) (node (lf 62126769446929) (lf 711652306021744664) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644900102929465414) (lf 109957605818432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058031) (lf 8560136001704948105224) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972861642219094152) (lf 107212048171024) (lf 8560145037491505184828) (lf 972861642219094152)) (node (lf 93696104730989123407855638) (lf 954849988058529820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 950373879711924232) (lf 134705007206549) (lf 134705007206549)) (node (lf 134706483601589) (lf 9002812825677532119052) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2617368583) (lf 70926620958785) (lf 7231970434992514236436) (lf 2617368583)) (node (lf 127004935774343) (lf 107214598307894) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356228145) (lf 783713200876404766) (lf 35738356228145) (lf 35738356228145)) (node (lf 8657838161) (lf 116010422517808) (lf 8657838161) (lf 8657838161))) (node (node (lf 79174300680324) (lf 3162419) (lf 9002947946860493013028) (lf 79174300680324)) (node (lf 26941189316623) (lf 1143993478645252112) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 1116988373153087534) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 7674485120582419595272) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422724115) (lf 3195235) (lf 127550328602672) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 7379409281792660979736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092016033906830) (lf 1080980466318344256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 6936615359831718608908) (lf 1974385) (lf 1974385))) (node (node (lf 33537050976269) (lf 92369915805724) (lf 9445669818923978719294) (lf 33537050976269)) (node (lf 35737953558569) (lf 1144006672784883740) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777863) (lf 1153044109549633548) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 9445615748240659480588) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79790579942186610048679940) (lf 3178761) (lf 9445480653445977653284) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 136350381572160) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 918821191845249054) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 122607492333618) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365063) (lf 3375425) (lf 855775192826708006) (lf 87420906365063)) (node (lf 131403384971431) (lf 8855220860888101011472) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 954862082686713908) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 8560027915313891016712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 1099005860212703280) (lf 83418980840616371656237060)) (node (lf 64325255864357) (lf 7379508360984463310872) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 1117002666804510792) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577380161131920359472) (lf 738667308461096972) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 4362330141) (lf 116561319460892) (lf 4362330141) (lf 4362330141)) (node (lf 94300641436780481776877608) (lf 98962489376796) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8120901717) (lf 1098994317488193556) (lf 8120901717) (lf 8120901717)) (node (lf 113643491687329514818043960) (lf 855761998687174670) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))))) (node (node (node (node (node (lf 155653) (lf 141303956283625) (lf 7231970431693979353102) (lf 155653)) (node (lf 4362330129) (lf 136350381572124) (lf 4362330129) (lf 4362330129)) (node (lf 12819341467) (lf 900819985864507420) (lf 12819341467) (lf 12819341467)) (node (lf 8120901705) (lf 1004396186398179364) (lf 8120901705) (lf 8120901705))) (node (node (lf 92918464454791) (lf 3178765) (lf 7010528450110397169700) (lf 92918464454791)) (node (lf 31339370061861) (lf 927851487487967304) (lf 31339370061861) (lf 31339370061861)) (node (lf 55530505183301) (lf 1144001175227203614) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1099000916571226162) (lf 1876069) (lf 1876069))) (node (node (lf 113811198713999) (lf 3178821) (lf 1153012772662345766) (lf 113811198713999)) (node (lf 131404458746023) (lf 819734301314039824) (lf 131404458746023) (lf 131404458746023)) (node (lf 8634004080183119200394) (lf 9150485879449511854132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958123) (lf 7674593206973476683784) (lf 1958123) (lf 1958123))) (node (node (lf 117110136316053) (lf 3309941) (lf 936846584397103154) (lf 117110136316053)) (node (lf 64324987297813) (lf 819738701508034584) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 1080976068271931468) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 8560027917512914272268) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1335443) (lf 2007229) (lf 747678905762365460) (lf 1335443)) (node (lf 417827) (lf 92369916264488) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 109957605818396) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 1153044111160246308) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793297612932) (lf 3408159) (lf 7010564478907416199204) (lf 7379454317793297612932)) (node (lf 92919873962120) (lf 136350381572192) (lf 92919873962120) (lf 92919873962120)) (node (lf 5302198343) (lf 92365419708456) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 1044951124644003900) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3539277) (lf 1098971775351783466) (lf 26939175854093)) (node (lf 62126769446959) (lf 918813495263854608) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832771277) (lf 7527172402059630149686) (lf 14832771277) (lf 14832771277)) (node (lf 69826572574767) (lf 1044909887320358920) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 3473791) (lf 1044939574134423608) (lf 10671546503)) (node (lf 1098977826827436180) (lf 1080947480969609240) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 1144050653250650208) (lf 696403) (lf 696403)) (node (lf 66528305913909) (lf 9445498654650347634700) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11074084997) (lf 9445881518900173848766) (lf 1153002877057630228) (lf 11074084997)) (node (lf 30239724216359) (lf 1080971124630487086) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 1144030862041055260) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 950357389318963242) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3457321) (lf 8560136017098110894116) (lf 7453250302387237781643)) (node (lf 4094042149) (lf 783705503086903312) (lf 4094042149) (lf 4094042149)) (node (lf 44535120437257) (lf 810743594733699118) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1153055659991761012) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3473751) (lf 9445669807928862441514) (lf 5436219409)) (node (lf 11289920813158069854242) (lf 83567178907672) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 131405666967755) (lf 954875276826345536) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485231) (lf 9002866866674037407752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 878301993096364056) (lf 9002893916859104002108) (lf 1269787)) (node (lf 135802505322663) (lf 783718697226534940) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 1004392886252634124) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641205941) (lf 1044912086343680012) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13355786375) (lf 17249018097) (lf 9445588731040941719572) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 112163272884288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575929) (lf 819741997895434270) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 116011630624816) (lf 1892581) (lf 1892581))) (node (node (lf 112159850864772) (lf 3506485) (lf 9445831934216913190948) (lf 112159850864772)) (node (lf 34637770743847) (lf 6715371526736136437776) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906121) (lf 1080959575597514798) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 6936642379230459625480) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013756563) (lf 3211625) (lf 936852081955274800) (lf 12013756563)) (node (lf 64325255864371) (lf 7379454317788934766616) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523155985) (lf 139646433230912) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084202545) (lf 6567707499954620760076) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 86441664369572064459407374) (lf 107214597963804) (lf 9445777915210640457808) (lf 86441664369572064459407374)) (node (lf 35737953542185) (lf 954858784151683100) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728663) (lf 950362884998135822) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 9445804899425009385484) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1106053) (lf 1153058410315284712) (lf 9445579720543152078862) (lf 1106053)) (node (lf 4362313753) (lf 810737553727979550) (lf 4362313753) (lf 4362313753)) (node (lf 12819259563) (lf 1144014369366392860) (lf 12819259563) (lf 12819259563)) (node (lf 14564368537) (lf 1004400584444756004) (lf 14564368537) (lf 14564368537))) (node (node (lf 84122371432581) (lf 3293455) (lf 9445498667844487168036) (lf 84122371432581)) (node (lf 57728185999397) (lf 927853686511222860) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 9371729708147047514152) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 127550328823864) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955783) (lf 3293509) (lf 8781496947082539794470) (lf 113810124955783)) (node (lf 1071961176664260774) (lf 918813493921579024) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 1080962874132398132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 765686707202113544) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 9002857882564526833714) (lf 7822230218758660702340)) (node (lf 103915996995749) (lf 927825091357048856) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595529) (lf 954876377143345230) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011731804368) (lf 747674507178983436) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 872488965) (lf 2089087) (lf 765693304271880212) (lf 872488965)) (node (lf 1466531) (lf 1144021519011135528) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 927853678659469340) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 950357389050527782) (lf 1827019) (lf 1827019))) (node (node (lf 1006739467) (lf 3178789) (lf 9002812838871671652388) (lf 1006739467)) (node (lf 127554691563656) (lf 1117024662070427760) (lf 127554691563656) (lf 127554691563656)) (node (lf 5302181895) (lf 7527172394363048755240) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 1098994320172548156) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3457359) (lf 9445534699940041080874) (lf 44531361898505)) (node (lf 7583703081) (lf 8855364976076177129488) (lf 7583703081) (lf 7583703081)) (node (lf 13758931085) (lf 954863183003811894) (lf 13758931085) (lf 13758931085)) (node (lf 110620845065368920025317422) (lf 846751500763332616) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677893641) (lf 89619861569552) (lf 1044949469739221048) (lf 1677893641)) (node (lf 34638441930803) (lf 783713199668314140) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728659) (lf 950352988990685192) (lf 1728659) (lf 1728659)) (node (lf 13724904574675183108148) (lf 855760899175481356) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221601413) (lf 70927023808609) (lf 9002812830075578630164) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 98966985769012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015642808479) (lf 1117024657037197340) (lf 105015642808479) (lf 105015642808479)) (node (lf 794719) (lf 950363986388828202) (lf 794719) (lf 794719))) (node (node (lf 42333143965709) (lf 3440943) (lf 7231979450987862016036) (lf 42333143965709)) (node (lf 1351112876781502476) (lf 900799095143366672) (lf 1351112876781502476) (lf 1351112876781502476)) (node (lf 99135164195684672269221896) (lf 9150404811357684154414) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 630578717843881992) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697043081) (lf 3318163) (lf 97860293378096) (lf 114908697043081)) (node (lf 100617462112403) (lf 954846689523630104) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 1144026463994478656) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 8560226073697495678984) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1302683) (lf 918841536568459288) (lf 9445669817824467091516) (lf 1302683)) (node (lf 1107986125593821334) (lf 900812289282998300) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729111) (lf 122604942131212) (lf 729111) (lf 729111)) (node (lf 16443416757) (lf 7231970430594467725324) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 9445831925420820168724) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 116561319460928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 927828389891932190) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 127557509644336) (lf 1876131) (lf 1876131))) (node (node (lf 43433863553039) (lf 3473719) (lf 846767993437683750) (lf 43433863553039)) (node (lf 61026049810447) (lf 7600815242275805528080) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262138234951729288) (lf 9372026949020989390894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 6272631650169745866760) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004497941) (lf 3162479) (lf 1153024867290284080) (lf 29139004497941)) (node (lf 29140480991253) (lf 6715398552731947221016) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192783) (lf 7600977402648716738632) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 7231790286609372577804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999886538786652302) (lf 13086752796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 66524279119913) (lf 1144009971319816220) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023623) (lf 950350790772703252) (lf 2023623) (lf 2023623)) (node (lf 70926621122665) (lf 9445471634152094990350) (lf 70926621122665) (lf 70926621122665))))) (node (node (node (node (lf 1597573) (lf 1153058410180968664) (lf 6567779561946705330196) (lf 1597573)) (node (lf 6510092317) (lf 927831144039825438) (lf 6510092317) (lf 6510092317)) (node (lf 104466222563482) (lf 116553870213148) (lf 104466222563482) (lf 104466222563482)) (node (lf 1117012018828214424) (lf 1004406082002976804) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 110511187370117) (lf 3293461) (lf 855774093315014692) (lf 110511187370117)) (node (lf 57727649128457) (lf 1144026468625399884) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 819747495453573160) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 134155384815672) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600770206283894702214) (lf 3408201) (lf 8560226090190170095654) (lf 7600770206283894702214)) (node (lf 3288719401) (lf 1080943082922835984) (lf 3288719401) (lf 3288719401)) (node (lf 12249052440094493409292) (lf 900819985864589366) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1925325) (lf 8560054936911655288840) (lf 1925325) (lf 1925325))) (node (node (lf 3691192343) (lf 3539321) (lf 9445777898717966041138) (lf 3691192343)) (node (lf 134702322573461) (lf 1116976278525181976) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 9372026966613175435342) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 765688906225369100) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 115457138711704186097745982) (lf 9002776801278559600660) (lf 1409392645)) (node (lf 99517145063557) (lf 878301994572759086) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823350956063) (lf 1144026463994478620) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 1004406082137194534) (lf 1663131) (lf 1663131))) (node (node (lf 10403029131) (lf 3326245) (lf 882795691481956388) (lf 10403029131)) (node (lf 15771984011) (lf 684626310076760080) (lf 15771984011) (lf 15771984011)) (node (lf 13490512007) (lf 8855355982071061905448) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1153024867290570812) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175837705) (lf 3391829) (lf 1153014971685601322) (lf 26939175837705)) (node (lf 35737416572945) (lf 1143993478645809168) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523106831) (lf 918844280247222336) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192090799) (lf 7010609499510527197192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84122774184073) (lf 89619861864464) (lf 1153055653616320568) (lf 84122774184073)) (node (lf 34638307680295) (lf 900806791724777500) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 122604673761288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 1098955282677366796) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 7231862348606289805445) (lf 70927023611969) (lf 1071938082557067284) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 107214598045750) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019320927797406) (lf 756691603112132638) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1827023) (lf 1071972721200316458) (lf 1827023) (lf 1827023))) (node (node (lf 81000833945388945089052676) (lf 3178801) (lf 9445615761434799013924) (lf 81000833945388945089052676)) (node (lf 26941189349391) (lf 79171279880208) (lf 26941189349391) (lf 26941189349391)) (node (lf 110514274869385) (lf 954858784151830574) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205353373736) (lf 9445363544462503018504) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114358941237388) (lf 3473761) (lf 103358120001584) (lf 114358941237388)) (node (lf 133602810945683) (lf 1143997876691763224) (lf 133602810945683) (lf 133602810945683)) (node (lf 8191291231262545068174) (lf 1117005965339246656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 9445831918823750402056) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1946329101) (lf 1144021517937393688) (lf 9445804925813288452156) (lf 1946329101)) (node (lf 31339772813353) (lf 92365419511836) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038938879508502) (lf 950367282910494732) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 9002857861673805905932) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 6936723459416915230756) (lf 40133852274697)) (node (lf 22542605918217) (lf 13087014976) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288241712) (lf 1116979577060065310) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 140751649374256) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365067) (lf 3277113) (lf 1071947978161651750) (lf 87420906365067)) (node (lf 91277957943849737030778894) (lf 9371702673355143708688) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302231115) (lf 9150404814656219037748) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 6936714436824497684488) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83417800140907063963435012) (lf 3408241) (lf 1153029265336860720) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 9150368770466037219352) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418185) (lf 927851480844189768) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 6272631652368769122316) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8191210140077751713934) (lf 113260637044764) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 66524816023577) (lf 918833285130780700) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 116008409301012) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 846754799298150414) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 1597575) (lf 17248985277) (lf 7674584206371291693076) (lf 1597575)) (node (lf 6510092305) (lf 107212987695134) (lf 6510092305) (lf 6510092305)) (node (lf 1548349) (lf 139646432968732) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 1071972720797663268) (lf 1007699) (lf 1007699))) (node (node (lf 110512261243017) (lf 3473693) (lf 1098968476816900132) (lf 110512261243017)) (node (lf 92919941079177) (lf 116561319559252) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 900812289283194920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876165) (lf 950367286131720252) (lf 1876165) (lf 1876165))) (node (node (lf 7600842271574514024582) (lf 3391821) (lf 855777391849898026) (lf 7600842271574514024582)) (node (lf 35737416622121) (lf 900799096754339856) (lf 35737416622121) (lf 35737416622121)) (node (lf 112713566560397) (lf 100062001102902) (lf 112713566560397) (lf 112713566560397)) (node (lf 1876173) (lf 846751500763267080) (lf 1876173) (lf 1876173))) (node (node (lf 10268893319) (lf 3359103) (lf 936852081955274808) (lf 10268893319)) (node (lf 134702322458773) (lf 918817893310365720) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 9372026969911710318676) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528306159701) (lf 7674611223571009454092) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630683653) (lf 140204310388927) (lf 846758097833033748) (lf 4630683653)) (node (lf 1026913085091496068) (lf 918841538044854318) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216607263) (lf 1117005965339246620) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 1098994318696153126) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3260711) (lf 1153011673150717988) (lf 11476787339)) (node (lf 3288686605) (lf 684626314640162832) (lf 3288686605) (lf 3288686605)) (node (lf 8486430125394151096454) (lf 1116985074618466344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1153049062116687976) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 3539285) (lf 8781496949281563050026) (lf 44533509398541)) (node (lf 91882494649641645491159056) (lf 756688302966538264) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 100948774286038799349235726) (lf 1080973869248479296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 8781496930589865377800) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118757524684948) (lf 1080971122617221136) (lf 9445588753031174275132) (lf 118757524684948)) (node (lf 93696104730989123407757334) (lf 86867861291036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1004417075240370184) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 9445534683447366664204) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2617434119) (lf 70926084087873) (lf 8560136008302017871892) (lf 2617434119)) (node (lf 100617059360903) (lf 1144021519950659638) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592313) (lf 783713203023888414) (lf 4362592313) (lf 4362592313)) (node (lf 106390194929471084095537232) (lf 14160429104) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 918813498284261508) (lf 3195187) (lf 9445669804630327558180) (lf 918813498284261508)) (node (lf 61026184060967) (lf 6198817656675055681552) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 1144009971319963694) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 9445372551661757775880) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422740499) (lf 3260771) (lf 134148203675696) (lf 3422740499)) (node (lf 1482805) (lf 711652310450946072) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1117009263874179136) (lf 1712209) (lf 1712209)) (node (lf 70926084202601) (lf 7674485122781442850828) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 85837127663780156267462668) (lf 95668450738204) (lf 9445831948510564352062) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 810743593928343580) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023641) (lf 950350790370050062) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 8560226075896518934540) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 765702099828031524) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 136352529055808) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 927828391100006430) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 950362887414054962) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387271) (lf 3408193) (lf 882796790993584166) (lf 96216999387271)) (node (lf 105015105904783) (lf 9150368766067990708240) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980235) (lf 98962489475124) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 9445471630853560107016) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516071190675) (lf 3506545) (lf 1153049056546455600) (lf 99516071190675)) (node (lf 64325255864341) (lf 7822230218754297856024) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 1144024264971386952) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194345) (lf 6936714439023520940044) (lf 16175194345) (lf 16175194345))) (node (node (lf 6509813789) (lf 10939531292) (lf 6509813789) (lf 6509813789)) (node (lf 94300641405253634983526424) (lf 1080962874132037660) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973385241) (lf 1153037513016737812) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 936826793187803150) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))))) (node (node (node (node (node (lf 286725) (lf 136905641238745) (lf 7674692289463813898254) (lf 286725)) (node (lf 6509813777) (lf 136352529055772) (lf 6509813777) (lf 6509813777)) (node (lf 12685041835) (lf 954863182198259740) (lf 12685041835) (lf 12685041835)) (node (lf 5973286937) (lf 116009482977316) (lf 5973286937) (lf 5973286937))) (node (node (lf 110510650499207) (lf 3195149) (lf 7674611236765148987428) (lf 110510650499207)) (node (lf 26940786647049) (lf 954873085252239432) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 783718698434543656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 116011093688376) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3195205) (lf 7231970444888118886438) (lf 96217938911371)) (node (lf 131403384938639) (lf 819734303461523472) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 927840485727911988) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 8560036922513145774088) (lf 1925323) (lf 1925323))) (node (node (lf 810731505810817156) (lf 3252619) (lf 1044932977064607794) (lf 810731505810817156)) (node (lf 93089501971846011145191444) (lf 9150404799263056248856) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912858317001) (lf 1117004865827766348) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248952553) (lf 9002749775282748817420) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1597587) (lf 16443482301) (lf 6936723450620822208532) (lf 1597587)) (node (lf 1351843) (lf 107213658783784) (lf 1351843) (lf 1351843)) (node (lf 1548469) (lf 1080973869248479260) (lf 1548469) (lf 1548469)) (node (lf 1810643) (lf 950352991003951142) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793767399558) (lf 3440927) (lf 7231925407792333471780) (lf 7379454317793767399558)) (node (lf 127554691580068) (lf 136352529055840) (lf 127554691580068) (lf 127554691580068)) (node (lf 6912811079) (lf 1080956277062369320) (lf 6912811079) (lf 6912811079)) (node (lf 1892455) (lf 1044957721713770556) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3359055) (lf 1153014971685535786) (lf 44531361898509)) (node (lf 62125695688721) (lf 8855355968876922372112) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510062301325) (lf 900819987475267638) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856700463) (lf 1071931485487235080) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282224791) (lf 3506559) (lf 1071961172301299768) (lf 12282224791)) (node (lf 9002857884217955877012) (lf 1116976278525444120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745107) (lf 9372063014101892137072) (lf 1745107) (lf 1745107)) (node (lf 64328208916533) (lf 801717702841729036) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 13221568645) (lf 1148553160883421374) (lf 801722101290909716) (lf 13221568645)) (node (lf 56628540153895) (lf 1116988376039227438) (lf 56628540153895) (lf 56628540153895)) (node (lf 12819226783) (lf 131948912312348) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 116009885696042) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3391789) (lf 8781496945983028166692) (lf 1155085)) (node (lf 3288637453) (lf 810727101253779472) (lf 3288637453) (lf 3288637453)) (node (lf 57729259970569) (lf 810743596881182766) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 5239505895649074839560) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79724190736521) (lf 3490135) (lf 9445777894319919530026) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 900803493189877784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858300559) (lf 112156629106752) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407411798191) (lf 9445588724443871952904) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 2080612379) (lf 89620398735384) (lf 9445615774628938547260) (lf 2080612379)) (node (lf 855784546461073558) (lf 810740295393411100) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002017000365523092) (lf 950352989259120652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641074869) (lf 1098955282677432332) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 10134610055) (lf 141304291852528) (lf 9002947938064399990804) (lf 10134610055)) (node (lf 8486322024707362447522) (lf 113260637044800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 70922862567481) (lf 819742000042917918) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925349) (lf 122608700391472) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3522869) (lf 765703199339659302) (lf 1171471)) (node (lf 25841409253391) (lf 756683906530738192) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 1116988373153349678) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388457) (lf 7674512142180183867400) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 1044938474622779440) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 7822176175558769311768) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412361) (lf 1117024657037197376) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 666609714423037964) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 87421577519247) (lf 4295254044) (lf 9445804936808404729936) (lf 87421577519247)) (node (lf 35737953542169) (lf 95663954444316) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827015) (lf 1004406080526581774) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 9445831921022773657612) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138821) (lf 1153058410315284696) (lf 9445669792535699652622) (lf 1138821)) (node (lf 6509797401) (lf 89620801388574) (lf 6509797401) (lf 6509797401)) (node (lf 12819194011) (lf 109955995140124) (lf 12819194011) (lf 12819194011)) (node (lf 16711885001) (lf 116009483042852) (lf 16711885001) (lf 16711885001))) (node (node (lf 92918464454789) (lf 3178773) (lf 801730896981262372) (lf 92918464454789)) (node (lf 57727112224777) (lf 112163273048140) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 810740296198815784) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 127557509644344) (lf 7852564517) (lf 7852564517))) (node (node (lf 113811198697607) (lf 3342661) (lf 9445579733737291612198) (lf 113811198697607)) (node (lf 1071952929991475342) (lf 927820693310537744) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12248998395249496195084) (lf 1116991671688233012) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15772246187) (lf 6936741458422261956616) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087049461892) (lf 3449251) (lf 9445579740334361378866) (lf 954862087049461892)) (node (lf 103915996995733) (lf 954846689523925016) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912858284177) (lf 1080977167783559246) (lf 114912858284177) (lf 114912858284177)) (node (lf 1990771) (lf 6936723446222775697420) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409359877) (lf 70927023726655) (lf 6936741465019331723284) (lf 1409359877)) (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 69823350956087) (lf 954875276826345500) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 116009617260582) (lf 1826971) (lf 1826971))) (node (node (lf 2885787659) (lf 3195173) (lf 9445534696641506197540) (lf 2885787659)) (node (lf 1400875) (lf 1144046257687216240) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 900812290893873192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1099000917242314812) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288473615) (lf 3490127) (lf 846770192461004842) (lf 3288473615)) (node (lf 4362477585) (lf 954842292282884112) (lf 4362477585) (lf 4362477585)) (node (lf 14832738445) (lf 1080963973644025910) (lf 14832738445) (lf 14832738445)) (node (lf 110621361574202983892762670) (lf 936823494652919816) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3825410069) (lf 107212047613968) (lf 1098992666072973368) (lf 3825410069)) (node (lf 31339772796967) (lf 810734797835190300) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 116007603929096) (lf 1744981) (lf 1744981)) (node (lf 13724918087123332661300) (lf 882782497342357516) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 11074183301) (lf 70927023808577) (lf 9445534687845413175316) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 107214463828020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833775) (lf 1144046255204073500) (lf 140200551833775) (lf 140200551833775)) (node (lf 778319) (lf 950367284923760682) (lf 778319) (lf 778319))) (node (node (lf 5167521805) (lf 3457327) (lf 9445588739837034741796) (lf 5167521805)) (node (lf 1433647) (lf 918813493921284112) (lf 1433647) (lf 1433647)) (node (lf 99135754527523827993837576) (lf 900815587818078254) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820840) (lf 630578718380752904) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 79724123619464) (lf 3375457) (lf 846774590507466800) (lf 79724123619464)) (node (lf 133602945179827) (lf 83569326391320) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532717199) (lf 954876376337989696) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 8781587002582412951560) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269907) (lf 89620398997528) (lf 8781695117560772362300) (lf 1269907)) (node (lf 1107989974220062870) (lf 918826688060915740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974919) (lf 116007872430092) (lf 974919) (lf 974919)) (node (lf 9150688575524852891828) (lf 7674692288364302270476) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 13356032135) (lf 3260675) (lf 747687701318516772) (lf 13356032135)) (node (lf 1384489) (lf 6442975267) (lf 1384489) (lf 1384489)) (node (lf 70922862534705) (lf 954849988058808350) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 127558314950704) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3506487) (lf 855775192826642470) (lf 43433863667727)) (node (lf 34637770711055) (lf 756683908678221840) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769480) (lf 9372062977818008420398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 738665108900970504) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46731190542357) (lf 3285391) (lf 1153025966801928240) (lf 46731190542357)) (node (lf 64324987412517) (lf 783709902341521432) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412305) (lf 918844281589432392) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926083956785) (lf 7674512144379207122956) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 999903581552459926) (lf 109962102112284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 66524279119897) (lf 819754091852234780) (lf 66524279119897) (lf 66524279119897)) (node (lf 1630359) (lf 950352989795991572) (lf 1630359) (lf 1630359)) (node (lf 70926621122617) (lf 6936723447322287325198) (lf 70926621122617) (lf 70926621122617))))) (node (node (node (node (lf 1138823) (lf 8523833459) (lf 738671706507608084) (lf 1138823)) (node (lf 4362280977) (lf 86867861331998) (lf 4362280977) (lf 4362280977)) (node (lf 104466222497946) (lf 6442975260) (lf 104466222497946) (lf 104466222497946)) (node (lf 761939) (lf 1004417077119418404) (lf 761939) (lf 761939))) (node (node (lf 92919001391241) (lf 3375389) (lf 882795691481890852) (lf 92919001391241)) (node (lf 57728185999369) (lf 113260637192270) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 7527091329569755938856) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 140751649374264) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600842263877932630150) (lf 3424585) (lf 801734195516145706) (lf 7600842263877932630150)) (node (lf 4362477615) (lf 1116971880478670864) (lf 4362477615) (lf 4362477615)) (node (lf 14027432139) (lf 918834384642506806) (lf 14027432139) (lf 14027432139)) (node (lf 1974501) (lf 8781415865796572561416) (lf 1974501) (lf 1974501))) (node (node (lf 3691241495) (lf 3187075) (lf 9445831941913494585394) (lf 3691241495)) (node (lf 103915996881045) (lf 1143997876692058136) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 1080980466318442580) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577880243) (lf 6936741460621285212172) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 115457138711701987074490430) (lf 9445498659048394145812) (lf 2483134469)) (node (lf 125906229469349) (lf 95668450885678) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638307647519) (lf 954876376337989660) (lf 34638307647519) (lf 34638307647519)) (node (lf 999920077649821850) (lf 950363986120392742) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 11476770955) (lf 3162407) (lf 936838887815708708) (lf 11476770955)) (node (lf 1053937981793255562) (lf 5829855753602429288464) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15503843527) (lf 927833888658145320) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1153044112770859068) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 3424597) (lf 7231970447087142141994) (lf 44531361882121)) (node (lf 62126769446953) (lf 9150666003643397701648) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028331806735) (lf 927851479636181056) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 7231970428395444469768) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119307280490633) (lf 107212047908880) (lf 7231979464182001549372) (lf 119307280490633)) (node (lf 93694038668630720082395158) (lf 918821190502694940) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 950362884595482632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 1152998479011119116) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1006706695) (lf 70926621089889) (lf 1098959680723943444) (lf 1006706695)) (node (lf 100616656707719) (lf 918841538581725238) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356260913) (lf 756691605259616286) (lf 35738356260913) (lf 35738356260913)) (node (lf 2089183) (lf 1098994318964588586) (lf 2089183) (lf 2089183))) (node (node (lf 112709673787531) (lf 3211569) (lf 8560226089090658467876) (lf 112709673787531)) (node (lf 61026184060971) (lf 1080943082922541072) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035271) (lf 95663954591790) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803303) (lf 639585917098639368) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114358941237384) (lf 3490145) (lf 104457765847088) (lf 114358941237384)) (node (lf 12282388627) (lf 6641539518842936737816) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297806) (lf 1144027563506122816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762097385646) (lf 639588116121894924) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4093878293) (lf 89620801110044) (lf 9445831947411052724284) (lf 4093878293)) (node (lf 31339772813337) (lf 1080956277062172700) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777875) (lf 1098994316951322636) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 9445579719443640451084) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 7674593222366639472676) (lf 40134926016521)) (node (lf 57727112241189) (lf 131952334995520) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 1144001175226941470) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 140752454680624) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387275) (lf 3211583) (lf 1153012772662280230) (lf 96216999387275)) (node (lf 105015105904807) (lf 783705504295010320) (lf 105015105904807) (lf 105015105904807)) (node (lf 7181295691) (lf 900818886352961588) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063176) (lf 7231862342004387381256) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83418980840614172431630340) (lf 3441009) (lf 1044949469739221040) (lf 83418980840614172431630340)) (node (lf 64325524332597) (lf 6715425574329711493144) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535388905489) (lf 8855365006862502707272) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577380161132323012656) (lf 738667307924226060) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 2080612377) (lf 113262784528412) (lf 2080612377) (lf 2080612377)) (node (lf 66524279021593) (lf 927840484519739420) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 950362885400789012) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955258445950943288) (lf 936826793187737614) (lf 113643749955258445950943288) (lf 113643749955258445950943288))))) (node (node (node (node (lf 1204363) (lf 2105565) (lf 8560027921910960783380) (lf 1204363)) (node (lf 303139) (lf 819747502097350696) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 918844280247222300) (lf 4362575925) (lf 4362575925)) (node (lf 1007691) (lf 1098994318561935396) (lf 1007691) (lf 1007691))) (node (node (lf 6198790635083801870468) (lf 3490077) (lf 1153011673150652452) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 1080980471888609364) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 918826688061112360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876133) (lf 1004410481660166204) (lf 1876133) (lf 1876133))) (node (node (lf 1187857) (lf 3440973) (lf 882798990016774186) (lf 1187857)) (node (lf 26941189333009) (lf 8855337954478412857360) (lf 26941189333009) (lf 26941189333009)) (node (lf 13758980237) (lf 1080963973643763766) (lf 13758980237) (lf 13758980237)) (node (lf 131957100675276) (lf 855758700152225800) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 12282175639) (lf 3383707) (lf 1044938474622779448) (lf 12282175639)) (node (lf 846776247694688404) (lf 927825092565123096) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1080978823360118928) (lf 9372062998708729348180) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 64329148440629) (lf 8560054939110678544396) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630814725) (lf 1153061708850118878) (lf 882786895388868628) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 95668451147822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11732417495893667069982) (lf 1144027563506122780) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321693) (lf 1153037514224697382) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624270987) (lf 3309863) (lf 7010609514903689986084) (lf 13624270987)) (node (lf 4093992997) (lf 8855121781696298680336) (lf 4093992997) (lf 4093992997)) (node (lf 1646665) (lf 1144006672785342504) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1153049062921994344) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473609) (lf 3359063) (lf 9002857878166480322602) (lf 3288473609)) (node (lf 1466419) (lf 783709901133414424) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1117002666804314176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 9445579717244617195528) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972861642219094152) (lf 89620398440472) (lf 7674728343549600366652) (lf 972861642219094152)) (node (lf 93696104730988573316399126) (lf 1080950779503951900) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 1044951121154342920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114389) (lf 846753699786588172) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4765048839) (lf 17249067257) (lf 8781496937186935144468) (lf 4765048839)) (node (lf 127005875364007) (lf 109962102112320) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592305) (lf 810734798640676894) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 14965735472) (lf 843877) (lf 843877))) (node (node (lf 918813498284261508) (lf 3277107) (lf 9003056033251550101540) (lf 918813498284261508)) (node (lf 34637904994319) (lf 711647910256951312) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595131529) (lf 900815589428756526) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 6051198663690790535176) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10134659219) (lf 3309923) (lf 140746078748720) (lf 10134659219)) (node (lf 33538930286643) (lf 6641584554839210524696) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523156041) (lf 1144030862041055296) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 9445372553860781031436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 107214061027356) (lf 8560226106682844512324) (lf 1302559)) (node (lf 66524816023607) (lf 95661806960668) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777815) (lf 950352989393338382) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 9445669791436188024844) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 79791760605869320014209030) (lf 3227913) (lf 6567806592340562624548) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 139648916504640) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 954849988864278558) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1004406082942500914) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431687) (lf 3440961) (lf 936839987327336486) (lf 113809185431687)) (node (lf 131404458746027) (lf 6715425569931664982032) (lf 131404458746027) (lf 131404458746027)) (node (lf 15772278987) (lf 1080962874132135988) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 747672308155727880) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117108257235091) (lf 3178869) (lf 1153052355081388080) (lf 117108257235091)) (node (lf 33538661720085) (lf 810731502253277208) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192777) (lf 927853679867445324) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952559) (lf 7010501415318493364236) (lf 17248952559) (lf 17248952559))) (node (node (lf 2080579601) (lf 13087014940) (lf 2080579601) (lf 2080579601)) (node (lf 94300641436780481642561560) (lf 1116991671687872540) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6510288969) (lf 950350791846445092) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955257345633878072) (lf 1044913185855307790) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))))) (node (node (node (node (node (lf 155655) (lf 141303956185305) (lf 8560136005003482988558) (lf 155655)) (node (lf 6510092319) (lf 139648916504604) (lf 6510092319) (lf 6510092319)) (node (lf 12685041819) (lf 100062001020956) (lf 12685041819) (lf 12685041819)) (node (lf 14564368585) (lf 122606552743972) (lf 14564368585) (lf 14564368585))) (node (node (lf 92919001325703) (lf 3244301) (lf 8560054952304818077732) (lf 92919001325703)) (node (lf 57727649128485) (lf 109964249792584) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 783718700582027304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 122608163455032) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124955787) (lf 3227973) (lf 7674692302657953431590) (lf 113810124955787)) (node (lf 131404458745999) (lf 9150404794865009737744) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 954862083492184116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925291) (lf 9445480638052814864392) (lf 1925291) (lf 1925291))) (node (node (lf 954846693886673028) (lf 3375481) (lf 1098976173398360114) (lf 954846693886673028)) (node (lf 93091568025198314593337364) (lf 900803493190172696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 1144026463994642508) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175145169) (lf 9445471633052583362572) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 7158066364012550996100) (lf 1810621) (lf 765693303735009300) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1080956280485314600) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1117002666804314140) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 116009617195046) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793767399556) (lf 3473695) (lf 7674647265562168016932) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 139648916504672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4899528711) (lf 1116985074618204200) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 1071972722408276028) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973577) (lf 3408207) (lf 801734195918815274) (lf 1140973577)) (node (lf 4362477609) (lf 9150503874056812068880) (lf 4362477609) (lf 4362477609)) (node (lf 14027432077) (lf 7600977392753112088630) (lf 14027432077) (lf 14027432077)) (node (lf 69826438094895) (lf 1152996279987863560) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159239) (lf 3539327) (lf 1153025966801928248) (lf 12282159239)) (node (lf 1098981675319459988) (lf 1143997876692320280) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728707) (lf 1004392885984198664) (lf 1728707) (lf 1728707)) (node (lf 13724918087124272316468) (lf 76969572433932) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 10000375941) (lf 2105473) (lf 6936777493816350752788) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1144009973803499566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325167) (lf 136347495694364) (lf 17114325167) (lf 17114325167)) (node (lf 1810645) (lf 950362886877184042) (lf 1810645) (lf 1810645))) (node (node (lf 1946263563) (lf 3506477) (lf 9002857874867945439268) (lf 1946263563)) (node (lf 4094042125) (lf 819734300642738192) (lf 4094042125) (lf 4094042125)) (node (lf 57729796874249) (lf 819750793988456494) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 5460866824533992112136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114908697059469) (lf 3359067) (lf 9445804915917683802154) (lf 114908697059469)) (node (lf 11289920812058490978322) (lf 918817891967795224) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 131405666967695) (lf 1080976068271767616) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 7674728314962298044424) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579283) (lf 107212584779800) (lf 8560226102284798001212) (lf 10671579283)) (node (lf 1107989974220161190) (lf 819747494782369820) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729159) (lf 1004396184787566604) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 1152998479011184652) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 9445669795834234535956) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 113262784528448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575921) (lf 900806791725056030) (lf 4362575921) (lf 4362575921)) (node (lf 1990885) (lf 116012436029488) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204107) (lf 3359031) (lf 6936741474914936373286) (lf 17043571204107)) (node (lf 61026049810471) (lf 7379454313390888255504) (lf 61026049810471) (lf 61026049810471)) (node (lf 7969930299079227113608) (lf 1144009971320225838) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 9445399573259522048008) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3309929) (lf 1071960072789655600) (lf 1220629)) (node (lf 33538661834773) (lf 756688306724732952) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434569) (lf 1144046255204073536) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926084153425) (lf 6936642381429482881036) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 105014032031887) (lf 10939269148) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524816023605) (lf 1080959575597105180) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023647) (lf 950363984509779982) (lf 2023647) (lf 2023647)) (node (lf 9372063017957968363702) (lf 6567779558648170446862) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1204357) (lf 1121531563521933528) (lf 6272631656766815633428) (lf 1204357)) (node (lf 4362313745) (lf 107212987432990) (lf 4362313745) (lf 4362313745)) (node (lf 12013887643) (lf 112155286831132) (lf 12013887643) (lf 12013887643)) (node (lf 14564270233) (lf 122606552809508) (lf 14564270233) (lf 14564270233))) (node (node (lf 110510650499205) (lf 3195157) (lf 90163711967268) (lf 110510650499205)) (node (lf 31339370061833) (lf 1080976071694614604) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 810740298346299432) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 127558314950712) (lf 6778560549) (lf 6778560549))) (node (node (lf 113811198828687) (lf 3342663) (lf 9445588740936546369574) (lf 113811198828687)) (node (lf 1071961176664260750) (lf 954842291477413904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249052440094493458444) (lf 1144013269855109172) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974507) (lf 7010528434717234380808) (lf 1974507) (lf 1974507))) (node (node (lf 954862087250813060) (lf 3473785) (lf 9002947954557074407474) (lf 954862087250813060)) (node (lf 99517816152213) (lf 83569326686232) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595473) (lf 1117005965339394126) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 765688905688498188) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483101701) (lf 115457138711704186634747998) (lf 7231889370199221420052) (lf 2483101701)) (node (lf 3557105701) (lf 819750800632234030) (lf 3557105701) (lf 3557105701)) (node (lf 35738356146207) (lf 112156629106716) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 122606687027238) (lf 1728715) (lf 1728715))) (node (node (lf 2885804043) (lf 3260709) (lf 846766893926121508) (lf 2885804043)) (node (lf 11745452171) (lf 1144046259834699888) (lf 11745452171) (lf 11745452171)) (node (lf 13893181639) (lf 9371846801737359360040) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 1153024867290472508) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398543) (lf 3539279) (lf 936842186350592042) (lf 44533509398543)) (node (lf 7583834161) (lf 1080943082923098128) (lf 7583834161) (lf 7583834161)) (node (lf 8117504253868195217548) (lf 1116992771199860790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 1044909887320424456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759285257) (lf 878288798419763216) (lf 1153049056546455608) (lf 31337759285257)) (node (lf 34638441930791) (lf 819741997224149020) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 122604673695752) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 936825693676109836) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 13221666949) (lf 70927023743073) (lf 846758097833099284) (lf 13221666949)) (node (lf 100617059377319) (lf 98966986031156) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551833759) (lf 1144050653250650140) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 950373881993625642) (lf 1040479) (lf 1040479))) (node (node (lf 1946263557) (lf 3506479) (lf 7674728330355460833316) (lf 1946263557)) (node (lf 26941189349415) (lf 927820693310242832) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135754527527676485877768) (lf 918829986595995694) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 6936606350433440595976) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 936828446616682632) (lf 3408225) (lf 1098976173398310960) (lf 936828446616682632)) (node (lf 12148170899) (lf 1080947480969052184) (lf 12148170899) (lf 12148170899)) (node (lf 131405532684431) (lf 113256140750912) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017710) (lf 9002947931467330224136) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269899) (lf 107212585041944) (lf 9003056046445689634876) (lf 1269899)) (node (lf 9076653868811560468630) (lf 927833887449874460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 950362884863918092) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 8560136003903971360780) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 6567788577942053109796) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 10939531328) (lf 26940786663461) (lf 26940786663461)) (node (lf 8657575993) (lf 86867861569566) (lf 8657575993) (lf 8657575993)) (node (lf 1990887) (lf 130856044576816) (lf 1990887) (lf 1990887))) (node (node (lf 81604190059559036492267526) (lf 3522871) (lf 936839987327270950) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 8855193839290336739344) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 819754092523339828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 6567779555349635563528) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46732801155093) (lf 3342703) (lf 936856480001851440) (lf 46732801155093)) (node (lf 64324987412501) (lf 783709904489005080) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434513) (lf 8855355999663247949896) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209296) (lf 9002677717688710758412) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 999903581552459918) (lf 109964249595932) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953443865) (lf 98960341893148) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 116008409235476) (lf 2023575) (lf 2023575)) (node (lf 66528306077753) (lf 6936741461720796839950) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1204359) (lf 8523833451) (lf 6936714443421567451156) (lf 1204359)) (node (lf 6509764625) (lf 89620801650718) (lf 6509764625) (lf 6509764625)) (node (lf 103366039781530) (lf 131948912050204) (lf 103366039781530) (lf 103366039781530)) (node (lf 761931) (lf 1044951123033391140) (lf 761931) (lf 761931))) (node (node (lf 110511187435657) (lf 3391773) (lf 936838887815643172) (lf 110511187435657)) (node (lf 89464347826477860678582308) (lf 113262784675918) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8412670172896167502018) (lf 819747497601056808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 140752454680632) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600842271574581174410) (lf 3457353) (lf 93462246850602) (lf 7600842271574581174410)) (node (lf 3288719377) (lf 1143993478645547024) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 927841584031465526) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175112397) (lf 9445498652451324379144) (lf 16175112397) (lf 16175112397))) (node (node (lf 10268893331) (lf 3219847) (lf 855787287454646328) (lf 10268893331)) (node (lf 134702859460773) (lf 900803494800850968) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178546321) (lf 1117009263874277460) (lf 132505178546321) (lf 132505178546321)) (node (lf 1108019665060905138) (lf 7010528436916257636364) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4630618117) (lf 115457101795695841518534718) (lf 801722100888240148) (lf 4630618117)) (node (lf 810740302977712260) (lf 107214061174830) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216672815) (lf 113256140750876) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 950367284655325222) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3211559) (lf 1044925280483213348) (lf 13624254603)) (node (lf 3288686629) (lf 6420151563962208682000) (lf 3288686629) (lf 3288686629)) (node (lf 13893165191) (lf 9150539916047970631720) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 1153037515835310142) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473613) (lf 3473749) (lf 7674692304856976687146) (lf 3288473613)) (node (lf 62125695639569) (lf 9372026932528314974224) (lf 62125695639569) (lf 62125695639569)) (node (lf 61028197523471) (lf 954873077803057216) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 7674692286165279014920) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84122707067016) (lf 89619862126608) (lf 7674701321951836094524) (lf 84122707067016)) (node (lf 93696104730989123407855654) (lf 927828389891653660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 1004406080123928584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662517) (lf 801717703244398604) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617319431) (lf 70926621089857) (lf 1153002877057695764) (lf 2617319431)) (node (lf 127005875314855) (lf 100066497658934) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592317) (lf 9150341752166807830558) (lf 4362592317) (lf 4362592317)) (node (lf 1826975) (lf 1153044111562899498) (lf 1826975) (lf 1826975))) (node (node (lf 112709673787525) (lf 3244337) (lf 8781587017975575740452) (lf 112709673787525)) (node (lf 34637904994343) (lf 1116971880478375952) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147913) (lf 1080959575597252654) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 6936615357632695353352) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114358941221000) (lf 3514795) (lf 114354578456624) (lf 114358941221000)) (node (lf 16308953267) (lf 711652308303462424) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092566125265038) (lf 116554675683392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372022478413690945710) (lf 639588116658765836) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4093878285) (lf 107212987154460) (lf 9445615775728450175038) (lf 4093878285)) (node (lf 66524279136309) (lf 1116985074618007580) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827033) (lf 1153037512479866892) (lf 1827033) (lf 1827033)) (node (lf 17114800375) (lf 7674728317161321299980) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 8560036937906308562980) (lf 40134926082057)) (node (lf 31339370061863) (lf 131954482479168) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 900806793335734302) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 116010422566962) (lf 1925315) (lf 1925315))) (node (node (lf 113809185431691) (lf 3350935) (lf 846767993437749286) (lf 113809185431691)) (node (lf 96218744414351) (lf 783705506442493968) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893214411) (lf 927840484519837748) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 7674584199774221926408) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371454885892) (lf 3457393) (lf 1153035862406725680) (lf 83418980840616371454885892)) (node (lf 31339638464533) (lf 810731500105793560) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 1080973869248675912) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991730552880) (lf 6567779557548658819084) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2080612369) (lf 116559171977244) (lf 2080612369) (lf 2080612369)) (node (lf 94298575369917379513745432) (lf 954862082686615580) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385289) (lf 1071972719723921428) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 1152999578522746894) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 1335435) (lf 2105533) (lf 9002749779680795328532) (lf 1335435)) (node (lf 319523) (lf 92369916002344) (lf 319523) (lf 319523)) (node (lf 35738221977629) (lf 927851479636181020) (lf 35738221977629) (lf 35738221977629)) (node (lf 614427) (lf 1099000915631702052) (lf 614427) (lf 614427))) (node (node (lf 7379382255801213173892) (lf 3522845) (lf 801730897383931940) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 131952334995552) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 927833887450071080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 950373883201585212) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3457357) (lf 936842186350526506) (lf 9346855575561)) (node (lf 62125695688745) (lf 9371846788543219826704) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432133) (lf 1116992771199598646) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 882780298319101960) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 3408255) (lf 1098981670956531768) (lf 10671546515)) (node (lf 1098981675319574692) (lf 954846690329395224) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080978823360086160) (lf 1117024657037197408) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 66528306045013) (lf 8781415867995595816972) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 9463472261) (lf 1153061708849987774) (lf 1071938082557001748) (lf 9463472261)) (node (lf 1026919682161262724) (lf 107214061436974) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 116554675683356) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 116009885630506) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476885643) (lf 3326247) (lf 7231970443788607258660) (lf 11476885643)) (node (lf 2885984269) (lf 711647907975233552) (lf 2885984269) (lf 2885984269)) (node (lf 44535120453641) (lf 9150666016837537234984) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1153052360651571310) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957257) (lf 3408215) (lf 9445579735936314867754) (lf 5435957257)) (node (lf 30240126951443) (lf 810731499300290584) (lf 30240126951443) (lf 30240126951443)) (node (lf 100949364644900102929432590) (lf 1144024264971190336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 7674701293364533772296) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118757524684936) (lf 107212584484888) (lf 8560172059089269456956) (lf 118757524684936)) (node (lf 105015642841255) (lf 1116979577059786780) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 950340894631034892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114357) (lf 882782497342423052) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 9597689991) (lf 17249067249) (lf 9002857866071852417044) (lf 9597689991)) (node (lf 127005338427527) (lf 109964249595968) (lf 127005338427527) (lf 127005338427527)) (node (lf 70922862583857) (lf 810734800788160542) (lf 70922862583857) (lf 70922862583857)) (node (lf 942183) (lf 116011093688368) (lf 942183) (lf 942183))) (node (node (lf 112159850864778) (lf 3326259) (lf 9445777891021384646692) (lf 112159850864778)) (node (lf 61027123601455) (lf 711647912404434960) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668971721) (lf 927837187193028654) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 6272559592575707807752) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403094675) (lf 3342691) (lf 855787287454646320) (lf 10403094675)) (node (lf 31339638579237) (lf 6715371531134182948888) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 131948912312384) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 6051198665889813790732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563215) (lf 98966985670684) (lf 9445669822222513602628) (lf 2080563215)) (node (lf 66524279136297) (lf 900815587817930780) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728711) (lf 116008006582286) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 9003056020057410568204) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 79791760605869320014209028) (lf 3293449) (lf 765702100364902436) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 139651063988288) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 1080950779504492574) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 950363986925699122) (lf 1597603) (lf 1597603))) (node (node (lf 96217938927759) (lf 3522881) (lf 1044926379994841126) (lf 96217938927759)) (node (lf 131403384971407) (lf 810727102059282448) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893197963) (lf 1116991671687970868) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 747672308692598792) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516071190661) (lf 3195253) (lf 1153055653616320560) (lf 99516071190661)) (node (lf 64325524299813) (lf 9150395792063801491480) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750363153) (lf 8855365009061525962828) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194321) (lf 7231862344203410636812) (lf 16175194321) (lf 16175194321))) (node (node (lf 4362330137) (lf 131952334995484) (lf 4362330137) (lf 4362330137)) (node (lf 12819341491) (lf 1144013269854748700) (lf 12819341491) (lf 12819341491)) (node (lf 8120967257) (lf 1004393987374891044) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 1071934784022183950) (lf 136905775554793) (lf 136905775554793)))))))
set_option maxRecDepth 524288 in
private def p40257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x225e4cc8896a4cb25544ab8990a4c7267447c5261833a1f8c1e4525f833247aa280c1cf0a0218d2928c7c5243f18244064f298c8a122c2df4f25816a0be479248b580f622d44ca88789e231afc35e85f09def1c2c3a74dbb8fc620fa6dcc6850fd61b32433c2270d7e219a46cc6790cda0184133486da4a23ca40018ef7043a36e46dd8f21056e0b141618f111da23cdc05a840912fe4974772803906d60564436925f046222ac4ca88d9068e1e3c90f525f9e42000c77b82c31e6e1a3490f525d808e038292dc0b501b1496602391e901b1495e2f684e6a4ab1a4437b52538d221c72436c00310da3bda928c0031dee3c849288f11080a0b0c79b520b8d6a482a928cf2100060adc77b524f8d761d3a926c0bf0c69038e34c882881bf037c00680e2a49718440de52278d761c2c913826aa417019c1354f4f8bde06f27a6c0650be13d1e1088b429e831abc3a74f3f8fb63cb630686f3101d3c0e023924c9db318d48f4851b01c1242e4a5890a930703844bfc51d0a5a18d24b2c4b109d923d60b088dd808e061246dc4b3004d221623a85af090d21be30385f090db3c841418f2c90d31dec37c486780da09a2409c04f2415202e40585db10251e9e46b843d930a25921a1c1cf039a009a1a0c997110907a6324882882ef26744c341758cea1d3a074c1cd0825039e10f83ad068500160f4811080071a744c1826d1e823c8411281751e6e0b1c15c8ed11e22012405a8707047e0ad4166924f1e8e000c23a80051e9e0e6c1c88ee51e5a3ca4230822302b205dc781829d05ea0bdc17c8f4b1e7e3b647a683ab0ebe0d0446c88db11ba219c434886f11a623d4436833b087a039c074800882ef088c166898304da3d041d6834111b621a445b925104923cfc35582fd1e9900160ba8f371e420ae478882c71da23cb405a8707249e3d1c3458225056a012411f898304da3d040028867116a23640bb8f29071e102c7728f3f24964944781829d0f4e3d2c4b187ef10d225fc3d65251859a087c1d78249048e1aac02c8f4d05fe3b623d3c98304da3c8414e82f91e963d343f786a709131d7c366417784461e3c0bb8342800b3c842308db9016a1c1c9278f470d1611d41128049047e0ad41668003130609b47a08dbb11e2240c07085050a5a147492484891dca16b41c78f290c6a057c20681871e7e06a41d583f68007260c1368f410002000c002803b1dca0e6c1c78f4f1e523cb4345878f068e236446d886710d225f445b87a70fde3d2c14e8f03075a091a927c0490a5603820bac1c11dca05d4019803b1da23d1c295924e82ef0eac1d68f3f05ea3c0a0bac1c11dca3d0411281771da2012411f839707163d3c7948f2d2496493c282852b1e8e1a2c0ba9248a49f01246dc8dbb249b038441391e8a46b48d419d524b8b5a16bc7a3849f88f214ac24f524988ea1a2c2d7848882ef07047728177243f208c7a741c1844a01341ca823e82ef1e6479082bb1e2208947a08db91b76059c0bb823f07163ca479687ab1e8e487c29485190381487e23c849f2462191c30385c0911b14a428c86348f5705643c784750d1616bc0ba848901a21eaa0bbcf2105763c447a08051243e3d1c79484750d1616bc111878f02b20d1c46c8867111a240c0bb80d10911260e79082250d3a08ec11c80491da20b1c2128f3690e7265446c47ab8f5605dc4398982a48f11e424f524580da17c2921c6af0df12606484896d130105d60ac878f0446240c484886710de23644488981068a1ea41f08174a48308940248236a47f019c133523d8cc222dc4cb895892bf265445a48b9844a0144351823c90d721ac45c48758cc221d44af523b88f601a42a786b909753d061ad82251e823b94026869d047d48e63828634a46b22d44ca88d284c31a0401382610d02009c3f281a707993d0691a8f411e21487e0248ed11e420b1c90f5237844a1a843c9823f001e0d6291acf2d06f63d3c1ad8f21044a1a8411f804905763b42919c86f11b948c623c80510d46126a917c83910c9224e23c80510d461272439c873112548b6383871ca45722dc4cb88daa453182c0df5227802a0ad2912c887120f26144835223844a0144351823aa443012406c4f419e823cb290fc4051e6d3d061b983611e6e10147944f258e160ad278ac22100b20b9412548a1933a228208cc6af0de9045e08b801502313c3e3c983910f99340e02b86a904952e6669e8b9907ca340a174cf0f1e2a3c741748f249e2b0b541688f409e1f3c2478a82df1e1d487615482a30d2e1bd290dc6810e6e1c7290cc5d70baa02e490bc0bd0c69485635d87030ead484e4c5898d11f9245e4c786ff92f2245a37ec6ff0cc61bf2908c65323ed483e3858750a41b48243a644ef8392009a274c4ef0bb213a2905c4790b761a7c24f52098e1218d2903c60f0379481630781bea407253c369c99912651b46369865d0da148060e480c2a3ff13cc28551fd89fe156243bc877125947ee2228441199147e632984af09ee16142a951f7895e155a3aacefd1e3209fc79147538eaa19b43a951f58c2206fa0e0c4090c6906de0e085dd036d47ce0cf81c703e547c6182826aa3df1a4c37a51ed8e261c6c34051eb839607b2679c5eb0bb6026c2754b85970a33cc68f83d519fd2e165c98b8507a22dfa679c3e507b633ca8f4c0b3016e18d28f3c16106b1) (q (ReplayFast.packedGroup 6 0x22424a4c99512d522264ca88888cc3256c330494792ba19824a2c9590cc1188e4a386229287252431145d39286174a4a0c9410ba524fe4a285d2921f24fc2e944ad921e12b29d3c6a9049b087c12652c98c964b22950c6070c8a4a829d2c19903d920d63278834a623191c988526f8caa49ba9a5c61126954d5e30793568b7b162c2de524980764922905c227241548fe113923e9e4b08a47924f0f8d423c3a91bc391246d47f632991fc847f089411f423d844a08f224bc479092d127623c849c82cb16ac0b24239844a08e211dc225047508de112823684d3089c134426b844e09aa133c22704cd0996113826484c7089c13145c58b4a17122dfc5a50b7d170e2d285c28a0711f4281449988f2126224dc4790935154e3298552897711ec25d42b584520ad22aac6530aa9154632985508aaf194c2ab45598ca61562422c655108920f632a883c90831954420435984560d628f3c22b23cd4e8e0ce91f483e3195c0f841eb8cae07aa0f6c65703d920fe32a883e9087195442152fb88824bea9d0c7dd0f2d47ce32b91f2a73f065c0dc41f38cae07ca9cec4b10be14e6e257858d09d94e662798508a72f183443186ed10114e569468026a72703fc9c8c1cb088a07be32b81eea71f00fc04e538d8b26139a988c5a50f8e4c42937c7e124dd4e2e3e387b525254e2638792d6a70f1ac437d53858bde06ea9c1c653095e17c29c0c37b070642ba9bfc1bb037e05f4973528d8cae4a329bec47f09cd4dee26b85f0a6f311040d283c8a6ef16bc738533b812e066490249158eee4cec48a492192ae2482939c4a323fe132c939891aa6eb1a5c37c5373833a06f29b8c93309911fe697487f8a6df03cc07c8026a6db13a427386930d661bda9b5c5ed09d9484e9098472a6d315f43bb52b9844a4ae29b3c46f22a54d9612190eaa6c7059c9515361a4c611ca9afc98d12294d76431877b10154d6e34092670faa202295dc71525754d663df9260913f240444f53578332025c0dc45bd8e7e16f298cc45126314d5612190e8a6a71fec4c3899b933a193c4cd8830a6a349943fd534f8fb64d363df880ca6971f6c40853498f7e202a953c657095e1634953534787be1f443fd53458e4a090c87945c18c1617026ddc657089e36ea2dec6570b7947de06b80268b7b043c8fb45b38b4616ca247c5bd2542123c38e534390ae1b1c8bd53418902478299fc4a3099d4cf63bc898b267726344ba52b78c124ada99cc225073d4cae42e93098fae2032930c863261121c61cf932b07410026004894b10e11f2e2219260878f0d2421f9321039a073c1e345c18f96170299bc6910d014cd60e7933389f618d2998c097265f165c0aa532d888e4c62978c65525e14cae026823aa653183c04b815702aa02c4070804b008e139c993c5ed037124e64ab8938924b26744925325884a1efc41453238d5e1d32990c42525294c7e01f80d8a51308a4944531d886e4c1a98cc65526314ade2d292b68b97172c2e483baa637168c2fc81710f4619042da52a18b4a4a82794c5a51e514c6642f873d108125de4bc8976a62f17742f7880ca62b18d438787190a054c4e3ec86d5101149861a49260a623123c2de530f88524552986c65510ba1f5c41f525f8892195492f5309a612203295bc7bd256d43b678e90ed04e6424a985c65724bd47ae32b91ea8b83169432385c0925b066432b81eb037e06ec079892c8eab43c414a8754a6131c5438792b0925b05ec97348d192022342474c64f11da23a44ab898d125a268429e861d106d4c1e12183baa60b162c908530385e24c064d188cd92f2233297fc5a50b814bf697487f6a5f7195c0d281cb03e54be627b8634a5ef05f401343c7833a0f141e485db25ce096c0de817f004d0f161e285ef078d4bd63148412a5e703ec0aa52f1888636ea977c547022d4bb62219280a5d7025c90252e98da62622973c08b0102009a972c7a30fed49c632b9270a5c7183c0dd52e18b4612042d852df807e0372473c99d11cd4b763a192d682ef05dc47352dba50a261a96cc4a3127b267449e85d2a5af1f743f0868091ff240447f52d5934624ae4bc892aa5a71f2c968c6471051056e1db83bb02b60d1a967c657089247aa2e0c1830b814b3630186c50ff54b2e1a483a0a59317f42be865aa58f04048fc52c58b5218d293dc43f082610541ab927aa5871ad437c52c1a3d2009a95fc58f0aad4af63ed880ca5771c3c34052b98d2e08e295bc6470b814ad61bf90aca567263447452b18fb21f543405263a4c6266a957c047030a4ab600e80e08f2f16a43cb52ab8d221be2175c2eb22cd4aa632a844910894a9e0808552a54b169432285c0a54716942e052a1891616f294fc58909ee14ba94ec5a50b7925564ab8954a5371c0c3bd9252814f12cc2f840a5814a002c05348698d5e1a4443452998e861d2434052978f661f0c34052958692104a949c72f0e6a1a02948c61103754a3e308926ca51b072407981ea91df2404477528b8c1a1bb440852898e0e0ad2943c94d250b26744cd52838fb60694940c349079149fe32787d3085a20c293ec64f0fa610e4418527b85621a0293cc6ed0f1549de25784eca4eb1344499c93324e726644894935931a24d2938c441034a47aa937c6af107949b60ce81baa4d716943e09269a4121a02933c7af0f761a02454c9571151) (ReplayFast.packedGroup 6 0x3b4a5c81e2a24703b47f950818c7e1204a4343878b6a534c1c3507b9f660afc8914f8f8de2165c2744f739ee6420483d911905923e3a840c2b7058a0b0c7ca507b857a0afc7d44f739ee642447ba82c120f53dcea818f73058e4202a81c2bb05723deaa80c2b7058a3e82a7fd1691f660b0489154fd809a53ee350823ea9f30534a7bc0e503c553d60279246a9e7040c0aa54f1906a4a1c32554ef8c7e16d226ac4df09aa17c2a76c6b30d6217c2a75c6390b6917ee2fa85fb0bee2e5aa74d2e90b69535e15e82c322494ad6a6b94e9256a4632a74c36906da4322a6bd0e329ae4752a73c71901b9266e4cd864aa9cb1a7411f54e3820207aaa70c6392835537e3d1863f2835537624085b2a9b71fdca6cd2650c953ab63e787d11a6139f6a6c8ead1c260db473e54d9a9b23a0c1bf8e0aa9b30da41b28e1ea9af0d948ca54d591de269aa69c93911c55346257858b09d9533e04d819d24095336a5984e4a9974e2441f54c98e7a210a4cdc99b1299063e36a880a8313063c0078188a98f50cc29e54c58c1a1bb427254c38b2a0542a60c00d013d52fe2fb93dea97b1c8c41a54bb8e160be415a54b9a81a14f2a5bc241055152d6949883ca967011492354b188fa18d2a57c73d108152b639d8550a95712048de54a981760ad2a53c1cb26415296024823ea947093c15246eb8dbe1bac34054a18d32527e3818680a93b0c143a8549b8de62042a4cc61f0a1d525e1588414a92b0a148ae5493a2e616bc82154918e8e1d04340548fa5464a740c0948d8d36126aa45c1c9020e07aaa44c4bb0be1521e2d893dd0a25521631f91ff27ba16c24bcc9790a1d520e2d887f3a5d21fcaa40c93f13214b2e21292caa8ff191c30592a327164e1441e547d8e321c5424d547b81620362a3cc3d70fed51de2f584eca8eb01c40df5473895e1542a38c19d037d51be946896ca8db021c0cd81b8a8d71874287546985fe483aa33c09b036d519604b81b6a7131c549c4546389e6188aa30c7d50f2d3d3e2ed8f4ea8bf012c24c545d8dde4d22a2dc4a3275d516630894578dde20429ebc6390bea15c424093d6a8ab055c0aa80d528a703f401354518dde202aa27c69b093904260f98105820a0424013465b80ce196aa26c6cb268d512e43094498fae20429f6c4c10d8613149f65447812a06daa22c85d28871f5c41e544180e206daa1fc095037d50f61ab8796a64f1764993543b8dd21a02a1cc6a3248d50de3078863251650d62f781bea86724ac4a95431833206faa17c55f275d50b637684ed09d217ac4099396a8570be415782a30466009aa14c4af0b39509e273847f0b651d0e3a4874324cd5096381871ca8470184152542188fe1e6494e541f889e07b2a0ec92b134620d293ac4810c7e49d42d9541ba5fa16d2a0cc04b0935505e05880dca82b162c9f954138a1e247c44d541180be027aa07c449107d503649588a6814f0194053540b8a4e0372a04d40509d5501e379880aa80b17ac40854038c3e142aa00c04701b10d363ef834d0f2d4ffe30e882ea7fb0abc20a53fba3d203729fcc68109fa1cc42a84933803a06121a5c9330b6106860d0834aa7ef00fc06e8015013d4fd6904854d0a054fce2578552a7e313ec29753ef894614ea9f6c00305554fae366894512c54fa60228498a7cf13e431a53e581321bc40ab815509d2012c4c2c0b101c1069e0d38984a407480c2d853e381321834379939aa7c34b5429c53df890216cc28493dd923e24da9e2c6390f464f129edc0e504614f66228930ca7af16cc369894f0c954dc631f848126e216ca9eac87712f54f4e0cf8026a7a3072c0f5537f8c1a1bcc9bf84eaa79f1b0c407434b869605929e6c69f09354f2e97485b0a79313dc2a853c789e614ea9e2c64b240616d29e1c19f02c94f069048750928f00244a353bf8d2a126a9dec24f07994eee05a80e0a76f4edc3f953b980a21a8c11f53b78b9a13229dac6c510aa1ff29d9c73b10794ec69c5883ca75f13cc29c53ad871e0a741e553ab8d860aaa9d4c34907894e0637984ed26ff17ac4075343809e126a98ec4f1018a142a95fc4f70aa549ae39184371069489e28a8634a4371bcc27451f18d2a125a681c2350466491a4cec7db101d266625784e4932f1c7c2ab4995808201142df498d834e018e03185f08927124c94e498b8d321a6c40485eb09c926160d0802692f3249448c47ab86c61eaa4b7c7b124d525b6305937e891f1694247496b8e06486a4b4c335268525763e9931c92b70e049c049578ca64afa480c229244d20de1408d02848f087c123465b844e47c21a2c22306890d1e11183468497087c1254249843e0922242c4750909121e23a84868a77193429d45b58b4616d22d8c5a30b6116de2d185b68c97192c32d48318c9e20c20f1c65103c520ce3278832905f193c41745418c9e20da29fc64d0a8114f6326853e8a73193429c42318c9a14f210ec21d0461239648088e4927f255c49f489d92ae227243ec98510f925164cb8944920b265c482488f932e223a456c9971159247e4bc891e918725e44614941931a2502460c98d1181250e4c6898a923726644a148f79332246a470c99911c123164cc88c48c47267431148c9933a2322256c8f70959256647b896e929723dc4b4490d91ee2432445c94b111521fe4a5887e91e725b4479489192da))) (q (ReplayFast.packedGroup 6 0x6ecb20d6412c8a591e60a8201168559160fa81fb171d097e338825f004d57ee35a82689d0f3a1c23395fa9d0f39842358e86ac8707ec6b156418cae31bc5d88e2f841a2d5a714cc6d0902319a6ffcdff1cba381c1388e289bff59046ff82831c5d590613b826f1c1d58fe35a963d80c209a2b1dccd52c7307ec62c56378d760992b1ac06704c558ce1a887969b5336a47148daf04e6381a6d4cda904de09e46d34da99b520a146ff56318722104a94ac62d252938ce7098e6104de38cab17c3b72c6658c4b178e5cac670edc1368e071c1e09dc1478dff2c52369ab18c26d04de0a0c1428e2f2c5236cab17c271051209b41db8e292c5236bab16c06104cd58ae0308262ac530184b13c6b504cd58961c78416ac47015403d56218bfa34daaf1c5e90bae578cb0f9621182a08041028b43287e2b22b10c5e90bae07ec0fb81f5162250fc5c7561f8bd2195c2eb8bb118de08341088b57287e2b72b0ec213041e2b7ab0dcbbb04362afab0cc20303f2081c569561784ce006c340561583f6314ab09cba904263152b08c1f9040e2f4ab07c1fb1ac1583602b95f4ac171aec1335609875e0922b03c21118dd581602b824cac07149ca8555e58ca6195c05895e4ac03052c2ce55e5828a5792affc75f0d4e1b3aafec05905de57d2afdc4631cb957e635786530caa1c0c3bd874cabef06c403c55f58d56092aaf9cd632be307ec60d55ef95ba07d456455ed98a607ec65155eb9946327c2af8c9cabd3092c36795e7929622faaf2c05f0225578e32b8ca318a657860fd8bc8abbf1aec91f43b7876e3a3c72e82871c1d577630888109c330dcc1bb90c6876f0edc736828b1c0d0ede14182911c310ed61db85d10769576e143828d1e31576630686110145575e05d82f70569489601b8485244a034aaeac06d00ce154aa4ec7030d761dfc2a3949c893748c424d80450555574e26d9230aba30bfc15a55cf921a2202822d5cf208a0df484f55cf86ce0d9480a55cd8e4e20caae5c4a30aca14eaae4c56b046120be3e78849105d571e2f7883d107e1aec18183c104d5570e3c98358a0a3570c82890b506d6460aae2c03f028a505a6bacd751ade15946bf55c3ab8641241bb90a6ab870d7c1b0901a9ad715dc2b5857d1ad535d62af85711ae957062a8855902921682adfc6090c8e1ef494e55bd8e6e12d42a855bb8c9218d226ec4dd0d2a011424e55b98bda135c0dc50818bee4202adbc6910d322022adac5fd0aca192aad9c15f0172009aad8d4330a7156be4d189a51256255429c85c70c9556b6305808b030206e2374c6e9101d039e3c780e6ab57011434a84dd093556a638395a78d3a1c72ad2c04901c143e6121843721f1568ead190b720ee09f477c55a3ab4609c41448f04ab473cbc13990feab43191c3249246a90b30943638bcaa32715c4a424efd97aa1b145e54ee99dfa0a1c13d82931dd13bf68c9828d04ea3bf28c9d1931dd9567e84e82c91f69567684d82c91f65566eacc913921860adc8b25599ab320ae41619086ab33426415e91209f073e0c8618fcf058a45927c1d5991f620b0c7c1559985920b1c84c55978bfe15dcac3559584ea09ec84855938ef64952ac8c02100260382ac7c2350f920e7aac6c01900364b5aac5c0432b131a7411d558790aa536aac2cfbd0fe23f52ac1c2f904c95606350823891cb1e8c472557fa1823f341629162aafb004406c557b856e0aec84f95191f6d55e632395778f8e1a6c94e48e5a63605c449d88e5071155d61b6906aa9b353643fd5193850241b28c2c01d0319445688a918521560dec809518586f20ddc8255115a30e41141c1909ea0fb41f48c491950fde464a83ed07d23221fb48c2507d8fe21fac8c34fa5a0fa3ddc15b8fa4a0fb0afc15d908c9f233e4488a82c520f91fe63d187f8aae71a7411c5571808e0632ab7c64301a2076a32dc6bb0cb555b60278026aad73f4c3f58fceaad31bc4a6855678c76192aab2c63b0aee192aab1c63b0ae2192aab0c10b020e009aaafc0b501b5557602685c4aab7013402885beaab319c433b8750aaaf0234153804902ad54be2c3952eaaab54e441455538db21ce43c555518e962102aa7c61d0a71552e94e954b25455536951929d02c2552e0278184aa9318a420a55478b2e1bc427648ef91de24ba0d1c5ed0346154caa2c4ff004d550e2ab85550bda18cc0f94f298c0e3ca2aa0c7050a0554fe30384ecaa7b19b437a553b808e012c2df53e18e4e128c27993e10a814dbea8b936ea04f3c240d59026aa734e249d855378d220a9a9b7d36f09df545c0f881ef034613baa9ac0f501f6009aa99c08d0106009aa98c0b1022954be39d84f70aa217ac41e552d8a56055a96ec83f25ba2102a95d3b9054d54a604c8154aa4f0874367894b1165521624084a30c7252148ff891d11ee4d7c4a784c90fd6192a489c4a326e21324489952591ee548e0e991feaa43072c0f7551f8bba17b4275551d896e546e07e85529f1f02647c7551980925392a8bc1c7033e07b2a8ac59702ad4f0e0e393c2aa2723b445481e2aa231b3c03d950f90fe259a9f2c59727c954360e38634aa17151c2ce55098abe541e2798230aa0b0c5c7d453db89e64f6aa81c1cd06b14f4e0d193d2a9a718840ed4c0b8fa21f3c6055481a9021fea96cc64d25b11fe62fc87f90b6952e633a871ca90f) (q (ReplayFast.packedGroup 6 0x53d2b8ec4af2ced51e63e89478a40715c424092030c955c6e2aa8559095e168258ec57116395c6636184ec84c30ac41578260891f181c24754b98cce52e2b82c0832e09578e2ed85dd2bc55c5e4ca81b8ae2b1c94a83533da67a1fea4b9c97112e64a1447b883128d71864a3553a9887e4ea2b89c92112f55c463e887cf1a415c2e23d85a70be15216b85855f183d3bf6a4286cb1df95c3e32a85a50c8e47a2b86c9d7040e27f29cfc60b02fa4e7a681cd0305555c2e2ae8571186d5c264fd820713a94f2e2fc93caac375864b0d57078f121e1c8bd570581f609440aa806f096e1662b81c34f02c95bd639e923310be5bd2b80c5d50bc606e27d9cfb30b5e3d820b2c19702c95bfe2ea85e303754e162ed9384adfb066c037567d81f612ccb3e56fb8b1e53ca8f0c4810d964782b7cc22b044e0f2ab5ec19d2d7a06fab5dd16122d216bc81d4463ad76118c235916aad77457423391a088bb1174231845b08d6457a22ec45d22aa119c8cb445d88ba115c8a951a9a366415c2d791a8ad5b025cb5d96acadef13b42738695248d5bd63c58691270d4b9602f803f014148ce39e885f107927e62fc92e493ef15ec2bb85611651278e4fb89f9004d19864f189e1004d0d2e1a584c8868f060ca23407f8f3e1e6c1a392330cc101f603e800100fd120e2b984830a111fd63fa85c90ff95bce41a92d52a0d4f2e9e587fca87f0674a1f53bd889a1f8c0ce93bcade3066c04481b8a5fb180c31f84810f464bf2b77c44523d55bb62c693f283bf194427984a309922444492893d03be14eab75c83f25ba176cabc56e98fc61f741ac56e7834a112c0f856e58e4215843ba55298b2e54a2b71c721106a268c4bb8774adc3193c942893d2dbf186cb6956dd8c6607aab6dc63f29b9591610a821915a52d6e5ad8203040e2aea5adcb5b04362ad2b0bc0fb01060532aedc2272c2d50de04d9436a7eb189c9fa53c58bfe4f1293ac5f724e94dc62fb937093171a444c553b58bfa4ed26bac1f92c89097e113825e9ad735ac6ba55b98516576a073c36301cd49ae3e9926aab47067c0f54e1986f63862a2ec5d92b7112b6431945c88ef11dc256469f8c72568a2ddc69f0b75564e3579592ab071aecac155c780d6571ab6cc0b52b49507e0d2941ea94f1104a53490185f22402a7ec39b29f94c463039310adaf109496956d586a24e82aa7c7212a9e20cab69c7cf10615b462ab8555096e5512b67d2c90afa254c4bb8778ad9b1f74949884090df169443752fda5fa16c2b65c565094614e2b64c63527eb02f49fa52ed8fc64bb2b63c1cb0cae56eab62c199037e4a3497356c389e6572ab60c0990b315afe2ac8598ad7b176c1e556bb8ce219a437d96af0ded5ae604a86f8ad4b164cb5256b7836617c2b5ad11520aa0d7c80f56b38e9e1562b58c7250e422922acbc63b2b2d5abe2cb96a4ad5b11e423d860f09d55aaea8f9204ad535aa40fd81f713715aa64fe820513595a9e2068634ad4308bc80a50038caa169c23d8a8b8fc65a82541d16120060b4c89a4a819502157c2b88a8295032a2c2b28a80ad4b11e423d80970c1e139ab4fc58f29592ac6b4f885910a62ac2b4fca7b109629fab4cc55d295552b623e847b2959531623c847b29895a56b4c884f10b61a04b4a969ead4718442d3847b0fb65a860ce85f0ad3f29ec53f969d0caa169c3eb847b0c2217c40cc964cad3b271c10689eaad331a04b4a8aa514e62144b4c8aa8ad3706642f856998fae195453985a708f65a6430885f1033259fab4cc9cf041627f2b4bc7bf0c224caab3fd67f13f95a5642b885514e55a4e531848114d559de07b84ff0aa5587e4309442ab4717d432549998b162662774cee92b45578e127843f079916ee2dd849caba3111c41f543b8dba50ea943c0bb0e165742703c64b250e20ca701ce072bc639241618e02abc70ae4b3b4e079cc2381c15e8e40a52b005406c4e138016005406e4dffa52a384cb0f95e3076e58fc6ff55e3a52a587c6d352959d0e578a24fc04b0d36127a709d61f1b86384c7308e07057a4a547204e13ac3e370cb498e1305724a547015693ac3e370c16182b71c924a5605a9289087e4a52b48cb111a8a59762ba8d38ac93081455c4e699c463ad41618e749c2b39a470a47338e721ccc34056418a3e48c2b0fd6491d0e590474396852cba587c10281f71829592674385e90bae1a7411d804d2c915a3e0fd8c16ad1b194c32b968b8016003408d568999aa336c4258cd8ad0f35a43938d52ad0b17a42eb943e9d0f10947435683816a4a22b40c22b0452105ab3fc1f9143520de10f8836acfb0944037567b8692114ab3cc061013939a673482c31d4159de15b8e12aceb0044070567380925622b38c697009208eab37c1f9190559b6105821316b559ae35a8264acd31e3c1a34dc3acd2372c6e882c31b8559a6b348e07058e384ab34c2c5059239826ecce751bb20aec72b566781a2464e3019192accb1a5c1509663808608eab1fc29f2c7d25264a48960acc322c443f8078acbf19b438e565d8cae2b7458881fb1591596e1028c14acb31ad46d9565786121aec3a6565580c2594e35d82689b671e1492a4da79b66369c70382891b5d369e14782831b4d36ce72e8e0f050a36cab28c5e90bae06ea717ce2f18dd593e539964d941e07ec4f5564b982a30644258c1aac93) (ReplayFast.packedGroup 6 0x2f4c97585e310722f944378243260e0c6c88188eb11ce217c46188f9130e311423997b50d8e0dfc14b4839a65a111cc1991548387606c60383dd08561f444fd89fd0caa183c04b85c1084a30fc2d185f903865844a3397f52fee05ec9758c450bc617bc0cd8343004e50ac5f29831186e03b439288ef1ff2400441c8ffe91df065405e80bb0c6a105c324833d185e0ee44778254b0635f0c07b91f883870f743e881950ca2070c5f2930711da239c49f898709424d1c36186c70a6713b42cb8c4483870f7421587d1032a19449968447188a1b1c9a39481130e263c45088e712ee0ee419e8413038618cc0f180e52dda30dc29985373061029e99680a6afef165c7c7849f02ad5e0e1ee83e717d955a6b8797f68923183c0c08490814f165c2d286550c1e025ca9497832ad25ff4053970f023515260ce87e30886611c42286550b4a191c30590030be20d0c35c84bb0a9218d2c23c22b044e0f3ab3ec19b2cf961160a6815701ca156c29d5843aa2a60cabe2c3dd07ce5f14975584183f260fe1038c22b07b1bc4432583b8f6a50f2c1cc41d17f160de13c960cb06b0cbc6225833988a0cd45e958318d8e0cd43bb582f845608a4208582d8d36491ac15c7892dad60a6081873f12ad609e6ab982583f6304ac11c1fb1a716086a8e8342b03f305c3638bc88997128c2ae84caaf6f59dc07b97b72b7a17ac13383490795607669c981b833a4baac0cc167036d605e0fd8c0eb02b019c1345813a73e009ac08d6ed1a9d4d462bb8bc91802192c36387d107be4d42983c195086a4c1ac07c597265150bea178c10b01b128c9eac0ed0e4a4f52c05c047030d5e0e2f585db0de25e0a95fc589257d60260818552b00f07ec5f758058d8a1b2c65258038d965782c00c1fb18195ffe0ca81e2affb02540ab573d833a06dc9c2973caff715c469b57a78ab61dda681c0990de2340c7c74f4d80d23d329e5c5732f4d01fe31f85f90b4606543e886510d964f2ca269481130e262425288e7250a1b4c1dc96d329ba205c03f533d8d8e4cf2bfcc05f004d4cf6301933ca89b180ca265703839a5c0abfbc0f50299513ea27852eafeb0244bf9c17f036d5fc62c496768f731ee43cb57ef864e0cb41978aeeafdb019c08857cf89025f3ca2d449189222654a9d955b00a55fae18d8bd4a8b71574a2d57e9a5325e82beac2072fa95f9e04b84e8afcb4a8424580970b264db2bf1c1ff040e07e45a657e1885e0c8c23957df8c1650fa999c34326655f760588156ab63128c2b295b0a9b717fca6d57db8e7a5e829eac77727aa14f2becc6c50c06250c3fe85cd25995f5e0b381b8a76f15cc9db57d583fe2d325bac3dd07ce0fcc5ba57b587d65ed2be7d7812f9d01fe0ac807eafa7344c1ef8c9aafa32bfc1eb8b02a76f18fc24086c5276d5f3e2fc863f0b6150ae223884528561052289c19b0a255f367da8f27023e3fdabe5c09b2ad14e763f2939caf930fc41ee8c96aa8b0224aa2537d8ab64df2be3c7e3088621129dbc603276d5f160ce8cf0af8712bc2c696f6af834b9c0db57bf8136481abdec19d1a351f263e487b70d01520e2fc9482af7721ac44357b9865e1dd2bdbc73f0aa94ede2d889370da61bfc4c493b6af6b1b1c3fa57b3882a5ec63868502af5f158c8ff57ada6be1322a57c447295d236e23d88daaf570fb41f08cee88ef11dc45f57a988fe1432bd3c63f0d8a53749b886d30b9a262496657a5849e4ea20adc83702b55e8e34d869109c950861a0887a8ffb250c9af87fd28421322bd0c7e3089a2112a64c7e3089a5322284c4f30ac21422bcfc7e310795e7615b90c8af371f441ee87f6af330264bcbc6910de95e56219842b1a6122d641b805711695e4ebc98ce3066a321abc9c31b064632e2bc8c315190d069e0d38026acf7105cb3d8414af1f1f243db9298af1b002445e578b90be4bc2bc4c58d24215e1e36285730eed09562b080ed2e29069e0d38255010603f425b806ea81b158407681e3281a5c52bc2c6c30d8a34e42c68607095e5e0e04c84ecaf0324ac49b577f82ae151c0a6577da33e0df485c5045a08a42bc8c0836b209d5dee35d82a8aef33c4413457778ce219ec3f3970aaeeb53b437a57738546482c15556b38ce211ec33b847d2d655dc6275878709cd5dbe0ab814d2edb040c2cc576b8bf2506abb4c0b100be0442a8ac0972a295d9e26d84d9055650e60289438a6831b149a057658932125c91880450d2a0aaabb1c69b092d5d869379254aebf013411e575d81ca4842badc58d29e55d6602694e4aeaf02c408857558d220aaa99ec573267919ae33586790e395d4e70191e890df098c132806b1e21144e259886e8a1b143430b8512aea34a14b6951e38d8a478aba7d15306ce452aba6c5db0bba0f2aba5c2ab05461ad48f753bf89b24efab95c5dd0bb60f2cb7c972aae93017c04e5747804e096c1e657458fc6210aba1c5d70c695d0634c869b0b895cfe82b81ab1e615cf6b7c92e6ae7713cc2af87272b5f56bc41a57398abe559ab9bc0f728a55cd60818152ae671a8411e5731a27e4494161908aae5f1cfc0818554ae5b194c257886ea7971b2c31f848127955cae12a8026a847508c15552038bfe18ec3d19202ae5311fc7c75423a846027ab93c73b2e4b4e2441e57238abe3542a14c4eb285213a2b90cd5f18e208045c8571f8d36)))) (q (q (ReplayFast.packedGroup 6 0x54bc2d185f911da305c6078c15181a18fc2bb80970c1e559ca38894d129e25446008925250a1b4c4a181950fa224f42509569268e58445e48c1b2fea10e441a97c32cfb1c8460855698c1e025c2fc9568ac2303dc21780970c1e51c46008c0f13d6279c21282970b824d1c5e497f525d65f0c2f7819b18220d0c12a942b17b955a6361981f09d6511c23f81670b6554e63cc959691db03dc217952f0bf217044768c1b052e279c4f58c0f182a303423380970c1e165c5ee947118020654ab48987129a54e4ab386c30abe5344608556988761f3c4509285106a5b4c38f87270c423044bae81e2aa734d1c6818bc891db03dc217952f0bf2168c2e08651181a1f2c99680970c1e165c6008bdd2fee06543e88bc907be4c1c47388ed130e24fc3fd84a12e3154be2e08c12aa530314c2254f78022008c0c2442f9aea10baa6ed1e901c1532e42f94caa96f109c42254b58b260264950848b0f6a13a436f91eca8fb25044a85467ad9a20faa29c319301950d627b951ca85f15f42bb8d32a6a715946a84ff98ae23332646d7a10e3e1d2ca17499386561de2217c0f72c8d0fce1f98b6107d62dda1f9c3ed07ea32321c6c60b28da16fc24a802681ef07e407b41c3a4de5e5a0bbc3dd07e62e0a07bc17703860e34bea820701ee3114217835b07ce31243e78433132510be1038bf902ee5f5410381c3071a03dc3f488651ff103de62280f717f20f9c2178c070fa210ac4c9d2cd132623fcc1a983908e53cce04a939f0c16191cbb7953b0952066cb82442f97f20f9c9de8be5085e0c8c221915481ef1b144fd89fd0c0619442e094472fea05ec61f81670b4603dc60381950fa20f74a4093cb0942128c6178c370b1213dcb3b81a7a8a6154a07bc6c513f627f4301943f277a17645f28f330646603461b81a7200203dc61791fd0c7e537438f893712ee5e1a800d7f1034d3cce4fd89fd0ab6159c61b9677034d23ae02785ba8fef0f741f98b40871b05dc0ee87f707ba0f9cbea8095288e081c5fc970d180e0e34372c42520010e3642f8463072a0e641c6970d2e12301c15593a10fc61b94a5a47f782ee070c30181dd2faa02541038f3318921f3c219935311d65c34b848bf9180e06543fb8c3f13f24bf44c38c2f11424a142ca96d302aa1884a7b47f7812a180c25e85a50c8e182c9cf87f7094630dc329858f2ffa0554a9d80fd11851fde32387cf2dc2261c3fb93cd8f324a74951804f28f94da63e788ed256624fc4d096de91d71f3ca1f94470c16059c5fc88eb187d4d4e10381c302ee5f547998c4908661f3c04a86030ca207742e08c3f084a168c22e970d2002301c22981952df630dc251893f290223b436194b70775400614b97f5012a50fc1a497a52e56073cb3d80bb016a0532799c2070c0619440ee885f2f163fe4b86970917f2301c0ca87d1200230fc2d189f925fa261c617893d2a5e3cca800c7190c16191c42f84bd1fff54e4a474ff9884a118a7a1c5db28693cce2518c369e3b0aa49d682a29d5b256445f49698d8a4da2477c5bf279a4a8a0bbd61103f205dc0e184bd0fd223bc37e82070fd221944b48c4491df0fc40e186cb064e45643c2915c8a6f1f3c9a9417783f2081c0e183f10a6e1b2c301978b265a301c5f287d1268e05dc9834537b0661b2c25e87e90dfa4562299c04d046d11de1f383f107e62d720e1c1f92fc6610410381c311de5f1429994cf1d5a5e54136865103ba31245fc8c07032a3c7461f85a30bf227e44c388a111ce4a1449e83bb2da620d402e86ad0c42078c29b84772bf93c764fd94cf012e1fa42d28647273e124478e84531e6621948d34f338c1e025ca9495152a8e02c446d4f1d93f627f404b8839004e03d4997814d10ca47a4c1a8e7491df07e429992eb03360a5cbfa84250b82533cbca860f012e1fa40ee89fd13f6301c013834307ba60c461b88ef17ca114cb3d80ed01763fe2477c46710ca118a299c1f90a65230e013834323d218d405e814e8a67025c29981b702ce5f146248bf90f9e10cc4618c3f0bf223ae3d189f92836261c30c975091872f4c4618be5063623ac62487cf188a1c8c3638835134625dc3b848eb93f6165c30780970c8e12449cf9515266202c446d84e709164ca2461c6470922025c9cf85a518921f3c4fd87e92d5a4bac2f4819b004e0d0c07a91e90c6a4cbcc21814f09fe31142ad96e3186d14ce30780970b8251c4be488c303f2025c30794711d5a19446248bd3187e301c5f285a30bf206544ae88ed11ce4acc49f8987134212849a3926b0d8614ca461c0970c1e51c4bca85c103f20a5c04b860f28e23ab43f496ad13f631245e98c3f180e17e40ca8467188a1b1c9a3898711424a14b6988350c421c7c39081e3186e0394bc44467812e165c997815701ea03ec8fb9328852f05ecb8141c383f2081cbf19841012e1944c0d8c07032a1f4421583dd03862fe414b846717ca230c61f97f713f231144c988ff30725f82461c9fb13fa025c323939f09224bac255c19b0953191c2d286550686009c31a970f017a0532233c26d07ba1f444fd89fd012e06a408e82cd088e5d6c61b8839118630fc2d185f90f4627e44c388e7127a0eec25484ab049622f443f807d1e863d1478e881b08ce3cca461c0970c8e4e7c2489569004d20e604b967c852f2fe4c0d8c0707ba10ac3e886550c1e) (q (ReplayFast.packedGroup 6 0x353c23f85088f43183c04b8597037e17a447644ab885e03dcc0e8467814e03dc255981703f618ec217807f0f42119c3e580f72e22025c2ff8c170aee192c4a8894317de265c1eb81b702ce32323e5c0970b2e183c0db81bf0bda5bdc02784e68f4303dcc0b80f708ce01fc7a787cb04da07ec31d97110bfe305c2bb864b129a254447392851286306c6008bef13d227940ca843907ae49ac93e94792dc20eec41a8817102a1e8402e95f50d5648f23e5c4670f963d3e21780970c1e06fc2f4819b03f610bcb5785970c8e124404b939f0b4a03dc4f388c299df18ecb9d44ab81ee6002053c07f01ee029c6a28d3919f630542338d1b0fa20f5c2558d570bf205c4a6f44ab885e191c2488097273e03dc3078a6f14e612ac0df48ed8336230a233d81b085d029e07b842f014e025cc0040a7814e119a254c5ff0c721e8ca7497b488cf03dcc0b40a780fe029c23384a903f601fc07b8c170aee27e40b388ed1825323667793c51a3127e6a23842e932f27e460944a981ee10bc03f80a708ce265cc0081fb085e4e7c32384910c1618ec2ff807f01ee305c4f58c0117de279c2bb87d107ae192c4a68951124a250c3fd86c32736304412a8bdd107212a24cbd4cf287e511c67a8d3b0c16059ca1793c51a6d119e03f8467014e1f2e07b81fb0c7617fc9a88c1688cf01fc053846700fe03dcb4781fb0aee10bc0db816701ee1f2c476d3c517dd1f2e07b8c1288cf10bc0ce860b00fe19543f185a50be2128405380f730024e0c0fd84668dcb15dcb9144678c7617fc60b8c110aee192c4a68925191a09545ee40a78bfe10bc07b81dd08ce5e2c0538a5f14ba33d468983d70fa212fc69b94df02e2303225fc85f0c8e182c7ff40a7814e5fda233c85f0bfe10bc07b87e91e8648cc41e871f0e76119c307859725d617b4ac984ec88cf18ec6668d3501da157ca8394330c950ef638a938b01fb4e84949407f885e03dc1ad85c108ce0ef425f8a6d14e235146ab8d630dca03f404a8ca30f96346c21c83df00fd1f2e07b842f012a328c365808100e217046ab8a6f14e606743e5816702f649d4973855b0aba353c27f97b68f9710bc07b85c11aae18fc2408d630f9e025465186cb29061e6496546ff852e4b9a372c46701ee12fc6a2842f0b82355c2408c15077a180c25e87e910ca357c2b986e5288e5fd40b384992db624dc48f8425238a075c28646e58d8a1fa443284bd0dfa4d0424c945f02fe17467f081d320d103f607b84bf182a07141de8d630f9e10bc2e08d570b463514233860301fa346c0ca84392d5a328ca2381672db624c4264c8a1250a5b840f188350942128c072871f12ae353a07ec0f7077a12fc6b187cf08ce351421785c11aae12045398603097a0774a3881b70bb2059c0bd817f2db6126449889370da64a1437f898901fa13243728ca28993180c36587fb09921344251828f1a9e163c8b740fd94de29cc2ad855d1a9e5becb3b8cd5004e10ec07e8997106912fe23380f7302e10bc25f80f703f6180c31d85710c9625449af809500e21704609848111da134225fc42f0b8203dc0db81fb0ba10ef62338603085e170407b942b1a8a355c24087cb097e357c3628573077a01c404a84d119461bfc4c7944c877b03dc21785c12856355c2338d45097e357c9db87990ae61b1460a87cb032a0714240864314de29cc30184bd1e9e328ca2381672db64dc449889370942128c45088e7123e25dc6a784252daa477c66a843503c603941de855909e24f7a1dec7d10e3e5244bc3958f05b20cf41de51df82061d2cbb7931d0ab13d3e2b986c50fa2065424085a30c061944a2683df130e263c9e5948111ce1bfc0b384a3260e13447a78d4f267a335413c874b296e0eea25fc0f7085e119ca1585c11aae351425e87e910be12fc04580950932328c8f0926f0d221bea25fc85f01ee10bc233942b0f961f440ca8d450b82355c24085a30c0612f432896ad1946511cbb281671e925b6c498893d094612fc6a7858f23bd5ab63e881950c0603dc32886cb289a0f7c4c3948111ce128c9838d4f2df633523e5c7cb1a3550ae0fd84670c0610bc2e080f70ba2511ca158c0f0ae2559c4a889432ad351345e4542b8f963002476c6cb179117460b38c0f27ae304a233c42f0b8203dc32888ed038a1744ab480970c1e51c4b88942b1a8a355c6b18d1b0c8617e421c819508ce357c9b48987126225c4b088ca3288e5fd497581672f8616cc6a7847f0ac21c84a8f86c30edd4da6450928503c620d4072871f0e425e246a744679aae17e404b860f28e2346c5378a732a26165c2338cd526d2340c651536987be25744739369130e1284b8c9346a85707ec47645d191da071421785c101ee55a404b860f28e21744a89842503f629cc5378d451abe346c0ca96ad19465fd497597c30bde066c6a783432856335421a940cad5b03dc21780970c1e51c468d87d10b82355c2fc8a6f14e610941ef9611130e239c9838cd5088e025c307951325d606dc0cd817f27fb0d0c9fe8026ac231b1c9a35513832e05ec0dc45d1885e025c3079471038a170407b885f0b2e5fdcb089233107e20f4213871f0e7617440fd8d4f1a36328c66a819507be03b4a8993068ba317442e687d11a36345468b8cc70abe521ab08c60f0bd63d3c0bf96f6aad323b407b982291db10bc2e080f70ca2) (ReplayFast.packedGroup 6 0x3dc0d38a7314de346c6ab85a30a6e357c36284a71946511cbfa817b0956156c2c48d4f28a63354a9a8527029912ae5378a73097a12ac0cd81bf0bb24bcc66a84bf1a9e13dca8d44bf8ace514a253c0a70d8a1f440ca860300fe03dc32883df2c2252044c384a311ce353c983858929e633520d3c53703f60684217807f0b82029c30180f70ca227ac6008c1313ce305c0ca87d10b4618e4964894d12a224f44a184a109461e8460894472fea162427b967702f6069a0d0c42f00fe17040538603097a192407b87e9094e01c404a84cf14e629bc65186cb0dfe1bf46af81a10f96156c2c48d4f267e4d7c47641a1812a328c5378a73097a03540a5814525ce12fc195817b034217648ba86330ace1fce2a98d4e8dff170432485950f96035437f44cf83f6133a3e5c08b289e11f431984fb097e4b9c0da81a0899f10bc2538095011601c403f85c1014e180c25e864901ee304c5e486390d961f2c60b857d259225449af933f099e304425085890ff51f2e07b842f0b8201fc4f389eb094e022c05384bd0c92165425f81b50f96513c31984fb03425cf23e5c9eb01aa0a5cb9e44a7885e0674053807f01ee51c47a181b70bb25be40bd817f0a6e1f2c6af86c5094e156c2c48d4f114a25d4a2987f319a925d605384a3085e03dc6af86c514e606747a196f9194625d466a8a51aa6a05324bac31f27a922962c48d4f0ab629cc06a8147004e5bf4a29825b19a9129e0ab8a73036e05fc0bd819d1e865be406a8027094e05523e5c1fb0f9520e636296ce8f9710bc0db817f02f606747a194710bb201fc2e080a701ee1fa460a8c130c7214dc60b86c50afa4b244a9897710721f2c2c48c110ede1c7c390872518365e845ee483993d65be48008c1128a62f743f9c24f1e391f2e60a8c170afa12f437e8bc923563d2c14796ce89931fcc2da44a780ce0d24b5e40a7885e03dc25380a7012e20e426488a519f6346c6ab87a30bf251e44c486d326361f2a452c4c91072029c2178097094e03dc0fd87ca89532fbc60b8c1309522f2241cc07f014e164c21796a50c1e025c29b84a701ee1944a389513107225d45378d1b1abe355c0ca8641191a059c0bf88a514a2328a452c5f90b461f4436388a4991b5194217497583f620e621780a7012e183ca89947100fe164cb528537094e03dc328952f182e300460a89e70c72065441c816702fe25d4528d68525d6178c0cd802709f60354add80b9029d25d63e885f90b46305c5e4981f114b0f7cb089481131212843699426907317e44f38c15012e183ca388c012a26164cb5294472de24c9c5e484e72c2212344c8802712aa60c434f856b182120562b58d348ff713dca2781450aa51f2e5f78c01182630543d183d70fa217e431c9819283514de38c807e899310bc0ce92eb014d12fea38926d011602040bd84ab804e13ec06a944e894f10bc03f80f70fd2170430584a70956029c04b96a50b264a84245936d0f32139ca5a84af14de292c53a8a5114ca279c2ff87d107ae15ac31e95868957129c217860b00fe1fa4a1f97e5014d129e217860b00fe165405380970916495c975446783f6279a053c0f7300234e203fc0f708ce351423380a701ee01fc67d8c151aae05c498d81c5094b24ec44f89e48907178c0cd92c0814f119c07b8d45097e119c0538603097a12ac07b842f1072182c32387e914da29c460a8d5f1a36071432186c50ae606543e883d70ff65f644c388a5134224744ba88e7191a33542648d6310ca10e429b96e1106a0eec30e8817102a129c2528483128a22dcafa826d0dfa46ba264ca6f14e61f2c2644c8d8fa2180c36287fb130e239c0ca843503c60eec16c82ef2f0d13266af8993194512fe23380a70c0612f425580f7085e20e43058647182a346c0e281950fa212fc6b184390992261c9e694788993180c26444bf81ee119c5378a73014e12f425f842e895703dc23384ab1a8927a625a85f0895712ac21786470c160674ad680a7097a23bc0b38603287e03dc2338839194630546b181c50f9e230c4c4889713cb108cab74509883655ba255c647085e182c05384bd287e03dc23388390fc6400c5378ca30a120fac2558d5f0ae65f64476c975132512ae3058647095520e62e08cfa88cf03dcc0b883908ce029c07b92033049230e36583eb0ff5119e07b98170bfe18ec05385710c9620e421780f708ce25440fd89430c16191c25e85ff180251e43cc948e907303dc03f98068f974cb479947a1aad23002233c0f7302e18ec07b842f014e182ca1f807f08ce1e84af887cf0ae21f2c1f595e08f9717fc32589511286600c3fd47a181ee601a233c60b033a169432a87e3200617c42508509302e17fc2b8863b0c96119c4a845098c16191c25e86c50d96287c65284ab90be4ec4a474467a6be182ca3a84ce814f01fc21780f7014e119c6a28d391ac633ec60a80970c1e1f3c2558d570bf205c4a6f83d72f7a06fa255c0f708ce351460a8643038a029c6b187cf085e34e4307809700fe33ec5378a730fd207742d28647273e4c4424884ab1a3606541eb84390f4221946af9369130e246428485c70f9623b44cb8d4f0ca6163446191d91072114a4cbc721283a4eba476c09714de29cc2ad85611a9e194c461819b25d51f2e651823d1e62525485d450987ae191cb0894790ff6328c3cc9785253a))) (q (ReplayFast.packedGroup 6 0x5540e392e6aa5f217c6dd551b87365d7aa89c0550056047c03d48378d0e20dca75c485120a22daa74c00d02294bfe30592fea9c309dcb045187a9c242ac8c58371230d5386a7090c706be467aa70c35d06ca42e2a6fc0ff25f508c64929285046152de12182f09e971f643ea868124ce3d2aa58c707082952a600a8266a91f1844406548980b20b641255483a11e42dc13d9070a02b40541b790b8a9033c44a444b7596ea2e12a3fc7d3077541ae83591b306ee438aa3ac15f030951b621894bca8ab06649e85453909a01faa1ec7e3108908c629e82310b9a4ffaa1ac5ed03d550b639f87f2a5ab20d496a853ea85706640f8542797de33ec0fd8c5ca83b1314242541b823a229469c85811abd4156827905506fe4052a02c17108463d9a496c92d038e5b129fac70d05694f8638394a8a7bf35744278d58a7ab06743ed96f89b37216c6cd53cd90c64a2a249c7c10c12124a9e5c5612e294f261059644a78b18cc9fa498b8c1a262a9dbc5f529d51fee0e687fa8b6317d42d853b58fbe50f29d8c5f72db54b960a292e4a717071cad15315927e4c529b8c85f28fd1eae01b87aaa6db191ca4753698aba4f820d1c19f03454d4e2fc94e0a6a31834a1652738aba49ca9a0c7bd25414cf62ec9404a6672c5442d8b34a63b4c74429885b166d4c7658b884f162506ce32a81b2a5f3104c20b82fb08a54ba636d84b109c94b2e376880aa58b111c42252c38e7a587a952c6c92d9d4a4e3ec8810a4f71c8464f526d8d2e4996026823ea4af094c154523d8db620427fac3ff07993d6e7ad81331fe948a62d585a906b1480e2ef8552a3c3010ca7d51dfa8760aa28d5c697053a4b0a8d1c8350b9a553a8c8c86125e1030e15780c2902b35a44278d64899f20542678d3a902b15f440a5069a8760aaa828c58902a1400e3ed86ef2bc6203a800c60925493ffe37684e89ffb398c31a4f4f8dce203a7a5c6e110153cce3f1844d308e5fa2745d7ab16ee0f5c5c044a9887e12a493d4c8d8586436a4fcc58d2e392626371898893230124aaf498f8f1220a2130c43f049e54d415183c505520c241ab869704c1262636b868092eb0394ae5493f8b4e52c248bc2c1224923b62b68d34914b229458485831a7522962bf857d16251ff62d487cc8ff70d540b247f58b822c3a3f9c1030f9716243d0c4f70aa91bfe3d194788b6318e42d846158b4a174632992f8892b12542df45878ca613dc2c395bd0e2e1c440d345bb809a0a8a29bc5270a3a1542266c309061e09743a286808953097418844a7920a258a217c4f70b0a51ca1c6c44725b906ce27b8747034f4b1434041a1896a255a07bc4af3051029e36b84e880ff1fa407b842f00fe192405384bd0342069c0388095094e29cc5378cfb19461b2c1f584a9071a06cc60a84cd012a19242d2896d09f61c6437e8e8f0a37073c31a438d99460fac3658c15071a13366ab84c98f464c6c97487f4871b328c3658a6f14e612f432487e90c164a942df87990f6a1f1c23f838d0942128c6a785892792524438c88650dfa1742254c09519460fac3658a6f14e601c406a814b028a30549738423045e23946ab860b02fa4a942df879908fe146c1c684a109461fca253c42f034e02540d080a700fe03dc32884a90e3207ec6008195094d12ae2b290508953068403f80f70e32601c0fd80f7014e10bc0d38095300a12f43f486fd00fe2f2460b83eb0afa46bc8d588650b1205246088ffd03c203b48d1844d17b90e3630187f5122e13320d3c1a1014e180c07b81a719f60e346ab87a30956346c2549478895712ac07b842f00fe06840d38cfb071a355c3d180a70a6e357c3628603097a1924a238167182a0714320931b099224dc49d86d30f9e25dc44f89891ac61fd49de8cd50c2a1bfc027849d031a16ec34a86a302c243741af91908dff1bfc94f8d4e8dff159c392876e8c2b031421181da895703dc0d081a719f60e346ab87a30a6e357c65184a92f690e36053842f00fe03dc0d385371abe1b140d08cfb14de29cc32486510c164e7c60a81c5095650fc68d81950fa20f5c96689871312263c45088e7112e25dc1c68167030218545288cd5086a078c1dd80e505de0b64bd3814e8c2b29bc5398603018a0354013842303b61854a4084a31a9e1624a1a438d8c1616942df81bb28da0e3424a85e9266512ae3f480f7085e06840d38cfb0a6e357c05386c5097a1bf465181b7030208dc117832b213112a64c486d3263630520d3c1a1014e03dc29b84ab095227e40d344ab8956069c29b81a1014e01fc324842f01ee182c9cf944703021bfc0fd89eb13ce1e842c494548f43180c3288c01182e2fbc60881950fa21b141eb84a30ffa52044a8861525911bfe2be968e8957069c29b81a1014e10bc07b943f288e182c254c16703f6305c5f78c130afa4f120d3c5370342029c03f842f01ee19440d381b702ce07ec25584a8899f15f49a944ab8c1606fc0c884a78fd2601425e86fd0c0630043d08c1717de1f441eb89910afa46ac745893f0b12128c60841a7885e03dc0538537034207ec5e4819d2452305c5f78c130afa0fac3d1869f24ca4ed20d0c0a70c0610bc03f80f70ca217040d084a7012a069c68d8d57194606543e885a30d960f7c9a39481130e128425188e71a9e4c1c2c484f730123352253c1a1085e01fc2e080a70c92) (q (ReplayFast.packedGroup 6 0x56fc3de92b71016487c23c8695009e53dc2f387d90faa51d491c868083d307a4a5c57ad8c121ef4930556d812e4bacbde81b7032e55b2494c9290fd65eb2a0ec0312839629e87f828721d16296c038f0085cb43ac7f982e5223149ce2409272b1470c0cb1b58a1809e126230ac6450c294b463de92d0b13f0994b1b87e110796276132963504c619c400584eea8e7162ca3947f982e219043fc589bab02557411b58998e4e61baaaac6472aa9625e25e97632d31625602a84c500f6543c3685893880625fa78ac2e500b23c54c48c0ef111622f2c47ccd719c621644298ce9288a33aa9dfc521277d3b660258ed8b11b1a54a0c588b8c164a72442c03b11095b3e0ac96ce92fb257c4be55e984ea1aa402c95e8acd30564b3458898d52579a618c04529192c7e58d8b0910a62c7a593cb27019203346184b27964e034456b5887872e53eac42c09523e9361e61982131b0d512642e9448a8131834a0458838c1a1f6ca4d588190ae01fac37d86f27615576028955cb0ff4f4c2f85529894613cca9491feb0fb02c4a7357e5afca1a7abf8c61d2fe161ee3e99872ab97212c2ff856530f2572c492892b129a268c32586192da561e62ff87cf0c3a185c4cd587790a6213468658759cb639641d68e268a7713cc29d5873ab6a1c9c4a68925250a4ffe9ff96cab0e3169495b95bf009e2234a46586f92622494a2d553b8fae20fa4cac0ff26de54ec4ca814cb0db072c31a586b881e18d2c34c7d7281d40063e29000b0cf11140f858658de6614abd7c64301965ebac31c6470c695dbe308892ca5ff02440de4d2d8f8a4bfa68ec043036d302668e8c09042634b23e0c199251a5dbc97347438e8651123d8c7b10f824a62c30c0950379617e429843119dd61762138472b0b7183440858598c1a4e0ac2bc5eb09cd615631986290b26123406b852eb0a71834276551b8d42546ac28c22b044e0f12c27c849109632e2a0ec687283961360e58449082957de09895f6abcf092caf386ccb09721343e78834a0970fc436587cf20956126224930cb08f474c89f82e722195dae3d1976ab08b48a431a584381364812c20c19702f64a42919d2d7246560d63d183ed2ed560ce1158229083160c60cc81ea864b2c546b2832519b16096674832116695fbebf79825194a0cc4572582586520cac5895823817a0452c0fc12702423b2a545c6551515018e0cd8062b03b089c114830cb0333b540988f548907065c241528388824a0ac0bc1c903d5603632491e8a39f60343f887ed239d60368ea87ef23a1601e144827d20e55df635787032d29415629380de92b741544ad977ca13f0dfc84f436986d2461a8c0d18106c60de48505181a15e0db48c047318e6251cac02c6112935600e34086f728c31ecc1a89460affb0b6c39557f78fb60f22587c19d07912b465688b0eafe74a3c9d1804103194c1e1e99306a90f128ca4354a38c224d628f0c24f2946478415457f18b9a14fabf4d43b05495b369f38680a8575b34a1552818fb64a02596c06d04cd2b46596821315a15f96118894cafc3111420957c5a31a43241af91a0af7b066c0449204af6f4b5c41e57b5932a23baba0c69110155c560d281ec90871f5c421565dae821714951852b0c0e50624c0c2f70d6a48fa24ec69509391ea62d7888513021ea2b2dc5350ec2364e6a88d8d10a6364a6cfcd9f2e225c5442a88491ac5219e35a886704d201ac2f84d119a22340442c8d0eac3b4f44229561bacba2c42b03c0d9016607aa8c5cd390ad2353a825c85929b11e563ca96192096596c564504b83ee07ec58847958f2a5874b038adc8f2b586c5d8437d802a0034050436786ce0df43ca837f06ca412a1b3d18b06ce431c1b790a086cf0d9c1c090aaa317404c80b8369203d1e561be904706da417a1bec38306fa0dac8c547918f221e541d257ab8f1e0d12bd3c68d070600e410e5791801a08eabc0c68904395b3e1d696ceaebb09c410e48db8c1e236c013808909cd14ee9d897810a7555a697397f2997732ecbae8ca6a34704042c7956883c34a144928721046207848d1578780be54c2bc2c199037e5b14bb7c1492ebf071c0f5575d84262f5abadc19b01f207aa245c0970c1e19142458f290b261244273817d11b603549f85751aea22aec1078b8eaea308441098ab8ae7b5cf4107821119f55cf657f8213160105ce0ac8172ac9309cc14290f4a8532be4a1485a096b72d6c5ab9649171d5ceeb9d973d20420d9c856573d86fa0d94826573ba19241841b5918cae3b3cf426291c4ae3312c427557178042004c06e5705803e004406e4af98c1a168219bc4fd0ab10cce57c8333066e335a57ccaf9066a2bd26d2c017003a04526cfd7051b3e214442d8da29b3f367c4298da4ae2b5c446b3884b1abd5c46426885710b23682b82c8151ac1265e2b08996ae071c8411856fd90ce09a435a84eaade3089411382a2a9b317fca6c56e385560a94030826aadbf0c9cbc856db8892072c41f88410bde4a1c0f956cf92be21ccb02865f0689573e34384c500fa573c24256cdad9a07b2887c243221d5b360df81bb00be0104ad956ad80865a9634b823cad1f090c64756858b9e0eeab22c31321d158262d585a503193ae675d8e8d0fda3ae2af8c8270c6957868bd87ef22fd56ee0cc805f037d561e30581812e2d55a60cc928d03d6) (ReplayFast.packedGroup 6 0x26a43938a87134624aca2d85cc9387497c300499ba53a0e6c2df49418c0205b432b87e9133625044e489c32d3927264a0899b0cae05b43f494c51387066430592712eed2706323893e93531c9c2188834928326a42ee899b039625040b685ff13ea11f42d396c71382298c4f58a6b14fe5ce43e7894f0da64c6c52694a714a6633451b844503d9270623e85a72d8e26a44cd98e9222a05b43e789f530be177410996ef13b926a6c7a899b128205b44fa86570fd226a44e092712eee0664b5a49c1842626a62ff86570fd2298c4f58a6b2e72253c369931b149a529cbbb8199041a271a4cdc47d0b4e5b1c4cd911514c5266e2249521128227d40b685ff2e722534492855f01ca541c38f861b8c364aa24a0c16d0fd2211c5588637a81e186e2f792ce8c03275cc7d8a1a83271c84428883482db05b4539816d2cfe18040c9861b309e083c54b461bb09e26a410589ac8c0305b453945cdad8e2a320c9c16d14e627d4c78816d032620ac33b8671003649c49c98a59147e1d5c135872713fa082c4e798d70c3628920c9c1930b9a63c20c9caa902db63c4c8398fd02da18040c998f331d1064e2e6860113ea19dc3388aaf0e9a18dcc5b81928c6f5ac45248671003649c452d826b0432274cc6b8a2b0c370f6412191008c0329fc2e6d3932ab1064e50489d282db63c4c7f990731fa18dc4fa81930b9a214c23c8013004a1c9c51b98b7088a271c4f595bf14d6061cac8816d01a220b47b445cd90a627d433d867f0cd219dc338969508f229dcadf8a6713d6297ca2d89252a45064e2af863b09e6272c51987d32b5e1f4c4e585cd0abe18ec3268721128218040c9864b1336253430d893d09464e4c4e14941939617344e485fd0946157c31d864d0c96266c4a689510c362494b61894101ca0644a2a81f1088a27024e4ca39316e274453389c89473270452196af147128ce2e69271272628ca4e5c4270b9a157c31d93932a424c2c4e080e50c02192c4a6892504625b0c39089c3b20228e22e6c55f0c761c9c2e48cef30e6109c21b952101ca08c4bf2894d150a5ce4306860122364c2c4e145c98abe18ec2e485cd0c9650cc9d7463793ea2a04938939314aa556451d8a930e4e10dc3e999170c6e20d44d189a51256255432585c70c0214f44e5991981ca5152c8bc85314c52a064fa856b1502299c5485915929a4becc89c0e5046118de31b893eb223025c275590f85220a2c776590d8efe1df47ee812322ed4fae34393eab20f641c108990b843627aac84c60d09d5641e4da8213135964163eb885d2ba1640eb4a8a00a7ff1f4c39093feaa9f10b4aa7590194ce290a99fc6c9267d63fec7a98fdb1ee275cc7dc213141d63e63eb95d0b1ef07ec10389eab1eb11f42d396c6aab31f5cc799559255163ce3eb8861281d63c65028aa5042629eac27c02100365154c5b8114a10b44dc88f82c321093306c278cc0ad6b08644df54c584325312555c6770cf619fc33886692d2a2aac42c8aa0952f2a5c4df56a981fe60c288ac21313e1424e2d3847b0c162a2a504c20d14114056b5a911506c60db480a50838aca5f924d7d6a9143626bc10889d69f2f3e5c849908305763df284fd18731de427c8c058efa30e0dd48c04a8588f256fc5425693a62e4a42a91ca730aca29ac31c86770cf619fc3388669123224c44a6869f2d2a29dc38c8a6b14c65a4ca9193b0b1db0f6419a8472b1d7086c56858e984262822a62c213137d2a7623c95bf15392a5e10a89ac94cf165ca6249e388f2004c0128021003656fc4f149f593ea2a5a2e1c7c50b8527d6533821313e95c2e30585be927f195c0e5893e8b87182c2e156b5a22a5ad41b0836b21715ab615096aca2371f6c32b81a52e153e5e7cb82c5057e446a7cbcfab056e3e5ac73c7072bad63966aa872519b5590eb218c74b1c708bc8474cc19982215465e58e18c8e4a728bccfc50fe23f7a86ed0dd0fd61fb48ac90b7058a3f0a86ed17921ba1fc485c82c51f89437686e82c51fbd45e68bc87f122b54dae902860f26d5637e026823ab1bb3c6ca74c12d1dad24460c6800b29d1243e7d38f79056e3e4a2e9cf8b1f4e09c47ba44cb8c9a157425185a30c7e1204487893d0ba623dc488892b09954ce6425885519d521c699c8870b1b725b467058d9b1b2413c0d88ee2b1b306b40d58f2ab1af0664c4258d58c921742c69d7f5052e009aa63d5b50946531ac68c56b0e425f9297bc60b251a072c0dd975b25ed633e2139520b19b10dc67758cb83d618cc95358c989464b52c63c74b288963163de8828b187062482b583582d61904c1a58c184e245621a6c7b70699515e3ed9456b17f1f7c1ab83c88b87060c2e157f7afe60d54bfb53538f461f441eb9352a003060c80058bd8d2a202ac5dc0e525f562e604d91f4b16f0664b77555b821e4e42956c047255a061a265c4cb00e254a29b4c7d3086e4da2a40d55b29f549169229480869717dc240855d09460d2ac5ac21115a152ce37694b2aa1b16aca8654b38c2252ccaee54cda99a614aa59c5eb1016139427687bd0f7652cac59c4e10b4162c62409198b15f51643878f4aac530a7cb1458ad833606fac55c7d90daa2042c54c7d90faa62a2903d20722ae43f413790b4a40f481c84b827720e9481e138828321dd33ce2f78cf30136204c90358a9a9421e2a90fc6470b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x177c2ea80a3013a052c272465f8cbe1a34455c09901bd1a3601f85a50b56061c6f681ad16b22d140fd8b968cbf025406f44dd8b4a127c726803f097a0fec72884c11c9e12760a5905487f7018435a829f2c7e1a4405186fb07520fea1a2c055025201ea126c24d1bda06b412696ff0689116e3f78c90868b00e40038e2508b636ac71f828316ba0a7c411834488b709346f680390b4a178c2ea8071051206bc0de8b7b10463954bd385af1162393443f83451c7e116c24cc2c51b89116e2d2804b093a4efc25e8e4f028201f21a2ce550bc21754728880f0fde2dfa126c5a50312178c2ea85ab031a01040df403986e20de4723803590463952014c0472c11001e014800706e20d7c72383ff1c85001e13885a5007222c443f80070d1e1a343448e4d1caa394424f84dd1b8a36ac01a8057026201ec03c84bd035e23ac6f642478a4e1682003c029000e0eb472183ff01cf391c1618e3e800f039c6e28039049a393401e88b110fe22ac439895f005209c4120822d08b612640038dab00ae581412386ab1ca60d146ee82d91c7d0d166d58e4d068a38fc6d586310546197c97785470f061d4ca0f813d15c5197e6d58e4d0bbe175472784e7098605045734345823a051c03d84c31c9d001e24c8e3f000e0b6445981451bb9001e12482470cbe001c02c83451bba390c11593b2916717842f182d905b63774729805f276654c42a396f91c9e050c4d84499859a092412386ab00b2394c1838ddc88b709042f085e31ca21aa49d3960500b236ac6ee93b32df20a9450e40e7805200e44558873049a393401e845b115e224416480e682e718c420b40e79c8e039c72a83ff1c8612646f681ad03a605ca24cc041073258221fdc1a90fd20fea073ce4707fe039c721445b80720934726803d116221fc13884991b550936458887f049a37142d2845b116636ac26d851f27d122ce01a82710933015cafb445b849a371401a82711c9e116c022804f1b5637b402b813525c1116e7278dc51166252c458887f0c5e1694312845b1ca21aa472584bd289e1262725c6cf0ed638fa22dc5a509ba12746d584bd00ae444a126c5a5093d00e62d280392eba00f401a8e4d093e371201cc5a5007100a62d2802900731a3c726849f1b8a0b1471f4029849a22ec47988b7115a17842f18241079a4f2472583af04e216942d5975d005200e46f6845b07ee06a40c3424d8bc2178c12083cd2792392c1d782710b4a4f1443988ab27ea4e9c1268e510cba5d7401e802f1c9a13746d553f584e2169400080572eba5e046d5868f1ca2137472642ed80b20bb412353c986b60d7c9148e42a78b392c1d78271278a4f2412453c5a78a391c72583af04e2197ca198e43068a001c9fa54338bc2178c12083cd0b5216ac2128358a7eb091c9e4c2d71c7d4f16318841b08294ece01f85a70b5602c4bfc536d9bea06bc6da52f38baa5d0a970c273005e0ddc0d796612eb91cae35595fd1d5a1caa8c3c8bd111603c28c0c4c30a0e2ba43788b18a237361c6a54c5187e20f7462843ef87de3242760c6630cca1d3a6b7c57f0b0635ba75cceb91d821fc4748411180360084088509f86ea0ffc80a501f8bee4b8270cc60f013649da5cccb990af615dc58d4b999632160c6b6495b89822e622a5c6530bbe152c31a437592b60dd470c901706f2417a1b4c3692302461a1b4c369213d0dd64ad8e1906e20dd480f51158056444e09a807aa20305840c350ffa1fe0c8419c8ce2a1ff2bdc1918b2e84133ecc5c78b11041230527d9d3c92ea22d3410d8ab2947f3ecc7d6490f921e28fc84782bb20fd28fe16282bf222d28dea48944493bb28fc51b821313b920de0188836a1e300c4ae749d1827e2742877c86325a10d2e31f834aa0ef212cc3c506d90a251b27b4c36f2cd13d960a297688e6313f439848858d1622127b1c85f27653c16b59816c9dff18bc9e24e2f81825ec2677c0c127e9124e3228492997f52b40b64b2bad3e05b255ec2f7247e19b4aeb41b38e8206ca254d81d0951077e2ae81de952f217cb934a938f9e5b82546c60b26d9263e212898e9187180c461483990aa20e2543d7672ec92a1631f94be8dff17e437f4a818132551a533c08325e511de3ef983a87e711dc1f94a638fb21ad4aee4a5f807e51ea52dc04b093e14aca9f948c94b30c14aef4a55880e4822529ca25165e2e8c1048c44944b289455e8211169d289610b8a24949b0dac1b790e2892b191424a4a49a92645fa521ca431492425c13d90d4949309d413791749487444c877828720e91d565218a490eaa0a441478f049493290c77f90e9052643fa521ca43149209e413d8f2e9493290c78c828122b1290e13b827f04fa3c8a51dca431476520c13b827f2131290e52198a705060a2c8784a43a0e241b41489076947709bc13a98c09473195c31a85e303d928ce2af8b2a94573d947b783631ec52896597820d15a928266608cbe93eb183c4e9c0930371274609e81311f5d272e4e58d752faa591a4e5c9cb17622ce410c8bba939759b471749c990be21024a0c611286118060c68027033625b20b6c601128205b24e1cf671ec20b0c7af4941b1ee29ca300c16d03ba07e4b8645cd80fe1e520b6c94102da273c4fe820b14e505b64e186010332250432b816d0fd227d423e85a714e62aa43e7884d24e262dcbbb8a3f0c1e) (q (ReplayFast.packedGroup 6 0x20a47188ea70ec60e4473d83cb1d0a0eb460442d78576001cad4850507661ad4b32802d006a169440f8819058e38c46da8df51d4e3aac099802b049a015c45b88bd120a21fc92482d6805b00b413c826f04ee09b4706958b1b6100b61cb826d0576001c6f583f9045a0b1c9118e31005a38dc2028e2b0f5638b21fcc3971bfa0a0c71643978576001c1cb86b505bb08a42d485a705b90fde3839252872f0e5c1fc83f71c2d0fe614182871d190e5e15d8007072e0ece11485a90b4e1c1c34e8680872f1ad41cb828f05263a321cbc6b5072e36f41488db0872f09b4176c6632cc50b76383933682b309ec26e403582b200d41628e0c85af01ec32f8e9a82b30aec00382290e161a9401a835b1be63a3416b8e89058e3a142028397250e136c73b8e911bc238b40ac83b304f6137491597aa85af0aec00380350802088e1638e84806b0aec003870b045217842f1868d058e4a1c35282d705fa0ad4200840b002a02a46fa8de31d4639ec01a80330522088c0ac8e3107960b6402c84dd075a28c4bc642d78d1a18c416b83972c610b5e15d800704521c2c34686a5250e0b1c2f085d505ba1a8c40783f905da0b5a352c5a90b4e1abc34b868085db08a410e82ed0fde3aac40f8eb885db08a410e8ea3103e3aea16bc5e10bc609041e6835b05da0b5c197877d18110fe61d683af1d32101473f42d78bc2178c12083cd04ee0d6c2d485a719320fe411a88f10d02257c35282d72912379a176c2771bd23adc22c83af05da0fe447988ba8d4717842f182bb000e1a3416382dd04820f342ea884708da20342128eab1d321fb41d5c3af1a3d0b76943822d045216a42d385e10bc617543c784050d46136c1e48847005a38ac71a880d0fda0eac10e869d1c721da46048ddb05ba1ccc665478f874238c41a489008d47101426d881f1c79136e2f085e309b50b5e16b94e08d1b0aec0038489080a208c1d144db920210041e44489858a0b1c70843958b4a177c2ea839487ef0a447064395b05a5d8c02284ec87171a9c34282910fde1222124c5a90b4e528201ac7030069062e14d962c82e71aac12440358b52169c11386bb04ce1a0411a8699074500b67188e3b072e37f2003c0071c0200b4b3280071c0205cc016838b1caa062c01a8e4d1ca238fc2d285e10baa391440782910fde136c1fb83951bda16bc5688cb7012a06b45d044db800e1a7470043f7800e38040168043047d0e2e2d485a50bc2175435083970715062e0c58dc5026e38fa1c5c7cd103620420c5c0071c0200b471f8225276637741c5812d03150e2e0038e01005a010c0b998871caa00d47268e510b4a17842ea80291bda391440785af06f61fbc684418b800e3804016804302e6621c72a8e51006a393434385a506b60e541c58e451bda390c3f785af00761e3c56887a90296130472740359ca2001c700802d008605cc71f82250b4a17842f185d511261a8c26d8e4f03164ecca52823b310e37741c5829b01323954407812f0069062e2d280071c02224c01684db1c9e1a8c728804302e638fc2f085e30baa371409d93b90476621c1c5829b0132395440780359c8a390c1e58e250fde0eb4583402d9c8a0fdc0038e01277236ac1fb802d1ca2001c7008173031637b40d785d50bc606f42ef8e4d09d613145bc837b00690fde0168e511b56001c7008173031637b40d785d50bc606f42d285df0bc20e5c72a880f0fde2e842d78e4d2872224c28f84ec805b36ac0038e0102e6062c6f681af0baa178c0de8e3f051e16940168dc507ee0a745b2868d072e39542d792231c991a3600392b91c01062e2d285ab0bc61754026839503150fde7128057005638fc099828f02e606bc03c887907ee1a3472183612d9d1a362d485ab0bc2178c7fa835887ef38fc1478173000e38041ad838b2d9e390a016c0071c021a5c6d58e3f051e05cc0249671047e070414e835b071637b47128e43005a06bcb678057075a21e44788079065a0fda0b9c0071c021a3445680071c021a343d6839102e51eb67238e3f1c8a118445785a5093e39340038e012ce637b42f185d51caa22c42d7868b171a06f413688af0d1a0d6c71f80071c0208949d99665053637747288e250fde13744be87ac916306b472248af9c7e391c1638dc4915b18c4b12468d800e38042d285ab0bc61754456868d0b4a16ac021818c915b391c4568dc51c7e39142308ded06e607645f748ad800e546470048378bc617540df468d809a062e0df818a8cbf12f444944dd8d52522224cc045305909d634482750d521b3a1fec5af249222142b88c3e87f74b9c4e543998d221e1c37c424d85b660da10ec6af0439001e0038e4481cf131441b4007800e039a10ec5a90b4e1a44a4f40398e061d42003ce3f093238fc23582830b4a177c2f185d5049a36ac0df81b1027a00e424f80071c9a394427584c516c500e66d58e3f050608b41558007800e389435a802f0072169424f86911c9a1a3c10e88af116223cc43f83fd00fa1fa425e84c30dea1e1c727424d9c7e001c71282272766377409686310bc607ac2d38061007e11ac141824d007216a42d2849f1c9a00f4347821d115e22c445688f31216235426e84850a0a0e6435a829f0d220fec133868109c20b343818e4f06761d9472943999c7e11ac728865f0d1a06a4b7f83fd07321fbc72a468d807e) (ReplayFast.packedGroup 6 0x3e841378273283d4a763e894d8a4a7494c94e82c3058a3f4a94ed59d22d1494e863909b058e3e128d9c0fd2f6d421684291b3057a494a8d9d29d2181462605a925c9f4b51b4afd41ff83fe46248568379232938d67af8e35202107fe0ff90bb06da46ca7c8cfa51f21524e48794931995527e38a87192b7e4ac4027939729195256b1a962b0299524e1af83631c85137616c923509b9520e0179432a8db002c00a80e0a867015c3549510a83f3c6c15e8f08a7eb1a143f586a4a7d340ec15b902ca79317642ed86c0a78b0b547e853a7a2760b847f75395abc245729bfc03131293e1e23e8f86a6db44847d882c122c944768b08fad058244723d3c7a706754d3615d82c722714cde786913b049a439a994cecf1fa209347c652e1853a4b82977d2ef227e0b1c7d152ef85760ae47ea52e18d6a605295ed2bd217642741478efaa57b4af479882831e4d4af61449494a53b421415c9096a4a744dc15b9162a4935cc4924979d22d54926a6b82b92139154623d847d0aa205b2074c34f01d148ae39c86d70f1542de05a90b6a30b4a1c39f8cef0aa544f624c84e4a24f4394340479186a21edc3c887969f574bd44144f7d9f923eac1618f7ca03f18fc80f507fa0fe42bc89682b722a541fe8939117058641fa893c2bd0572423a872c6470f6a20a27d0cfa121ce0adc8754fa185860af48724f8788f640cc0b64e499c92567c16182c71f0d39267ea90c9058a45aa399c73f02da1cca720c01f2ce9063e3df818e9ba353fc6e88fd3057644f26e8c2c705723e826e5cdd11b9640e26e8d74f1b97372c1b983612299372e81d835d206d371e6e38e611b960b047204dc79ba239241638dc69ba30aec15c8dd0a0d7546483594e4a227007400780e0a16f00fc070509985b2439a846c2b722b542262d29862a0d7010c0a650338b1e154a815c01100460632814c6113156499c7a5948e9feb065c0c64f75836a5824b5b4f41802e002c0c64f0b8086539276fc0470092405275dc60b1ca93ae6958880c9d6f16349944e998ae612042864e8d9d1a06ac0d68f0a9d1b3b7c0d8902a9cff00fc52f96069cf7010cb3294fb101539563238e4fa772393a2e2c6470b89394e15d903720820d8c81c4e519ca240ac898836f224d3946728903306c244a2728c37b06c640a2727d4812539393615b82c51f45392e84e9125057e3ed2723c7030ef63d02722c71901bd390e7c282bb2111260e0078163130538fe00e800f01b138f600691849c130d8c7044e3b9f0e427415d908a9c730ca47ba4e378daa499a71ac2bb201d38b61c19039056e40aa715d06b1c560de41bd90209c57415c1c190ba9c4b1a84a524e17853a4ae2700c043046d37f630892bc9be705040948f5a9bdb10244bf4deb8e921f849624de78d6a58b46f34de98fae616a6f3c19d2746481437e4cc1998232ea0bac66f02e932ce6598aef0aee2ba2659c5830af232ca6f0c6450c124a726eecddd05120a3c84c4ddda2b20a1485b4ddb97a6081c5e44dc58c1e4e6a6d2c58d0ea124466d289109b7b18cc31480d70b1204042978045029d36c604c937e96b749141e5421583324f44b6384fb2b7604520ffc35f06c6438a0fecb5b03fe085410b81fd18dd36ae3ca8dab139508565ad821503fd36ae2f585db322135c65dd9881188935b60c49101073d146e15a8cef0a352e965d2820b188d34268f4925c99d75b240f94ccb999633ac8a7835f213533ae1bc83632119332e8ad908f06da452a65bc3e319570c6c2394c99a876202a648c611269907fe5ad95ef043207fc56f4c81aea208341044ba1817604525a3cc0f185e08645a34b7b8cc6597a140c28105ce22d25bcd80118cd2dce6bb84811b292dc66b6821318392d966998d6d10a635c25b1c7af0f2d22d601588b495c72b8c66a8ce310ae33925aec3530f2d2d6642d8a3c96ab18242f84b078be20016032800495cf06c45b64ae395c6335c42c8ce895c7215442d8cd8956f19242974a318c1a139a50ec16d0ea24b743a649b1853a29620e0c69d038125f6ae28f3c92930bdc0a6430b844e08a41854933926607d40fd8b7c92672d541068c5e870f05c41c348f383f6282a478c5890aa123ae0b8816b171923560068932917707ec63948b983325d6c9ca48b388f605b459581110e761562458d43f0f2922be11b8f72915b05bc60946958d2a1a4c94e47ad840e2eb23d5c1f918bd1ea65d6821318bd1e3e4a487288d4b016435482d92bcd1a8e0fc821319011a3697381b88cbf05bc5a645a791724a720f6c1ed1395136e02696a489131a74a9b43f99e360a048b242d7a48a0f32084c4450211088e214842d19d505ce16d8172806b20641d3402d805a1094244402d806a0aec00380c50bbe17842ea82d7084a0fe401682c71d4e3a8c1d9875f0d82094cc73829b0446378cb80936d02460b8455b8b7316e205443c498aa805b0fe421282d7005a00d415d80070bbe178416392231bea3a9c751869d07663a6c019875f04761b040218abd1b6a378c099989487f3109416b83f91032088c1638ea30fe23ac21fcc42505ae0b1c7518e850fde3aaa1cbc1f313950b5e01682bb000e08a4062862f0b52169c31287070766599416b86d913121e1c91182c70a5e10946da8e9b1d3e130c2838caa85af0b1c16b82bb000e0ecc35a8035084a17842f186251d62))) (q (ReplayFast.packedGroup 6 0x12ac8d2885110b65b74b6a8b332cde2aa455386110b5a066407f81eb251a071c97381b92ae25ad2b6ac85110b65b52b6ed6d516662a9c554976f2cdd5b561058ba6ad9f2ccc5538aa92d8a320a8d2c421234947f60cd8081037d4696b6785ad2a6e5b3cc5b91fd0f2a12ac2d6821303f21ecc62f8c65190605c43e9842d07a2469462a98ed11f223ec94286d3032620d463d871f02061fccbc48c792a7f4ec463b51a594360254a2391f51c7a066c0cb80272ae201340a6953f02060c0432d8c7b0e4246928fed6cf316e1e54a3087bf2d9e0a5c21284ab316e5b6c10981f90f66286c63296dd23fa5b52b70d8b118ed47f60818611012a5fd48fa8f430bda066c407802728761d148fe56dd885a1f4c50d8c7b0326269c47f98ed18aa0254bfa91f51e862944a9a819b1e5a05548fb8598adb7084cb3756d598ca315419a83d922a548060a69201011a54cc9e9975ea53f192494f56cf9f665b0e9c989ca965b17c47888b2caa47043cb044b5b833218443ed9523251e5fcc99d85ab02c22d6ab5cc44b2e295ade93889ca96d710c42168b6aa78f128c2ae8925278d5ad60cc928d03d6071c973814c974b192438d88290e265e3cbdb44ab89562e9435152a98f6e5b5219cc33930492e9692f8ba495f746ec22c91a086730c8c19c8afa974b12ac3d54ba1af220ad2548c05f174122ce45992a894274bbc8b542eb9fe60bac88c4a1188922102505c451061d22ce22485ef03e1218622481cb08311f0e2f191e88f57084c5d246a58d0e1a92255c7ab09562a423d9c21303f2285a2d8c6410b6216dc0b88c5e89571ecc2d681f92c3e21843eb95dd0f064a2c39d872f281e1f0c1158225142e40ac5058a110956284a3e1c16d20511ece0fc861110c21f5cc55948f0f861ecc43087d72c3e503c961872f11661a041098a16ad672df41e88b82916711f44594a9195221eaa1d1c18707452a4643087d7281e272a547ca91151e5242b3ac66f2ce94a663a5816d25315ac61078b2ead5f0a248484c8f87b20f446475269a4be1e52373c6e724891eae10987ab2cda497c74ac1f918fd1eae109966d10ba5a943d548258c6207aa3d5c1f924be1eac50b94430c221f5c40688110f5e1eecbbe47aba4be209420f87aa904b54ec0fc92f10c22317c50b8a1b18ca0f44a2187d70caa203440891a11d2a1ebc3dd926f104a100c93456a590ba59b43eb8c90ad1f5a3c678569f83f2316ab4ec60d101159fe2ec932aaceb19d43a847cb82021f2ab36d84913954afe08092be80ef159c03b56698d760f32b30c7252d95597e3a592c4ac8f522c0858026ac63217c31b56299b2e21346cc45cb8486172cb0856258f9e41b2b04c19930cd50d6a1a8d5704162e7ab03d855068557de13790c0abdf183c04b97c2abcf5f740aa55e18b1e5cbaaefc6c725391d5e2588756ab9f3ed47ae812f1fb957263e998ccab775c6c2ce55af8c66104aacfc62710515566068850eaa8f03949e5536b812e4daa3aec75d22c9550e080816caa47195c9ea96a32edd53fe308880f037a58a41e64a6b94d6005c13346798cf2009a6c0c0972d712f8e01f809e969753fc6c0884b1ab525765a5895d185a2f8c60998b72a452f8e5f195472ab12f8e38c8c132a86086c6208be318260c8c42d8ad1040e2ee4a2a925f0202310cacec8650ea61c8c8be5543982663ac5f18c0518261c64620954308520c8c39185bb134623341038bb928aa635c07294b717a155669388bb8aa8f081c60955439886497ca91c207177116ee427926a84c309842dd93728187035427d81cf01ea030a4aecb4b03f6548c4ae553f81220a8aa91c213316e31b24aec95d042649c46364a6b8c2262aca2c952292bb25741098cd318da29ac92f8d5c94d718f4c5a8d5b109634643e8945502023534c39933b1a6d25764ae821314d229ac636976f316925761098d1919a631b467c98491aba62d43e9843731ae515465080e502020f4c12183131a9a1c9c17888cf1196233443b92b3134625742e7c5410b9e187429f5537887e4a02a91c2672c5a002c0c681bca7bf3924b4192489a874f7c6a155118ab205b2940c19d25025fda1aac3552fe553fe4298d8084631c9c11853df90a64f7a8fbc0d523ed52fe2f681f096972d2ca1a8219182550d61068b4b9696084c5c64d9d8e4257226cdd6db309936066ae88591b39350e6cd8d5c985b350c61682131b014eb693181929b8b025c6e2533f8fb618440ce8349084a1efc1d0839f101e05fc34b93ad047548a642e92f094770c0491f499b9c5e5a9a3f3c3c107864912302d2311335152e9228f110fcd01de3028077267d01a603485df0c6a152cc1148eb8c1a027a39bc657245261b20d0c73703411d5651d8e010ea922b647588ad16852da65b483ee96ff04047c3858f286a2dfca56c155007e054a688ccbb295a52fa649cd1130ee33ec4258cfe96c3111439f954296bf2d841f283d116bd2d8664983d516c15386a8e84f728d92da61f983e507c62da2676d4e110b2214c67654e199ce213467254358202163c0a98101286a17b481984f71c8150d608093d092af04042c7855512ae18cca1a4b7f8202009c0d196dd2a390fbe1f98b7f07de33faa6bd4d71096352469e94c51ab5535e69f8d5d1a9653162b89080a97f329c651884b195152b642c884d1979528688995709f43) (q (ReplayFast.packedGroup 6 0x19e4a7b448fa56e1ef432385a50cae072c4649239293e123a33cc199251a195c0e5933f2eb618d433c85029957072c21296810cae191c0e585a5256e56fc02787bd0c125184a4692392aee4ac434086db101d29ae9ea96a312d9269e6048ce3048632e24abc55302d9238e36a878a9193195c0e5987090ef089c11483088c9b18243de932a8c3f164c97445efa88e05ec04a97f52de25bec0aa854182da54d229fc64d28c512aebaf8b7e837b084c0de86a3037a17bc68684ab1b46238c218841f02e20b3432089571b3e083c3d5847110ee49c459881992c3a34bc99f80e51b1e187c29f89a703b514fe39387d3112a22644648925250a24d417885410486187465d853f0b8e128c2d997291af1187e39387d30c3e18842a0899f13461b4c49588cd0a7e0bc42e384a3048616cc6bc97291975269e06887191b09255e0de85ef1a1a12ac6d188e30862107c10787ab24e22cc4697933f0fa60f446c789399352269c47f831508e5238e10981bd19ca1a8c0de844510ef4c2c3d545ef884206f435192710bdd17ee38f89568bdf084c2f78471095606f43d586a30332083c598928d1a5e2a8c5528297084a62dc0e5945519da5d6c01397f5197658d49b245ef837a083c59886a30f5617bc697842d0fa662dc99f85fb19ca3a3c6c745fb83324a345518aa5052e62dc0e58ce52eb6009cbfa8cab197517be0de84ab0426368a2d8d15f092f11b48cb43558c1e5f2a0ded0831d1221dc2fd81f90b5a06f4136849710c60d5430898ab033a1f6c1e483cb087e29aa24bc1bd04da084c647821318be107c0b88a1b0f66218c32090290cca125c3cc822f0712238c49c85b50b6217dc23f8c770dda36ac9e6449798be218c13685ad10161c6411c86ed18f2125c1178c77090242ca0dec2130f2a3154431945128b217bc30886ef012a0aaca7e81bca10717ec3708e88a0570f6419384728dc3218c3df8c912692109499286e126ba18a438787872d0215449584e8990ee272a743c4310866316a5b3c42d0866319243bc5fb16ce083c43b4c978d4e11d49f54c8f991e325c1f18cf0919710c42168cc890ef21dc46548cf81a22c8a465c863042626e44db908290ef3a1c2d6933f02da06ea29dc4a30aba14ea2e7ccf11a0a331474487d30e4e5a3c46788cb119a21dc95989a30b9e0eea0ddc863033218440dd902b21071c3c8144e899a0a3314393968f05e13a1e43193490f7e072c212935d2d021e1c2a894a299570f646554de79a6232f41218ce69b271c9c84149998dda26625cdc5dd0bde20225cbc6ed0c1a26625b3c5fb0956364c105821324e2379c5be841f02e216b40c4886317065acc216871917363eccb5a8b6f1d0e2e5c9f292cb2b022d9a743c7d3276224c449d9285113e55bc310854126d22e725b3d6a116cd379e4e689cf10c616b43df8719084a51445cd871516ce1084387832725624e5c5cb9763090245825cec71f12ae2e726c9c20b04262e9a034d2fb00d217c22fdc2131bce12ac8d285fb1d0e3a5454f8aa10b5a364c5ad96b09b27302487f81991d12342cb379263041e4f4459798d7020232e4b1a87531b26090c39390f2a67f0404a2a50ffa1fe635cbc9526387a21f4c0cc841f0862083c9e88b2f31ae0404bc98d8d08e63a3e93189a89d135b7474a4e878bf65b526f3c5fb234a084c67145fba34a12ac2fd8e871d124cfcb6d82130c2216b40fc879518be107c9a28c650fb60674bf9928f287e4bac2d5816118aa31dc1e583e30d92379c7478b2ca68b10c4428832326894cfe74491a504265a7a5adc1990cae1844b628b5b038e538a744ce870bf63a2499f821324e210c442883231066083cb9e8b05083e4d1693583d126c120ce391843110a20c8cc6b945501ca04049a2841f2796325c6948cb711f2249494281932fe220ca9e5c43110a20c8c9358c8f26c14d163918cf12d1e4c0c935533f9d1217ec8d284ab042649c419181991a62083c9e88b330202635c3a98d91197a58d49a24e898bf63a1c8d284ab1d12084c4288199198a107c99f87d3085a0f4410793d115ee0404c6b8cdf2f264d840c9533fa3f64c2a87cc20f15ed3a261098ce69d0f084c2fd8611234a12ac10781f930825b3c9e587950f663a1a587c7db161d3a1e62d88511d0e184499f845318ca49ac4cf86d31d12511c0b394309d13319462d843118aa0f64744886f21f150c650d87bf0c220254b728f4318f23cb4a9f53cb841e610430881f92d9e06649488611286201044289841084a529c0e5930b27a25a0421380e52e2a0c8c3919543160a26e4935964713462ca449588cd27960bc459182432dca2bb2aa1d5432edd5c564ee976f15ed53fe3ed819d29fd5b96a3087bf0e3647b438992b10dba203a462c01504d517ee2fd89ca8ee32cb41e545fb8bf64694255820b042649c45d38b6f16fa2e0c5b596b310a20c8c935841f26c117ee8d284ab0416084c5d394a708422144105821316de2e0c93589a711fe268c4bb899f0da623142128723064610c47d987bf0c8263b45b385fb02ce074c1d3822d059517ee2fd8b9b27625b945cb93e3173917eea3089cd139e1efc8f687750ee21f6479685fb172e13042d956dd841e5c528d2d1a52dba62dc74a5715965e2a8454f976e9d2b084c74a56dda34a5b56105821317455ad69c98fb2acdf084c6d051a5841e) (ReplayFast.packedGroup 6 0x5b4c3108619041e2bdc58089a9130e2ca456886150c16191c46781db02ce4b8c5ce4ce182da04047c38f048213072c08441ef83de62dc0bb4105820a3ca20f7c21303de05da394c70100ae1aac173824b1d5a1ca20f7cce1037a01b492f933f24e2339c6c88d3107ba07bcb888da110ca1d4c39291b083df497c5548aa719c2072cbad8199251a07bcc69925f03324a340e5975b154e2aa404a8cbd1b3206f4a2a80e5267e3644687931b1262249438c8d8727ca16e46bd4cbdab5a604a0f7d25f19c24cfc6c88aa9154e072cbad8199251a06f465e81ef052e4b9c01395ad02fe36649ab86411af61bdc6c3859523ee055a0f7cce124e25154b1a925f197a06f469883dd0842343c0f7822f11ca3662670c20f19c12e9e00f957c9747297c05892210545244e18a832d15ed233e06488ce8def17e436584810aba244a1c3c641037a17e41f383868d2b1a5437b4b9daf6a06e25b7c00d134d24a6be7892928b52dae1f383dd19e105de4e596b524e2084c2108ba716d606f43e7884d190205dc5b78603062a2e8c23988f9250a2e725d3d271174d0e1e3d18386974f084c8368ba72d6a06f45c187d1089205dc0e5832f10ae10845b7842908e623e447392cf0c3654840c8928707720cf420c506d837a084c5d38ba302ee4c642248b8316de0c549874b9d8f9e2134c2589a9173941a626a86f4a00319043218c2c86430c846444f4f8f3242027a5d21328992a4e1ee92132f35269e27d944e930f19040b8976a8c070c8c836843126c1152e2168603094616943cc87b52f36261c4928a930b72516c0c880e50e3e152c4d34f158e4e632219cc10302a10c9619c83249e071aacbfe49cd939a5f4277fc5512da11e46212879096c3043c5b0418f90c6063a3d9c7b32e112d8e3ea8b6294bf051452f44958c16125276dc04b277d1cc62c587308c5718ac77f406d8fd201b2397c7350e5e1cec0b6868090ef1574a9444cd90ee133274ac8512a9d379e28298969bc360bc9fe4d97ade241a26cac84f27fd34ae43194b29a1b11e4ab644838bd2120a683c6912ef9337e4318f4a991f00a47814b9f844e627257ec0af1e292a6e34495e893d31f944f44a99839a0d0ca9a8251062127a62f587df27f1273e0918eda939b0f741f38afc934f0c344cd83108ff74f4c93147ab869e4f0a039c0731e6d1a8e0be87fa837b084c10781bc8b9f4f0c34641bd80da2cc403686a30f5606f403685cf1b2d265632987e513d123062c5873126221a02419c1cb089260cc4e094ca8b7313cc2dc468d83324a3434647ab80da1eaa3f9c85f2aa9173e5528aa30a930664a37429988f611f4a8841bb8b4a182c54587e3033a4e0c0d1c4b70a9101b603681f9042606f40d181bb18fa084c0fc87b314365eb20ddc213041e06ec109820f053226e44db848e85334cfc0b688c883df0664ad6928d0426072c92f930b2eb62a9c6738aa91a1e32f46f380270636107c0be8de1278506ee5688a9b15325dbc0dd41a380da084c10581bd173e273c4e697ac82cb04049e894ad034501b60de81f90426083c10581ef132a059410981f90c221e542e7943f18aa3a540ce92eb18ee1b242e18c5f07c60cd49d1807114361ecc4b6841f00da320c42887f318b63a1c65b88fd118208bc14c47f38fb6030c3de90832b7d173e10981f90b86059462f841f0f2a3a54632864d19062d9c42887d3268a316c2e78c5531da23e447d9285112e49fc41a81930c421c7c63d92b70fe6059c4f28c788b9f07e40b2821318ca193464185c318be3a5420f934518b60f4450d87b30f2a1694c429447012a17a40cb819b030218041a18a51016e0cbcaf8915282cb49c468385c3042634342e18199310a323c94695ad0cae169430881cb27264c2c99f94552eb643fc43788cb01ca173c20f81651066337c3e991fa82cb20ac3a9816d19c6269c54f8d8d004e1c9c0be816507fe442a66fc8cb267e21444198473275a337a686c213041e2c145978b01083e4d14c5b8af69a0f0664109820f24be2aa4553946f1665338692f8b32932b365463e8a9b15322b44686976f1a56341c20f925f1b324d149c98ce083df084c10589cb173e49c44e596d50426082c5c181ef174e26546558b7c932b272c109820b083e4d14b5a8b6e83df082c1098b830c1227344e78fb313965b540f78b6f064610a44ca96b3089245524cac7d710ba49420f7c0ff08a207bc31489949bc30ffc875496f8132486a3e2d7372f11170e30887c5030640042e181b7270a420a374c16d0b1e15422dcc55d27dd12560c0849488231044a81841485af1694322858909ee37842e8951d08f20d0a036c6090b4a2a2c0ce87d70caa110cbe383c9079a59a41ab806d1e9e2cb404a937303020d0c16b85b912dd0b5e30487d7079a169432a8f4f165a1ba4a4882d69e9f1f5c32a86090b4a1d2c3d892991e9e49129d0c44d2f42614494c5397a5324b129b2c4af14614ba694b945080d3072c32b8068a4c7072c222983302114696adf84792f5942ce9d09298a10756ac40740698fb601a2744cf110b4a124c32296cc820b05f40c0810499cb4f9c95842d78fb618242d28f3f05ad32ae4e08caa91931ef446492a119c934beb3b8b7e9957072c2d2865719562234adf4d0d95362a645ad8b9e8b931c9c2e4985e99cb4adcadf804f0c8e1694655848f0046)))) (q (q (ReplayFast.packedGroup 6 0x60842e8421580da33ec5398a6f171e0fc40cc85cd1aae08540fc8d6116b6635c68d8ca30fa64c2cc5b93d1267e1a562138cd501ca353c18982430e4e4c0c41a421580da33ec6ab8171042a01b458880c90cae1924c5b8cd5062e39cc7da9259208517e6498893b250a227ca698830842b01b467d8d57162203240fc8d6102e219244318d5f0662085432b8e5f1f52496481d421580da218c6af86110332192498598b7039649c49e8842707fe335468d80e50e4649ac4d188cd05e20904c3a85d1042907e603687cf03f117be0368a7314de066497b45cd80da29cc537848f00da2e3c2d283f1316e5b1c38c8cd509ee357c18c959c8b970584ab8454b9a7612046a3442180da03240688b0a883f48e438e43f180da358a1e7c7d324d6535498343c983ba17321e3c3d72fb10ef668684e68567163c0b2426183520822116c22d0e461c84668422d9aa21c9c66b420f879a083c2d28e8884271f3cc1a420f8fbe0d5c9bc420b863e52da0fcc1bb24e2346a0f7d64702fa23ba075c7270ac603acb7941bd87d6261a0ddc3d7130d01b6105806c82ef195c675406d842607e4036415b9e36458c261916080db056c0bb820f045a07bc0de81bb109a20ac03697a518ca0f743ca84210b82109463e91a110ca17bc2ca8597150e5b8463c420f82ee07bc0de8c5f07ce06ec3e7884d130e31f4305815b045a286c50b820f049e1a8c3ca809504c1083e0bb81ef037a317c1f381bb0f9e21344c38c7d083e056c1168a1b142e20ac0368795041e31fc432832f22d639d441185ca841f08b40ad81ef0376317c20f879502ee025463281bd07ce1f3c426898718fa191c305882b00da4e7cb7d8c7b041e208c38c881918f2603c75a854b18ed083eb7d8c7b0c8e286c50b81bd109a6384951847f009e059c5289535018a05542ad859518f2190c8ff891912464a1444f94d324fd056e11681ef1436285c0bb815b05660f1c3ca415b83de31540dd8b6718ca0acc21081bd045a07bc0dd8177041e2b7c2e08c7d0bf20d6c1f882cd143228543e7884d084a0c9c2398a9311f223f43cf879b11ce4a144a1927f309651349a388170d4e31dc4a28875012e22dc46f815b1e350ace0f781bb037a31541f887cf109a05dc62f898718fa182c72a832731c508b611681ef0792317c21283bd02ee0d24ac7834d0376286c50b882b079e025414b8349287e5fd4b5e972b04ae073c34082b32cf50f3e0f7879487930ef40bb822d037607bc0de87cf109a0f9c4c38c7d0c1622c2116c1ef18aa06f41e4842118be316c18d83f104590f260f781bb1d0e316c0de83f102ee0ef40ce8a1b142e1f3c426841f130e32dc3018c7d11f223f463f85a50c1611dc94289431352230c63d8c77132a23021dec1bb105607bc22983bd084a11721dec1bb03de3a1c632882b08a606f41ee8c5b0f9e21340bb8c5f083e261c9a28c7d18fe182c323831508e623e447d9285112e49fc310871922be45b463c881b26c627921c3c7cf297a4b6cb0841bb884207e40dd422d884a454a0ddc177045a067410781ef037a01b46418adf0fc606ecbed93bd089a31fc62a883f066a1b1c1f883cd2cb245620ddc1ef02ee06740dd92ed18bd06ee0f78c5b2f1631fc19181bd10ae05dc3f1819d07ce06ec63e838726360cf449d83c911fe61720ddc1bb2fbe05da0ddc177033a4bb40f78c5b18aa06f41f8817700da317cbc58c7f10ae1b1c2648c7d033a182c3f186550b4a2cb454586470d8e110cbe383cf0d721a54ad681bb0ea2483c52a913923720b8c884422d83f2083c0f781bd19062b7c63283dd045a0ef421288cb065e454a1dec1ef1906083c56f822d18be06f463283dd0fa2286c50b84471196215c4c38c7d2dd60cbc1de45cb8c8e182c2d2809531c24a8c027817d2a6a29440aa85211a110ef640f9152845b06f40f78c6507ba0ef41164429862a45521decc5b084a0c548a9422d83de316c0de8c6507ba1f4462f822d064631fc1de8c7d08e2261a1dec85f077908b60f78c650b9605dc04a81ef18be06f41ee87d10852211c42b8c7f077a31f447287f9045a4eaa1deca1b142e1fcca6583ff077a5c92214c177012a07bc62f8c5b085206f41ee87d10caa286c50b898708e631f447c88fd0b4a191c4928943119e31fc9668c77296a124463c94dd1d6e0534aa38c7a919f182c50d8a1710be1fcca6593710802395472587192e1e49722e5c1ef18be319462d81bd07ba315412185cb108e627c87445cb83de319462d8c55048610a40de83dd0fa219540bb898708e631f447c88fd0b4a182c473894310de172c881885f18fd232e641932d18fd07be1098177316e07bc0bb9271119610840de884d105606640e588cf052e244c946933f19c25d6c4db8a3d1992009c1ee817f2fea27d4b6f8c871e9633724dbc7cf109a26dcbfa802714ae2a541ee8938936f0c543e7884d2f9211cc49c88fd196a34a454a8943289a009c6b9817f13e9244e87c88cf052e232c21081bd0f9e21340cc8913041e4f44bfa89b9136e2c14b2383dd12722ca2489c913119e10840cc820f160a2bb4212824321d658d49e848cf919610840de87cf109a20ac0cc8b6b119e4a3499f8ce115ee24e451e8cc5130e636a57bc1bd16d6341454a898712da362a467c1bd16d6072c46584210f9e21340cc891308e623e447d9285112e) (q (ReplayFast.packedGroup 6 0x402c16980e1016659cc13680df0d3a3ac475a859712fa1c748e992392b42261c8e8829d08c60c345ee4689a2d603dcb6c913f0092261480582d301c202dc06f8f3d07121a248e58875183a2f7c2bb94852bc23092344d231201659cc13695190d3a45ac79e897d23a6261c8e88787128e0a745bd8f431922487207bce491e7a232c491868901ee13a402593bb249103de34491cb22d6432414283890d224924720911328da564405a96830e0e009c38e804b1f1e03dc489cbcd0abe2f3a344c4bd1c9245ac8648285005e051c805834510f222044af894b1226474434481592bfe246c92449239c92248c8e58f3d10ea0e2460e948511964924a7996829247232c7248899028e402c489892323a1232e06f8e488f071e0c46549b98ed613724dbc03f0296557c92449958f0e62ca395c5350e55261e79e91c52e3a25124bec77f2849251e34e96730f0e0a74ad494252342118cc23830d15cd25160188687068a543caff4923a1921a2479e916b050a00bcb8e834510f22204924895f12960564aff891ba21a3c948e949138d221e1c38e8707249122a645488ff8af235ba47ed1a108c606c45c848fb94662c92477c24d1d5a3c0a472c1b100f922c68b58fd5239604ec50996652b5247443c588b1250e02ac80548e18156056402c918691bf45ac09b8fd4919f0a0c8d048cb8d5e0a849ba48c1852604cc15d913f0e0e00ac26286872bfe50cc4b3910d10fe544caeb900a915322a42bb8b1c916313042838687244922a6592857d1631226634d941890eb131c26191d1311a4712418c5071862471240bc1ab20c11fe629a8c388fbf0a3c8d047a595961204568479f85a644fa3cec31b06651ab668d8cd50486328a02ec6ad00ba092a3cdc0991f1e1bc4a9544cb8bee132a3b8c54728d11ae66a28d57090234e234ad7951ac610e468d464f807e5d222fcc689290517beb3e8c1a89eb5c748e8441f883e1c843918be0897f15cc591448b80fe2d421c2c13b025e05041c2441f989a2fac3928c3c87bf3bf461343cf807e4fea1c4c46318290e16805897d1fa90cfe56c87231585098603f8b56835338a4634416b98a60f7c63140c3867e09840fc80c3035205ac8308385008e0614a7281612f890e16bac8e4884c30cfc0fc80c3035209840c485a50c8e0e24adf87bd10c618249dc804f2a9a51d473e83848713098406181f9035201b46b0886507da1c649578d4501a23ef21c2c69b0709098606181f904c205ac03683892076107c4318d5710320f3c0368d5f0656328c18c8cd51ac6501406882c50576351480b902d0e264ee4a7282af20b24a7c0468d4f1dc61c8482e874d29761b7481280e720b5107e0b581a900da50d440c905f07e31e8c6b043898c8e0e2481d43cfaa320dd2130c26101850e2640c85c52cba4ee47b382c5202d0e16446841e867f01b467d42d7807e508a165c0ff251107e603681f919f5091613c907883f3030c0d496b703f1084e18c903e83f3030c0b581a900da358c5398d1b07aa07d4637826103f2207c46498c283f301b468d816b07aa07d463782610396195c3e981a91ac2084c6ab908909e24e4c66a8cef086e07e472a881f20ae44cc85d82bf1f8e147495741f98bba181c0f58d3901ca040478a8d4e83c719242e640eb828a0a8a067c60b27725204c4540c387e201b45c78cfb0186351406780eb18de07141e48d6103f2355c0b8956f112a22644509285126a4ec469c80972746346c0ca84390fa6078c41a80e50e3e5e246a78721265e357a10ac22f06560b2a0fcc06d1a8a0f246b08611038a56fc95b87bd02ce55bc44a889b250a247c0fc8d1b27461f6c84141f9ab7e11fc068864324fa187428840eb80da29cc53780eb31ae328c0fc8b5b1a361f4c98598b7267e1a54a2a41f983321694ad692b70c8e05f433c40eb833201b467d8d6103f2355cad685ee819f1e5406180df00da351467d8b8f07e2033c6ab817103f235840cc806d16220344321930b316e49c49e8842719aa346c18b87d30bf203ac9d88d4f1a72042cc5c8ca304c6076e1218f8a819f01b45c781991622030c6a28a7314de0fc4305864703964e940f59587316e49c42138cd51a361f4c0758d4f2c8e05f497188ee818701b41f88b8f042a31bc35c80c31aae01fc6b0864919f60b5c68d87191abe0f3c66a81db01ae022c06785ed048a353c2c484f7301109163e98439032a07143908835134a22a4a7c40cf8116035c036807f1ac218445368a71310a06e4651804f019e122a0edc06d1aae01fc6b08cfb14e629b45378a7103b6353c0678ca3288e3fd4c4241db8b1213dc08192030b99033e1e9822f0fa610e40ca81710c82168c0e2864f0e4220d44cf89a1134a225c47092b31152076c1c4838528fe078c06780c70f3a1e9419f824500b2251c40b84f512350f3e21c819500da01fc6b081c519f60f3c9358ca3134a511cc4288a9032e078c0c6957101da013c245d29f1a9d0b5e308806d033a50fc9d1928f0fb65fcca9b8ca31c0216ac0b0962f0ee1030e036807f1ac24adc0be8a6f091634e43de8495038a29ccbd682d71abe353c3908567097e346c0ca8439290e33540618600897f4adc0be8a6f091634e43de84950c2206743ed93cf097d1ae610a8794897f1f6c5378a732f5a357c3de82d71a9e12fc66a80c3087e5d1a2e6c58909ee) (ReplayFast.packedGroup 6 0x4f4a7442d5a74e0b5416990088d9f02d4367479fa2ca0a2c8a944a7807e496a13ac68f007a121425382748d9f00fc0a580da8a5320f4269c6bd04d50ec623d9510871361b40554173898a2512055c2f72fd902a60a0812920090176347803d04e6015c26194eb2be9016e93393b48003016c2828eb11d6a45ac05480ab23960ec426980430d3a0e248e8876b047609b414d910d00024714294852b0a323f54977813b250e402c0ac82d900b90006354876b0d0e1304367896112c6257c4828159090a402c000928702e50e261c484d3876202ac8e5916b00b6432426991d10ed639249248f25250e14acb41910d2016471416684c11535134e1d887030156016c7588eb50d221abc3bd8e4924924a1c28e852d04525a9c50e882923f2154c8f7847b24cd12a63088e471eca1f5cb4d43b18156472c054916b00b6474c2a887650952010c34e966504761e2c136829b221a0b6c269913f14261c041d844d38d3a010c11d829b221a0b6cb3291d129ca08943b2864909a63f5409d872b201614d4470472b80be02ec0139289039a0d3c17d841289a746848868eb11d6a1474b4196a7275246ec1d78c088953474c8b585051d623ad48648e49249214ac8e2803d0d1e121c8e882870982121425395fe890f14b428e96a72d060ff452f831087fb1a44114968300c258fc1fe803f068612a2055c0a922d6016c282851f0a4e47147ea8037090e010c34e92ef2cca08ec8e8829b221a134c8e99287201602ac091872b02b1134e05484870d3a010c11d829b221a09b402d85271faa147c8e2803722d61414269900b0156048cafe872baf76034a269c0a9090e1a74021823b23420a6c88694e500b6149c8b592ef029202ec94482fb2f4a46ec57d83af11be2c0a243c05b0a4e39221fec29f13010ec63958a5f20150e26b3280a8870b241c1fe434189c21e0a07bd2f10e9d02a68b5805b0a0a3cf407b8385239605040d78fd525de1c1c05491d10526131c142900b250e575c8e9910d05b622d2142c02b0156544ca1080d281533cf402d916b01ee0e148e581af1faa00ac97781410a0a0a14886805704f202a48e9877b250e402c0a880ab05b2034c443888310fa222488a80f10ace159459740a984f2016c0d78fd5005605042828765049a0b6c45b895f0682234c069833b015202ac944900b05f62bea142c7070d3a089435a829d050a385c9118ba10aa20bd434083512b5e4bd429741af828214142959673238a09b4261838923a21daca0e90f11216259c36891a1239e06bca7e9060871300c4136829d2342443402b807b10f221ec4af8905090a1974345960523aa0ea41d6923723190e1634e822500b6141428f8527238a3f54977803102661c1c1c291d30efe4a1c80580550156034c4438883120e2224a0e91d1050a1abc88682d901e214c450e82fd0ea10e1602d85271faa04cc28f91c50062148c46091d10f0e0e14886805704f2093445e887f00f220a4a7e8816870b1ad414e8e17264a4952142c77b0d5e1c0c34e822513620a7443491f90ea2092e1818a1c82e7092c167913e80bb257c469805d067503de79e805b1c9245ac8648285005e1414293852b239647140a0868f09861214924890d11020d1403d900b00ae639c886405dad4e2bea02dc0f7071245ac3fc869d008621d48e8805b23960e143b5805d02e622c48e284d3047602645668ad525de157c3c59185159d05ce02e8fd500b6472c43a91d10ff203dc9188831238a130460e405d80b621d43fc80f72ce622ac3cf405b90ea474407b87f900861a748b583891d5e3acc2ad95d3238a1a1c4678fd5006e244c25e897d0476474c136829b0ebe1a9c367910d234225844b182db12be2414afa817300ba121c02d83b10bea51f434f491381ee1fe44678fd510ea4744021869d22d625f411d91d304da0a6c353910d05b6244c08e8149012a402c4e580ab291201640ee989092271fe434e897d23a645ac07b804304760a6c88682db10ea47444678fd50b3614c448982bb1586238489f900b05f62bec564491381ee237c467c14b01bd21d63fc966501ed1fe6724916b10ea472c86480f7071200fc3fc91d1050e1e7c06f80e1013227e4489479fa2d6472c8e8876b01ee57148058389186247142608c1d184a52143c5873f2d061e7c5ef47f981ee571443a91cb219245ac06f891b09ae233c94d900b2396474c2ab87650ff1233e07b809920161dec98291d30a6a233c5e7491b81ee0e2443a91cb0d22571401f891b1ad63904a128923a2263bfa48dc0f72b8a402c01f887523960e243bd91d30a6a39048898eff290a30aa43ac0f7136e3922344d43925a64ee207bcf3d22d603dc3448fd510ea472c48d892309d211e4a1c860709da12c4477870725dd248e79e80f70d123f5443a91cb123608948b5892302a24a6c2a892ef0e0e56a405d86f10dae2624944957305f60d443e48faa9247472c48d916b02660e24566857715aa1bc43ef8ac0923748c48e285070986307243acf3d22d603dc3448fd510ea474434e897d25de474cad488c1238a50e4c1593b89197081c5de48c18ebe230243ac7872b52284a344c0f722d63cf4b6c80492a3259cc89f898520161a2443a91cb119613a4969943891df1a74112912691974a6c14e91d3221a1d94380853511dd21d6344916b01ee5b6489f8049130a))) (q (ReplayFast.packedGroup 6 0x29c40368cb71a72353cb4c8d568a6f0b941868a1881b7402406d890b0caa3dcc52380b1108220f42f5902d0e261c6c4bf85372b1a079c089502d81be3dca812d11922ce1ca478d50098e32036c8048f72954b050c5525009907a5c14b8b93889feb1d847f640db9fea036a686c4711a193fd679a8d9f1ee6028c29387131f5615448428761153e5fa23b0c7610eda459a7f6d1630ec6472206dcf3501463dcc52380b101b53e8698e8b2e81c756ec7d0862701c53eae3d781e89f431c7438295ba966b2c4c59a8859165d2e9e5d391ed01bd3d2e36092669def384472f82b7000d3a1634c97409c6338c470882711d09028e0518ef718ee511452b4ef79ee6028c5238c3d028a28a2523c2e5061a338a514d7ef07f30fe487540a39dee028c7b98a470dd21c64387871504e651145aa82e5028e1e2c7a3908484e709cc5148a1e9e8f344479c86ed194632742b88c9a948f1c6438787152e2e5c14139944516aa0b9c522c317062a2b92139cd1125ae1ffa051cae70f0e154461e8ef70e321c3c13982e51ee6028ca228a3d907a4e2451e8a3510b22912051c03f0aa2291c50c86ed28da40a405142e7a1d6446417391669def0c3477b8f731e6a1ba408181470f161a4438c870f210a57ac79c9445145248ca79cc06d15293cd67228f729e5738dc4144f15a2c657dc8834ef7861a09ce38c8f73016209cc0a292de84e709cc7d090729453288c42c8a2899cf499c4144ce3b11e2b8ca228a0999c6216c4288ce691831ad492a487583f631c2175c6bb05f23bda16ac2d505d50c764608a0910ea0c741754817902e45948a982951e351e7e4608a0910ea0c743cf9090805700c40158fca95433c6c7f9915322c245943f8937e815302a45508f1a9e074bc432d4c5f98be3bda77fc6bb295252ea77ed3a313953b8e3f1989e9daf018c6fe4eb39082367a757d34b14c609aa756c00b25293a260a38ba29d0f05c480b4e7d85b6395691a824c9c5302d491047f98ff26372700c2e51a09238647092351d9e09347e84da184223582352cfcf1eb256143524d9980da2c446c4c20d157121f643e8f1a95432a848b147f98ff2049c7f94d878cb2471a6b9c65923350bbe17798889adf3d1c1044d2995ea01b45614d0597ce01b466b496395aa01b458940e781ce4712172c96305c9220e021973284ef09dc688487d82623ea23ffc83d1a21018e3ff880500c50fe6682909080c74dec031427b87f209ec13c8f3884ef09dc875887d22120a4487b487d84fe09dcb328d2884ff09dc875887d1e0109de4418d0504fe09ec13b919d2cca42ba13fcd0504fe4242698c14b0cb2458a13fd66504fd220e4418f1b04fa454a441c279110534a68759073050643da686c65902862c42682c27104de454a483c057120d04860908f59024e3b3a678c6090c1a224a676c1eb139533ae662806d194933a60368b4e99c7336c4278cd499bb36246a388531b0533260db89ca998b2f245e9885b17a932de6a58d4510963522645cb15162e212c5884c83994a01b45ea4c7f8cb231f66af806d18891146228879494af295c0368ca5194621546534c77952a01b46528ca3109e32a23abc60d30a649dc3ab4be599aa01b45f24c65952a01b4651821115c9317e978958298b7298c408860d01491d3e33d847d25320ec2384c6af0ea61d3c760870927e6490a556d107226e0b9c8e44a9f953e29d44298aac973316045cc4c3d84e6629487b4273987a09ccc0390ae987b3bcc1388f2a97d74cf4c324b6797d630f2582cf0d160a3cea573cae716ce467413890c298ab2fac8df8c3d898e3cd25f5c4c109863ce25f0cb9d21420d8480b4b9d86be0ddc8234b6ba79a40a40524b67ab2a2b9a594cb2921863bcc14a90ae96532ca4144828b1e712d566428c8b10a6321a523ca47147a214c51a4b3787e62da41f48b92965346741468f2a824304840988ed6964b3f447c682e71f292c762ed9856963362ac1354b0585ce3c02580c5a516a92bee30781fc95ef4b942c5978695cf4424839828b21ed166e2ac99090b352b7e17e92dc955f0b3417c90eb2b2a0164c44427fa2ca09fc8a94aa9a2a643ac1d6914c954b04fc78d4aa182563fca54dc1211fe52a565e48bd310a62f62549c14b054d29c6b258a7110b2214c6274a71988e21346244a6d909e306a52bcbd7179221645e94a3397ce5fac60b40db9466036a52ac015001a028a528c4c51819125e4b08496946700fc1514a1bad2a251250ccced2d111e7635786b710210c86190879d06660c74589432195de0c846524a17a26e0b3c88342d1a25a0b448cb4a158ae246f24dbc65730fd26c6a9081fc93034bc44804967a81e045a4b1c9631fde0b3c7f6496385a642624b0c14102663f32054c0a91e6e04bc76b494b854a1aecb714947a0e63fa486193f5218d0b5e16b82aa928b29dc55788531541246e021967892272ac45548a73109a2a92485c5e11079241e015807a91c33f4416d8f8c889b1134ba240ab817602aa46fc02d1b9d0d2e6078c0d18220d2c60948cfaec2367a24bcecf0276000a22fc45f092d2306674933919c522de93392b1102217643604063814202943088062916b212c62648b1852609e4884488384ee3caa43ec28f21ed21d65978b3510962cda418ceab1d3616bc6fa4817902e3ce4147919c902f0a4c1488f2a8ff3) (q (ReplayFast.packedGroup 6 0x202245bc08b15ce1e2c3ac80a31a2243bc45b811d0b1e165c4b08a9500da40043948c9d1946326c6508c9f00e203442fe92728e5301b43948c9c92c31c1c11487150dd24ac43c5858f2d06051c188840b16c64aec36085d90bbe17944048821133522de0458ae718c90fee5728af310a62bb2173c8b71015022e051808b05ce1c6432486911b3e237c36e93252ae50df6348870704521bbc36a92b12ae61a0494b963285cf028c04596652b521e1c17396d902ad0b9e051808b2b521e1c2a889912cca1e1c39682e70dde2a4a173c7872cca1a4438382292ae609fc36a94610d010b2e09d8123200909be2389366832f33742bc8c7c8117258413782e70d22028c38382290e3a237c32486710dba1b6c3ec8c771c660df41fd89070596184464894ed0116065c28a924d25cd0b2e7198a5505964a2428a8149090f5a9c18843fb9c6608a4b4180b5090e4e4c2d583fa86fb02941be9289316e1e524d3cea91d42596c6f2408b8c22022c35987d90db619c43248f7529da4adc0cb89a725cd258613782e701461c1c11486910f0e154495886d50dde499c53b89608597054c4e580bb059529de38c90b70e0e08a4814931702a6272c05d96ef25112586383822916d509be17380a30452367c48987870e3256ac13786d90de24aec8728961012a023453b8a71160a01b4a1a8fcb1f7a32dc35c848129ae1fb469e4a779b3e291e38c93ba92c3367c11489132576439438c895914e22c140368fcd1f9632dc64585790d7109be6cf871905ce028c68890b7160a3ea47c6826f1ef5068698281a10df5256605a92de920f384472f82c51b9d238633d8a1a85cf0b9c61e82a318ed237e38382290e3a22c67d58a1b23d90b9e1738c3d0dda1e1c377871921de3ce464e8f472ec63284a558c9a8e5b1cb4458916312c23cda458c13502763c6a3b1c13710f91cb67d489611d9d0b9e61e82a31a2109fe6cf871901be41ca10bc7630e59037610b820881431bbc37680a081470b9c05180dd04fe21ae021880b0f7e53ea3b0c69d047612b4a72475b892e3fd47d0427b84f622c4875472981a2238213fc0a305ce037415493492ae503763948a4705ce511405182252cca3eac13f826d0de61b7406e811d0eb62c94671810302da4b448f694390b323fd42cc8cdd0ec21e3c48382bb08da44b23c7d1610a0e458a3b0c5991f963f346b58b728eb7089402481470aa247b44c240dd8d3a089406e875b0ec25a5438985a11fd91d6e1128fa1128a125c8f685a081bb012406e427f85ce511413f8c768e530b9ca2280a30eb21bbc38c87872ce6599424b827f1e723d1c43591628a6f4d24a8c43ad80da214442d8c4885cf1d6c7e9882b0e52028c17380430a6e1a741128a47028a052441e823b29ca1544bcf85eb0fba1f8496b8b2504da026496991ed0e0a0eb4ae0876308e235446a38d3b1bce35623adcfd301460b9c0218537148e210441e87dd0fc20374592845119c50eb6875911922ce45948a987010eb61e3c6049169075a48dc8a648bfad2a2aac53b40dd844a02c406e85270aa247b2396d1670eb64592394c2e70a6e028c15097611fa51aae46f8e5e85cf0b9c355882b0e5222c429b82a914ad1ca6875911922ce3c6c8b2827b0eb61ca2355c2e70a6e1cb445886aa8ec71d8c3b491cc916309ec458472da1d609ec355c2a919810b9e05185370d563f4c45f82e7023a291c52b926f243a1cb40a38471120f256443548bf84da5d82173cfd30d56047429b90eb22ce0b9c78d88bf1f525d84136960d117a21fc48384bd2f2e1ac441e48bf9fa620ac3558537014659cc1368db90ec2458c0a38a468d5741747e9882b01463c0413685370d3a089441e926f0fba1aac45f89598ec644ec15d8fd0917f2cd481281331fdd1cb641e87dd0bd6176c112855109ce47b434446aba1d644648b382e71e3636e4355960d0e021d84b4a88bf22c61c4c4ac859d0a621cb282ec0a3009214dca3d8a469fdf0aec7864fd38a6e367a780c537119d22c64588f009ecf3d9c7e585af1fa521ae592833b11ae21ac99482bb266d28f609182bb1fdd125e24b8f1b1f5204d48b145378146089429b8a3d0dd25c92812cfd11f1a3e543948ece9b734094875478fa1d6459c8b286ab0f1e36e251ec0a30a6e28f48368225107a4e24592816d13ba043c4d74a3d8a6e0a6451e4da18cb2411a29bc0a30a6e368408e905b04da420c85082a102921e2a592c2e7164a0aec82e50a18eb229c4582806d11c33ea44708f8ca1071c640248984a0b71a74b39823b1a22010c5828fa91f1a09e47674da1814614dc836905b21060a845388b0500da3f3c64595851b41420e051853720b6420c3c382a8a13304f47675083a0da41ce5388b0500da3ea47678961191541b6024987ca0b759cc6888a71160a01b47d4832919152c16538871900da034465b4a939916036e0368a708147028c7b980db160a416c3778a930f15417e0a5878aa0bb439c16d913a960b036c7b980a3160a416e0758a46960b036c5828719207d416632c8a6ea08f34e42ae8d4ea07f1ba47b9883d1c824e2251ec2e5061a28f2582c0db1ee6028c38c8537028e05143c590850de2196444c903f14320b9c58283151a72130c88282db238140fe7b980db0a6e051c842865901461e2c37886d90e321ba40818e4120131c6444c92bb21ca) (ReplayFast.packedGroup 6 0x21ae1128e7b23bd1e3e172968302a51d5e32a96a6892f37a42cc446f8fae5a720cbcf7305fe0b2a04ec703044a1a7450e408b8eae11bc04580590d5e02740cb8691092e0a84504449788de022c02c84970e061abcbbf874c8f07214c626446f8116016424b87030d5e065c04e87830542052c3488fab11be41fc842873f08de41623c1c6912de23eac39f449780b2125c7238757813a065c43582a8892f065c04e808b00b21c0c394878305fe1e3c7b982250d3a125c02f80430542202c41087af0eae1adc40895dd11d5125e38184970a8e542c3a6859f0a3e1abc514c60d2e311e0e04587290f1e0b2c0908197013a0164742878310d721ac15247838d5e1bcc3c18a0991be3dca4b5d2671d711e3e02c809d032e022c4a386af1d0a1c0c7d594250e7e149c008867f0f1e5bc24a3c53705491e3e04581971f563a14394809d00b21c0c35786f3054250ec46f9085003208ac54f809f066216042c193d5155234923b4c69518dd03767d980dd1add1d5e50d8ce68e7f286ca1d472ba7722adca1242778f9207a20cbc08b1b3d04368e38f37098a46f204ec19704ee022c02c8c770e561a7404e966304f50276b39869d044a1c0c72386af0e9a040c08685470e521cb4b568043013a32443ea8a1b25611cae63b870315ce391c357874d020628a20cbc08b032e31da177c2ef0eda1d9c8b24197832e0ec6573958b04f50d065048d0485df458c3b491c6832f065c13b808b00b21c0c35788690e9a1634b7687e10c4e339c1128c77153e0bbc78a419784ee022c63b819715ce1a749a4872a832f022c3948059032e59cc09083410595065e02c870301161abc3a6886923f21ca463b8c3d132a3c540cb82ef8eda0fe2165c2ef05960ec2395cae704f6010c11e468585de28f41d843ab9f063dcc573872b24a6251c3f58685155e3fca167c2bb1f99028e89c82bb1f9d022e02c877f0146022c94383ab0e7e1a74021823b0e321d845768a190eae21f4549809918621e3c58282ce90fb0334a824757828a41b239fcf730162051401f94e687570164045877f0e061dec39f875701464a1c1d5869d044a1c6429b90ef0ec25d8c24b800b001a004c0268157022a34a4568896b0f5e3d9cb5d8421062a2b2239fc0590116028c943873f07550b3e7c682cf1f291cfe841877f092e055c54943ab8ef609ec3bf87031ee6566c84282a71a221c643ab889916ce03d664d8caf10a632b2045c0590e7e05b439c80a305fe0c1c3bf877b0e06022c07a82250d3a010c39994e504764ba438c90e50f920d345769439130a29c4582887d00da3e347de956b075503d652f8f728117016439f816d0e721c0c04580f512c3089452a40f581160164051877f12c21c6407a95a502ad1e3e3c78fa890fb46dc7e4850723691a96576848116961ae2045c0590ef609ec39f80a305fe1dfc84282a70e32022a051c0a30d3a01643bd87590e321a94551804304761d841368a1905ca5a0c344887c95471a9405180590efe1dec55187610a6e0034090815125120b946944aa394320b94b41812102a22a4a352c0a300b21c0c3bf87e10e7208943528a55a4ce4d72352c0a30e320164381877f0fc21ce44779439044a1cfc3bd875920b609b452a8a71160a01b43528e45012a02648048d87041a535c3f58b9294ab028c02c877f02aa25865498e45092d1cae573872b1f05255e0368a6e916f0adc89a47e188f611f44ab40a380b21dec15280a289332bb45498959019a0bbe45b8f5883db1dfc84281ed0cb229bc553884d154507b638c8aed0efe42147b9873f0e2a1ccc872849914e2037c0368f8f1b41028e02c877b15ce1d6438c80a305de1cfc0b681ec85df2b9cb418dc3120e3e0c11f8a95104201b49298c9d01a229520f6c7150e0608a468892b10ef60bf439c926719ce202431485dd0c2207b2051c0590ef62b9c38c877f210a0b945aa873f01173ce4af540598116242c32a80a300b2258442095a90c92111c11f40598116028c420805901760bba02cc08b01462c9413682990e0e08a441e87dd0fc24b5c8f684890d221a6485b80591f052c964b0808b288a2bce4678ae714ad016602c87eb24a52aae38382292f6d2586051802101151a0e3c3815287633fcc0929162804308a4b9289c9004211f41d882ef85f64a22173c095139508fe383851a8117022c10b823f01461c1c1148d9f128a0b9a02ccf83042e1a0c34c925314aa251c87591671fe601641774947858a251a45bcfa9025e3f32395ca5524a50b9e74282e68e533e8498e8b1110a22cca11fc08b01461c1c1148759116e1a743c5823f023a1ba42ca87290e561d84958800d28b225849448991adde272a395c08b0eb222dc11f811d0f161654394826d0b2e48c4395814b029221f658286a48e57028c0458759116e08fc08e878b0b2a1ca413696d921411ca634e96730476010c13d8729152908fe55580a3116e1a740458707045208fc3b0800d00264a2495898af12c25bbc0fe423f916e028c38c8991155609b4045878b0d3a1d641148a93122621f402195d3047e1cac35280cd15db32dc88d884d10a63612352cfa91f1a1a947e5487d95261c644c8876390fa1d8c84c4aab811622dc34e823b008609ec6324a9b802a530245bc719116d29de09b8a9a94ab3ea47c693f51eb122de04582a5116d25862ee85ed1e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x580c177832115de32e4875909122c645942bc857f04ea32cc2959160800b114404580eb06124c343eb967300b21c0c35788690c1a20143a88333016200149c1821d1c62153a199d6832ce61e3c172833307f12016045845127b21e52228c0eb061259cc2288ae70e921e3c0a388048e9303ac184967301162b9c2a780590e061d2c3a4816d24ce20a4237852d0b3220161778cea8f1f5a0c1728c89190e216c6424451811603ac184930d00b21a44228878f028a0c1c504849f009620123c7c05901d621a43578691061259cc045870308a21f847d5929b0d0247e42a78751187a4f646c089ca88a359cc0a58451187a4f643c74805ab4263123c7ccc50d6f01b4af646a992ae27ea2a7ca1f144e216c51144a98c5233b2228c7030d5e369443443b185de258a192d4250d3a3dca184c0eb0612233c1d88a56861303ac04580590612195438186490e3620a43df95731ee60eac554430980b2022c3eb94252b6e184443542e38e960c1c50e4249a20e471c80291370d522bf20f1cd6500da312a0cbd1f5139503ae0458059032e03ac35787470e925a0c0f182e505520514bc341e3928e2b8a075c1e3032e0164381832506125a0c07582ef054e297c70040eb849219240cb808b0caa0164381832506125a0c77b91e912fe078c842875110521474228854f01d612a4bcb8ae3153e0c5c875911905c6457c41d800503ce2bec9c144a98caa1f5c9868805160d114602c87030ea2192441487e123f20b942a98e012f2e17b42f5876d19ce1efc8a996f9146a28bc1e88a2c8613065c04580590e060c941848307261a23ac5d143098492022c02c871b0756111c18443ab8e9605b41148ade849301643818197064a078c228968304920bbc15395c51c01092602c870308a21d440cb83ab064a078c124854f09522b8c54f95c52d062a9450b44a98116195402c86f3054600fca0884a91cbe343474f4249832e1144b4183ab00b21c0c045832503c61f841728ae30fae1bcc15193f7291e09249334451875601643818197064a1adc15395c5032e0a9c4ac808b08a20c221d5c0590e06065c19281e307561adc17782a7028a1e3c68246b7a53601621d5c0590e06065c19283ab11d5150e036885710b6311a1d5c0590116078c9ec930d060e0b9c0aa4325844a1a74a8c95a70c9220a43e487bf0f6e22fa0f1c1970116016438185272b4e078c35787472c020a9a0f1c1970a4e022c02c870303c61674a8585a10e965a0c1728ae313ba1f5c57c86f32b6e4d6c124ca3516b229020f1c0590e06065c29395a702960a8a0cbc08b00b2065c0f18249064a1abc3a386b707550c961928f7300b24a1c02c8703032e1d441928f730452022c12481e30fc20b2c5518a9e864b09240f181970116016438182250d3a0c940b6875125ae1abc1d5c2ef12ce0b2c4b143258d3a0894124808b00b21c0c3a383250c9213dc4148b35156d0c9624b80588493078c0cb808b0caa016438183ab1ee62aa42ce950b0b421d1c2a18249153e04844ca832510521a64a124325953e208453b8fa92ad60c92124c229261a1bcc237882104921d5a1d5c1e3032e022c32a80590e06089434e94250c9214541d5816d0ea2167c96b86af107e2ccc6f48ae3153e0b9418b81171cbe079c31a43ab81160164a1286491052195438187470a8e092428d82e515c627747d58a3683c701640f183ab11d5078e592819707562b8c02c870303c61d4435782ef16ce4a1c63f8a1696d735ac6bb8d830aba363250bca1722c52d9e0a882e5011a0264ad494e50c9233bc969944e966b1cac23c87c883c70164045819707562b8c592874703c60404173815683c708943f0815105ca0234ad483b303c52c960cb808b0caa01643818b250ea21abc59a8aa92d820a9a59ac08b00b21c0c0cb8b250ea21adc41f86af07562b8c59982e502920aa2599c7032b52192428a82b510521d5c00694fd0d5653ea592c19707562b8c04580590e8e16242a3858d05ca5e5cad482a4955f07c44e54a3d8cf622fa1d5c1970116195402c8703147a0eac3a88b7b15533dcc32489070a350eae51e8f7304520eac04580590e061d1c9438aa78fc22a8e933959f2cfe154a51ec3ab0116065c02c8703147a1d4435781531546192441487bf2aae5392551c7030ea21abc986865502ae020ca24880b0baa2084b64921903ce046a51ec225011601643818747092e192494f847919cd125e34e94248757022c98681970caa016438183ab1ee6125c3a886af054e02642cc86490a2a241cb5344978756022c02c87470a86151c24b814c90d7366c4e54497812a3dcc04582a5261a0b743ab862910424c5c67643ab8116065c02c8703075605b43a8866f0d5e125c32488290f7e21aa1d5c69d00b21624a124197811601643a58749147a0eac54f8aa30b3a065c165830701392a8e3a4874b0e061c6c551809d143a08a47b94aa38e9605b418382fd02423dcc0218225174a539254fcb35153e21549994a9f9622215c59843ab80b2022c3a587490e062a7c551809d1ee608a417f8a1d0d221a6417783aa95470c1c0a94a9f80b2022c3a4874b0e062a7c7b9822905fa287438d96c109112a7e02c808b0e9605b43a482250d3a02741839425174a41aa52acd6100da311a51ed8f90115282638186af10d21d442a78a3091d70a9415186af2f31) (q (ReplayFast.packedGroup 6 0x153e0108c771b3e17e41928ce305aa1c1c14c811d000a089c742854f2562205caee962b25f6272a2fcc005064a17e442082f51ee61a742268021023a10f22fcc02118ee367c1928299023a00141138e850a9e202c40b87bf11063dcc38382f500b24ac453188110bba2aba2a7ce850532089c35a86f90c1a25ac3838f73087a4d3c70b44e18e0e1a745d044a99f520a1c7bd446da2c6430414391c6887b3dcc11d92230016010cafd8217102e028a192c021000a1aec192877f02a258b417c958b1ee50c96002802101061aec38182271ee61a74192843d049622c46cf443d8d761d44b169050864b020c192438b901601643d78a1a86131634b7687e101fb189c67340838d760be462f402181fa020c002802106120a7c82f4309804203f40418f870eb209b408e8005044e11b43c582ab0b2a165c34e849b15420e2c383968324660c221c5c0831f0e03f4010846d05561e2c2ca85972a3201243b0826d0eb2047434e849b154209bc16a833b11ae10f400282270e1e5c9450c825311de1f2419991c3238246fc1c5919888db020c22fc78702a9114682385710abe34d21fccf0d056e3bca046d0bf116e4582010c0fd01063e1c00283f905360a7c04c8095011a1e2c2ca8c3104de3dcc3838dc3120e0014010835304a60ad411f801d0c8e20840c3945121ba0e9c1ba8cfe86a71c5400282270d020164872835287f3020c07e8f870eb209b408e815129861e1c2cb82ab24622a84051870700420c2415a800d29ca1d849698a19062a0d4e1998b051f950c263839231000a089c12982f511de016422f8333238246fc8cc91b50fe20b9e4168d6881472a8416a80a304ee0b9c3f8846d0f4e0c22199c6b90d4a0c8669f884b1a790c2634386d10d9a13143538f3a84ef09dc7e542e79f7a0aec8964277857644d207ec0830ef609dc155809501fa1cf44a582d39b76272a0f6d00705a644e207ec00503da485432980830ef61aec3818f87044e4aec02c85a9143203f4480823f10424ed207ec2270d763e1c95d90e50e061dec02c87190efe03f424f8f8f15060b9c4a582ab2b3641fc842834d012a1fc44ad42e78d765464ad2834d118907b600282f901061dec35d87031f0e089c02c827703da0aaa13bc083000a1dfc14d815481fb3dcc14d81508107020c07e8005288a20f4bcf86bd04ee0b96571826b05aa00549444277800a020c07e883d10820bd450589cb012a3d0a125c6bb044e1d2c12540fd8e06001435d8083044e09dc13d898101f909ee3348a3c81fb09dc38180050d76020c07e875104f63dcc83f82e50c92147429391f910525754ba5826b1b760b9a172d42525361a6415591cf02960bbc0f1427b8d761c0c113869d053609d4828871c84ef020c00289811d0a1c0c00286bb010603f43a893e3044e09dc33d84790fc22774b4a858915062a3c54e8481151109de38180050d76020c3eb95c7044e499c673948f095103f600286bb0e06089c3a582f90606287434c95491051020e00280831e0a022c07e968304030b5467140fd800a020c782808b1b3e0d0416a80fd251233bc35a86bd16f602fc3248175a5e62042045c2270e061aec76081750d01020e04187050e0e00146cf8253011603f4100822705323eac8f692d1093e09dc7fa8555210a25bc5b542779b3e020c002822701160a64968825301fa08047d591ed029609bc15586f30b320cdc2ec85ed0bd606fc40687bf031263645ca8b91109e2e3a041c00504a6022c6cf8fab0532089c04140fd9b3e03f47b98e8511bd03f611382991f5647b434e829d05361a040a887050d1203f213ac69d2a3209dc3404201853a14da07ed409267a5afa045c00504a6089c3818d9f1f56022c3348a1a811700141298703044e367c7d58083a876016202fd54919cd0166933880a800b001402c805f1c89016602f808b00b2001439d873d010603f47b98a9100b200143bd80fd15ce1dfc16582a5040103f602c800501161cec02f873d044a1dfc65f869d01fa1c0c96b89668493158c2bc8d4e81fb0164002877f0596022c112869d0e5e16a402f873d0caa1c0c69482e501fa146a041c00500b21dfc3bd872d04f6020c1538f73250e08060458059000a1cf402f8ae10e762bac6cd8a4522462b6a041c059000a1dfc045873d044a1c0c65f869d25ae017c39d89670d3a0164002877b04f61dfc396805f01161cf4381808315c22e84172408380b20ccc002405f81160164002873d0ef6020c100805f2ce65a0c0a28ae705ca321c69884711909017e100808b00b2001439d873d04ea017c12483531ee5092634e80832cc6080207ec2290efe32fc38a882128ce102c07e4201810604740458059000a1cec39e877f0ef60c24b39968304f61d6438c959b210a57ac32c8471196232d487590911e3615742fc408380b20014045873d01065a0c199814505ca025404c826d023a1dfc3bd826f0e3233545b6832104020922199c77b0551020e0458059000a1cec39e877b04ea0ccc1538f7301060d4e05d863702350cce13a8005011601643bf8cbf0e6a1c0c112869d25ae1cbc2d4830901320254046923b29ca4ba44e580f32a6626dc1a987b90c250c866678ff919a90c2600280590efe055a13ac00500b21dfc0a940eb85961384090400581d60c24b398af301d60c24b39805908a2001457387490f1e) (ReplayFast.packedGroup 6 0x166c67780a28037017c01080050152006c78283410e52022c090968305a9006e113930d0c26627c38186bb0ea20efc1338e8516c6006c51b40a984d2092c0d0802101520ec2134c24b03420084293942925a2127a0d0c05f0042001411386b50de6068412387031c8e2a9c3a8424b80be0084002822702421ca4a2287030d761d447d589811ee61a7451b9695137507ce5439428814316842cf86490ca608fa031cd791af6213469c405f80c602841259673000a089c02f81f316520084722826883e734440f98a5684970014113802100be092c09080a104d21c640f98d1115da0ca40668fa884d3367cac5846c84972a4c0f98a9e8143001402f80630042089c050829b04961c640f9826915262bb40668e4505963e0c7be8fa90efe561419682e71fa109a617a8f3484970014050829b04a6017c0108d9f04d23dcc1258299107a1f745d3424b9b3e089c381824b04f6199c5d3426985f20bd442040a1800a017c0108227014207cc3fc8a9283e71cf4071c2992e49028602f80211b3e2a7c05481210a4e16743a580e280d73a14958928a80bf0014010806300be01ac03080a1271e4d2c531826881430014010806300be01ac0f980a105323dcc3838059844e3a1402c92b118b507ce0219349046d028603082f92ca64d2c9c7891b1ee501ae031805f00d602843fc80ea81fb0804acd84c5011903ae14c8021000a089cb92881707f501ae02f80630042001435d806b0efe1cf43f080a907f62ca4381896080bf018c010800500be03ac07e878b20aa07ca12dd45925160b5a0f9c005044e0084031805f01d603f414c8e8505363dcc38382f5256251644d840fd90160a6c12882270efe0be43f098a91ee651649458be281d7018c002805f267a202c14d82530042089c07582992886016441087af23da1c1c19b80e31ee6269c77b83ce81d73a14113870304960e2a02fc005044e008403182530142017c052c78b05321c5438c870f234a03f49ad85d90c1a5d8c2cd405f8142001412982270efe0be418187e10e06017a050c02100d651141cb872880d700141818021261a1fe439440638042001411386b50d22096c031877b0f0e0a6403586fb07f203ac054967307fa58fc27184d7061e0f041e192bb0b52380c2f8406b80c61dec14c825b0d22001435a8021044e1bb40358061014a58fc0508dfd008600fc7b9870705ea1a043c98b0e80d7018c3c380a900c61dec14c80050042089c3878e371e5618a40358dfd2d7207f2035c063000a089c3bd82990d221c3c795862904b612a401095fb00d610f481482f503e607f2192c8fb165d018e12d80050d6a495434886f90042112c14c94430e5203ac19280a9242201841fe803f2c7e4e3c4d3830f078237f403197ef1cbd112e35a92550d22089c381824b11c217e212dc021000a089c14f825b0ef61e1c377829901520fe6b928a9284b7001414f802104b6068454f8397824202a4192c52701c50686002829f00421bcca2187290342048212dc005053e1a4435a8021044e1c0c12588e11b3e1ca44b58ce70152192457c420187f23c6a0d0c2470151008601083252ce6001411382011f0e0e5c0d0968305aa096c3c5814b16525c945aa425b8042068400282010f0e1ad422541a1872e08047c38021064a59cc002822704b606843c5814b16525c9468841a1840200143c381a1299213320d0c25b0d220084100839703421e1c00286b51f0e0c94b3982271a221c6495d90e5099a0d34649822f212243147f490c1064e14d453894a11d0e353212dc201295e0e5c1008021064a59cc002825b0f1616542cb814b11322ca48778a950d0601b48e0808d195220b417a91b484b70e5c1008f8700420c94b398005044e1e1c376854f04b6117c1fe803f2bb20c3c7018ef70fce50b4491454f8f0e1336b1f815489531ad411387190e1e499c95d946d276a57ea1cbc2010042001435d877f072e112eb168154872f0e5c00282f904021cf43bf877b0d763e1c01083252ce6089c95d8d1121ca566c8428b29093e0184046965329be130453889cb0cb201b49988d38872f001418182010ef61aec3818f87044e1c549ad8ce70bba1844314839684030084002844b0402184c2258021064a59cc00287030d761d44b16826700360c245948a570e061aec113805886131c0c1844201864a112cb4180051e0a022c100444b80420c94b39844b08db195400295c708da242c2269445107a295c46785db16520184bbc446d800a1c0c181824b261a20fc3488a570fc65954594444b800a0084192844b0952085cb39846c8953367c00286bb0e061d3418183251e4a008422596731f5631dc5948061007e052cb2995d90fc21f6cadb84cc889759cc11386b50d221be4460860d1f5612a414c868123da1c1c77b8e03061e3e943ed83c108964d3c2f892d113965284a2e44a98d6a1c0c184874c88db31dc63e8b290296196423643098d76089cac9830910d10c962a7832505320014113972509511a0e54a806d193a326c2408ca08953153c192829900421a0c3c585950b1e063c7b98e2f1f06370c48386d11a222c1425446d18e0e0014113880b2052208431a86cd8396272a0c7c005044e1a74ab9823b0086205c688818f0d0f1c3c02c46838d06153a2fcc2270d6a1be4306896a8a9f0c9401080050bf2153c309cee31079))) (q (ReplayFast.packedGroup 6 0x1cc7b980a91ec901ce05080aa80c7001400d80730116018cc738f3480c701cc00d800500b2022cc738f73028e421432c870f0e321c5411382ab04de1ad43bd86f114e61a0481f988d00c64394352808c8117016401080050036019c04580a52eae367c054cdbb0cb614a2052c00500b2367cae3801b004201cc15597730d6a1a4437a8dbb25d6272a050cf031421022e00d80731ee6639c0024073803601cc8418073003602c4002829d00b2488400d814705de09bc6af8d651b0e1fc46b9407380e6016401080050036019c11387190116028405297252f3e19c413540a594322a4c43e8aec8143527432d872d15261ceca9781168117001400d802100b201ccc73822701161ba4b928a19160a3e549e28fa880e7016401080050036019c6cf8073107a5e7c269407380b2001434e80210036089c38186bb293a1d4432d854d04f61a041a6872a80b30084002801b00ce0164377807305363abc050860d014a051416b40a5800a006c039829b0147639c7b940a1a8ae2c6204fcc550219022e002801b293a055a039c05928a21bbc15580050036019c0108eaf044e1c6438785370ec2028441086bb31561754039876304de366456440738f165a34006858f2d16140cc364059800a016414f80730042022c10b801b00ce3abc5294073800a016400d805bb1ce017a02cc0210036027cbb99883000a095c15580591d0a089c039930d1c8e0d04394805b1ee60ba41238ff525a2127c137813d02b634ea039c0210036027cbb98059000a0efc0399445089e1c0c5b181111b2d01ce010801b013e5dccc41800504ae0aac02c8e85044e391c394805b1ee6091c9d1826f1fea506c69d80731721027e002829d00b214dc00d80050ec609bc3948b13288a527417740598042006c02c9773013e4e8c169409f8042006c02c97733106001412b82ab1d0a089c7238341013e0efc02d8f7305d2051c7fa93a308ba2e4469d92d1093e056c0d882d080b71c1c39f88e100b5027e742801b000a089c46f8f73028e3fd42a8826f1abe34ec9688d43093e2d8c8f68cdd0a96285202cc021000a0a7402c87d7102233c4002829d0a6e511438186bb0ea24a7c24b4059800a006c0338021053a3abc4058341013e1efc10b80590146095c60480a5044616c2052cd67172233f421b83d5232d028e4a2829d10162084757822704d6499c3ed870510221b349794059800a0a7440588210a6e008400d80590d7a095c40884530c1a04040f3815702ea14542cc4059800a0a74010809f042e25143df87af0f7a14dc00d8067044e09ac93391ed31061c1c9dc8cdd00b22dcc6a184810a9601b4612409f8e06493a010c01b000a089c17b83050602094c010809f053e0a6c10b8f732bca00fc05893b30146029475940a39086202c05180a5a8161e2a051c9450f5e20848f693fa813f006c00283050602027c759802104a60bdc11380a305561a443c3855125ba09fa051c26d000a0a7434e8eb30eb2006c002822713921c64387906d12262a4c576868111de03343c694391f2a3f3c7e58fd12b0a08843808c96813f001400d8301060a210c01082f7013e0aac7b986f30dde091c394845d28363cdc09e9162813f00141138253053a027c050c68700261d8204fc005053a202c00d8305042e0c04421802104a6089c4a287bd0a6e1ebc8f681f30eb50086002801b05ee017c081816d0602089c01092dd0d3a5d52010c00500360bdc02f8021020605b41298301060a367c38c870f013e0aac3c590830d12165c22e8352813f001400d82f70042089c129810302da367c95d90e50e32093c18092e10de247c4046845d0665017e0a2829b1ee5016613b91608043001400d8301060a210c12782f70042202c3d787bf0821008607f8103049e0c0418282f725c21bcc3778f73028e3fd422e8c091abe359c63884cf087246da00dc0050036018402f8021044e016404f962d2c4e19c435d861301421c6405140a1842e0c74270879e813f016402f8021000a089c04f871901420a64b9280a387f22bb450c82d52d0621f2050c09f0e32006c002829b00b200843bf80a1130240b2050c7191526126406f8684813f016402f8005013e367c41e979f0d7a0b9204fc01b000a0a6c14f805f0e061aec07b894a80b3001400d806100be008404f962d11b2589c3388058813f001400d806100be0084113829f05363abc0458299013e1c3c66f806b04b62a6c051409f800a006c14f802100be022ca2282991d0a089c04f8ce305aa1c1cb4192b1059620442ea860d0141027e01087288117018414f8eaf10160a6c11387030d76252c93398830026027a00dc08b014a1c3c38c87150036017c0108005015259ccb8b8e132c4e099c59486bb04e502a604580a50e1e1c5400d805f0042001409080a90c262a4a054c6bb2c6e3bfcaed834d2ae63dca045c0a500423914052801b0042001411381211526038c090801b00422a4c13680a50e321d6402f80050ef61dfc4c08f731a521a2404584e915422a0c18a93ed1611029600d80210ff22a7a045c1ed22c9006e010801b0e32037c045801b00be001409080a52c4e099c35d80ea814b002c00a876101474a247b9408b80361c6401080df00361bbc002822701161f843c586bb0d0d022e00d86ef000a089c87787190eb2017c010877f014a1afc090826d150e) (q (ReplayFast.packedGroup 6 0x314a051cc7307da317203bc6c9122a01da050c2611725027604e981f3031027609e812d026e3b12046c6652a79022e11698e481074a1ca90407b8c3a51ac9be851080f301fc5de407380da5e0a031c48d1461017e31f927280b7274479081391d950166097813b1d89015609a8f54805f50d4609402b97d2313c3938c3a80435a1c66c401b8bda5bba004c577161500060028f3d22d604f4004800522d63cf4000806d003600848868a5923a600ac8e882930ebe3292015c00500360024010910d14b2474c033916b1e7a000403695fb2c4e11343ef8ca515ca32a4081927a8043006c004800522d63cf4000806d04f232946518ae5004247443b5875f2396474c0a3854700be1d4c0fd863718a50086002800100da002479e916b04f2006c348802100c6472a010c691000a00040368ae5194645ac02d91d303f60b6c62980ff1909006e004800522d63cf4000806d003600848e88293194a1d7c8e98083249259cc9774021800a45ac79e87df000a00848e5801b001245ac000806d194a328c57287650ad6474c1848c9e80430024348801b0d6a1be4002916b1e7a1f7c004800522d600040368ae500b2164cb3995a925dd006e0028f3d20160154004916b000201b48868279194a006c8e881590ed61d7c45e91cb23a621fc05085272ce65094864869b005e5c7403d401b800a3cf48b5910d04f20004036800920160b646428a1f14421a4401087030d5e21a405282fd011a2872004c00522d63cf409e801b001200148e5916b23a21dac000806d1e7a131c69d84e91626357c0158d510abe54b46a3402ba39645ac8e8876b000201b42638d3b1c3223f200dc01b00e60a74c73802a80e71a4400280092396006c136916b1e7a0004036910d00c701cc03191d28013006c002916b000201b4004949d23a601e48e8875f1abe2c4c0fd820d18e22e4407f8101033208b49678d6680f3001400d8009293a474c8b58eb51d621a4435a807905ee482c04582df23760f0c1e08441032e41a2045c005000201b466a92712c7101e6004829d005700149244009803600148b58f3d221a00248e882a7005602ecad492890a0a147c16680e680574bbc0588147244100260028f3d221a015c10f8489003609b48b5800100da016c8e9824d117a21fc04587070e3a149c28f85231faa39248e2802b1052031c23a800900f253f40b4906081173a24977405b8e061abc2a387510ee21d3418382e3013a26cc0a38f72803700148b58f3d000201b480581290116474400d91cb0ed6131c6af8b131a760544274852b14b6351c25797228037001404591d122d63cf4805812900aa09b4000806d0036474c3af82e1130e357c19d869b0a3e234c444922d227e02bc0fd80ee8037016c05487030035016e002808b23a245ac79e900b025209b4000806d221a122416c84dd13721d7c8e591d300b65092045c005201609b48b5800100da1a4404591d300420a74924870700b2472c3b285351aa21e8438e4059800a4924383869100b2149c38e4059800a3922010c00522d6402c8e982e10d223cf40948055000201b475a8eb1221a57f402c88bd239621fc445802101461c1c38e86490a2a121c11f40a3800a44fc97780af0a4e028a045c0050116443414e8005249202a64c082ea81171abc3818691000a402c75a8eb101161f8405282290d024a6c0f486491f5647bc28d91f907561d32052c6af0e0600148b592ef2492089413a408b800a45ac35787030d223cf4094800100da022c37a801b04524a6c32485270a3e339c0b6929f1369006e002916b25de006c92440a381e214c42cc40a19e7a3f54724951324465c72046d1f92849022e25e8279000a136401091c510f221ec018895f120a522432e84850a0a4a6a039c14105b60162031c00522d64a1ca129249035e4bba02fc2ff1425016e282851f01cd01663b28e54804312f426c83450062471200dc5272b4d0016002801b0042016402d805f00ce589c52c80630f16052455e8af71ee5018e00280210036296402d861300ce589cb1a8d9f26965ada02fc2ed247d016e02c80050036008452c82f70602016c7b9803f0162051402f94e71d65017e0a2864f044e4ecc01f95e500be067476b934a80bf05143278a633029016e010958b00b30014010801b00b648fc35e80672c4e296430980592ce65a0c59487ff18ee43bc3c5849f028e03f4a98858b01e9016600280210036296402d8613247e19c4033962700b2028a02dc0050036008452c805f089a097402d967306020bdc11380631a223acc4898b2925761e1c1a69085192608bc84890c5217a0c9c41686591ac5018e02f805b0036018c38c80df01fe3bf2031c063000a017c010805b2ce6006c52c844d18ee0bdcbf782012d5e41fa031c02100b6001400d8a5900be03fc0a393a31fea09bcb90405f8042016cb39800500360c0417b8a5900ce089cc0a95fb0cc619c435e8b2925ba1ffc63b90ef093e03f451480f480b7016c002801b0042296422682f71ee6097434e8005044e017c33d86770026244c3b08a1a80bf0084002822700be4aec1a6957280bf00846cf8c770d3a205c37c860d269e55ca02dc01b000a0bdc7b980210d3a019cafd98150ce2089c18092dd00b3008440b818f18ed0086002801b00420164031829b00b6639c02f8f3480b70a6c0338d9f00b6) (ReplayFast.packedGroup 6 0x25444a19447289a32122dac16d052e16c60cc8b0d251a5f022cdc7cf02da0a5c0e58b09199a34d468994550d1a10dc393944701ca4bcc41a97d3193613c44d0824325aa4accb42454f9a3e354c69e987b19b115360ba81990c7a01b426c89b50fea528c94182970bea2c4c58187d30a8e2c242a58b0d2a462bd4391843729e200248fc956102fe4a422a5c5f507621c842b580e5319e53c22a3c06d02ea18f4964894d124a4a146ca926b161a548c694453d8a922c5a271d27109c514de99f8b168a6b14f4294c92f11a2119a286c44129fd13fec5b8174892718440cc865725f61f6c22086a30216041c1e68027031e060497f420f8cae072c322849305fe18440cc8441041d138e0368cd300da34644ae95c91a99137641a89a3119a119a044c6110dda53440498089004e041c27f941489b3184449698b719c1135e99d8a92899b133456844d38fb64f32266c06d15fe04b458144ab80da33dc0968d168013160c0044139a45e04e2254c56d1aa1126611582250639125e08098ca85db56fc0c642e983324a3432b82ed2d460ba2182c00b002e0c1222ec6572c6a209443742b383aa075c7b8417580da05d406e420d8b1613a20bac175041a211c31b420d841a0acc9388499015211740ba806d17262e0409687d1171a1124254810103e222cc8f985dd0bda1cec95f8b911712191c24b44a982ea01b422e9271170212645c9812d171a12a44198216895301b45c581cb08ba49c45c08499172604b45c687d1056602a40ba86570c7a123c2b58b8729b6181c3cc8647211255349508e2f10c11266c24817488bb01b4159849882eb08340368175138e271425484872f5a2e342fa82b316ee03f45ca88470c7a196422e819f16da2e2c3938719171213ccc378b870b2e1bb4965860d0f321eec2da8931124a14e425094cc895308340ba819f00da2e549388b8102ea2e2c254806d2b921c645c444a988ba2db224cc20d16ed11b621182ca833f163c23685ed033e34ba236c101251a12aa0bac20d02e9113e32492bf0bbe1742226c58d26c905d622e806d172211b45ca82b30c7a2db439196b7089a2e0493589a3134a072c495895502ea4b242f985ff170e2e4c32393410f7a2e24aa5844f2b45125ea9c954a891f15f436294d8891b213c6a5444f81ca0404a848b8a82eb4b240ba42b38566109404142b380da0acc227820d090f2e4c4258b94889f0834227447599c226d2227c42505660b2c227806d138a271c655871926b22e345c4860d01a22e1c24085710a1a247449a81d527610ace22e820d00da2e540368b6d294e2e04227806d138e271406e8719171257241598b8a88cf0c4ca5b444f88ba113a22fc6291051113e2128467089e119c212845f01071124041445fa94e2194b6b845e88cf01b4c248467041a11b65c8884f1729119ec248cab2506117e106844d8c7a01b45c88b6d17022e545c685bb0fa61c8c21b85f508991176036939301b9113e4238d9b1b3d11364d294f112aa15f40ba444b9f8e1fbc7f2443da39e4682208c233066d020e30d80833099049e2ae812682d731440b5408b8eb2022a1fec85f2e490fee1368b36850b047c14243f990aa25a21f6c8510c050f3e03698388787109443843c1884a323a13cc86304f10ec642798d081eb01b407a40a996ea02a21d3c11d17310e961b88b9c83f310940fc4173852605ca1d0c60d0c3d0e7ea708eac873b01b4b8642f985f23bfa1cbc29b12350e2e2e08eba86a710941d2434d884a0e8219bc425074d0c76212839e861710941ce43098a562262014c42500510c1e2128dfe860b18040c2430386162a62034c1a500d10c0649f867885ff178467242fda93e4ada00ec01d13050bd60368d70826b04d48c042ef884a59ea176c19d14d50bae4e088c885d34f545ad42e780823dd2172c3791c5900d6212803485c7218cc5742e19382123a16fc26d0ea90b66a808e4285af58cca1d880e85ab10dc1c342d3a602082a168c6f317d50016002916a8597211c00241c989ee1624a8e85d10392071c6de8026853f217c41187150e1e46ca14ec6230a7e13c4c084299833a5be213fc84f18e909ee2b88b0884f31bb49a442779aaa212c6a9427594ea215453c42738ca650b4c14858f2bc2040c2ef862702a652b4a6e427180da216c3c14175aaca05d2137cd0519b6334cc688cd084d30664a15426793fa01b453942619a3601b4603425b978201b463a424d82024afc2f693d084973c1c77d82711e61091e7258e4d1c75088e35d878a844301b4624421f98de01b45dd421799d22e42100cac3021e2b3a0f9c21916a507b6608952317b905d65c48175170d07a610c8b4e8377119c50641af8bea58820d0c22b045221820cbd7fb12b9063e2d28609165905d6108864b157215ac9638b8a81bb03746c48ac882d3311c1038bbe82b7348c2b28d2682b315fc2bc8d3282730404a5f92be825b1f440dd4127890217dc25189288243111caa8411782fe274a065c64301a2504cab7405f890217dc065805f2f5e049c9e38918822305c4c4c410d8fa62c0a07ac0f5167e0f445a040fd82ce4adc45640f7939e3b4a07ac3db07ca2fb2078c6c9167503be2f78c1681d7595c18740e798da01b45dc40e395ba01b455f40c798ce01b45d940af961201b456540ab9e5a1bcc40996aa81533a2c5c240a580fe)))) (q (q (ReplayFast.packedGroup 6 0x29a408b8a4b02222992049c06900da018c42580930e323522049c82b00da024c5858a610215024e38c806980c6213c425882b00da4c7440a8a750215018e108806900c616940ba810d0c1e066432b863d00da27042e086472622124404982cd020a141410789b315fe5eb458a85ff02122c34b96858b06aa27a4572823d10de2c0c4e68243045e41c2084d5c92e72157c39399151605041638c820f1615024e32384910b82270430781170212041499d97ad02fa1a8c57a8b15254616f43e789cd0f322c342af94da80d3084403185a502ea043430781cb1056066432b863d00da07bc1668647211212440cb850500d221941078b13162a002439185ff0f9e024c21381f102ee47942a2859c841f191c24885a5012e4e7c18040698a0a191c41582cd08ea16940cc92b702fa0c044d98069160657242858b0c832f01b44158475032e21941078b0b14c21522107c1cb0cae4224415806d1e524a8430a84f909f653f43a9822d056a43848a382b722f907be0318175021a183c31e806d0b82191c24889c1020a1414084817d0d464adc9ab92a316062c545898aff0f321f4c1eb800929b5042608b81cb033222e40848af4820b270408b854915ea2c2c0829608832f191c24885a5256e4d040be83011615045ec5b8a3480c70844086882b02ea0664036806325d626ca086c211105605d40cc806d021a548c99f84751366018c9e8806d02ea4cfc0e589b30c2a191c30581992b0e07ba086c175033218f4036816d021a00440118a6514ba498c2b295b528aa28d44a680e5046104360b6810d039620ac0ba86570c7a01b403197ad2112152458a84f116122c343e795b530e6253457a892512ea5822086c1cb105605d432b806d021a548c99f8af508ea26cc5848b13114a1c8c03185471606185484492fb09261684315886523c904364158175033218f4036816d099e0434008802314ca297453a92632b6a5154045991312990436086864702ea182c2d2806d099e05b44158199041e56fc95b8197009e05f4180810916122c4c0348116841f182c2d2816d0332195c43285492af22c24589859f162a5dd48f14197821a05d424a816d039601b495b820f02fa22e45848b13022f151c581410d905605d4036806314ca29a453a99190761042e036817509b2018c427933f02da0e1c0b3930b084e515407298b705d2635c0e5810b314204344ae8d191a9a34dc0cb8cd319f232849b485b90fa61c9c47483d304861884493892f076a225c468833d0a120bcc1568416821b05d4985842731ae0ba4c5b94552c6a039499f806d021a045c137872705a661bc2b284a30a6a3272169c11716ca326c32c85292a0d09be67b8d351a82327c24083d3048643ea08bccd1199a14ec667410d9a2e344c66398991a29042e99f98d705d262dca2a96350e32041e036822d0ea634146048c7704860c4c879406382ea045c031810b267e041a085c06d162a49c4266410782ea4cec0ba863d00da51549859271316e039421384e30a9e12acae58cf5025a344a031c11702ea18f403681cb021a548c99f847515ea2b4457f85f504de018c9388b030fa610dc0498b130b1634aa049c0090e4653c2031c4af0c9216148fc85d10216041c2d580270126018a137c17102ea4cfc03680af27ae2c2c9388b030a8e119a086c11702ea043413798b700da2c345688af50e4e0b4c585855f2b925f94c5d8b0285a701b45868af50e4e2b4457f817102ea18f432482d316061f4c2a584678e322c4a169c61125f6134c03489110ea637da137c10d02da05d408b806d31ae0ba4a2a930b316e0e1c04b80e5084e138c0b382d3076209bc26e8c0919ae57246a3426f876217d40ba98d705d2025c31e806d0b2609bc393850d0fa620d44cf89a30da623342d9847f09d21bb42338ca48a1b1c64604426f80da1c6413742d39a2e327c16984ff8e3213762cb935085a733446a8822d022b0b4c935410d822e05d431e806d09fe38f47a084dd015e62dc5868af5022a61cc97d810c89bb045c27f816702ea18440cc863d00da635c1749455261662dc22e80e5084e138c26e93d70a1a333c6a0987b1a29143603684dd035e18f42868d9319ee345c64f87d3048615344319573045e41e22a6c4cf045a53c2286c06d19a2330c642826f0aca218c2ca9573045e436a26ecccd1a6a344c64d87270fa6137227fc16d02ea18f4036838715a22c3457f80af02e256d44a786d3276e1e64c5b8af50a1a0434c3943878c220664c6b94552616173c34681b907fe102c0078145115d045e0ba819900da1534a538297022e548c99f8475162a1fd458184ff16120e1c0bf850baac24f421c3c4af0c1e17fca53933f1606548c57a8437052e0664bdf8ae5070e2c4c2c5871913ea5584b7b9545282913fe0ba933f00da548c57a84370c7a151c5898719161615c4240869f20ee253c47b84210a15045e0ba8297294e15340cc863d00da05b427f860f26762c543fa8b03161a1f3c2a58b130b6234a408b81088b6357242cdc719161513fe0b68175052e529c0e5863d00da13fc2a7859b0f9e05fc45c8b0d015e61cc57a459b82ea0a5ca53863d00da153c3e7859b0b6a16c4c3995b5199e2534a2a84f3124a25d22d8c16d0b6116d66668d351a665724689459b80da18f4a53854f0f9e05d4324859b0b6a61ccada8d29198e) (q (ReplayFast.packedGroup 6 0x276a294c06d14051436114822b0a19144e354885300da08a41158a070a1b21843d9450b8396105a284ca4d2aea4082180c30117c113fe11482251ee5138e4ef8a4f004223ca26ccd0b09272fec0108c6103f62fea23ec219167d0c16036830519f511ee5ed806d198511e603687ac860b0084a1342f385e601b4a1342f389262eb2131c263292a019ca36852702a9099e67d806d17f108160098015060905b6154926d0545009621180c28027004c102806d14f60814036816d004a0bca102c16d004a275c4fe8205135a004c03f8a0482db099c0b6802113d6086c10c89ad267e26fa1cec4e314250bce1e48a0e804b099c012806d0a1500960098a0510b227aa009c4d902da004c23d92bf2c9e13640b6801308f64afc1ce40138a1213640b684790cf6099c286806d140227c417989e30aee004c42e98c713ba0c8c8b99177090216344f740138a1201b450085770cf60bcc4f1869f12a625dc26c84ff0aee05b4009847d004a19fc23d83b50ab21c7cbdc450d84ce27ac285c0212c9914262848a730a1211ec0b684d930522cac670964c8a1311ec0b684d930522cac27fcce1073913e62fe956289c74bbc48b8fb489b326bc1338021321626b225dc469059511de1da814c85330abc3fd408b81161f8c14c408b8886022a23acd4500da30ba0d1c06d1855022e3f186550346144c0ce972d2622424c045978b08ea191c2d2943d08ee0d0c79993c08347182c23a85a51516068c2d2860b1516022c25d86550fc62634a3844d798e207ec6af44d3a4e2232a266c21b135512fe53a806d13fd12e62b785691a7512ae50f806d13b1124e1038bee88b7195c3ca43b798e60976b078c1884af584c629408b84ba1f940ce860b0b82191c2d284931e22095c35a808b076e208c407845a892b32140368bc288b7195440f8d111d2e3b0c7118ebd06f2116a249c25d033a1f941e5c3cd07fe0f2a12ec7e508ea067430585a5071609741e683cb09264e742f884b9081619cc338860b0c8e16947b983090b7e05f496044938fca06742d2860b04ba0f2c1e6840b1c050976788825d1b865a0c70141238926048c0978fc089273fec09d8f56891f008406144758c8e0674ac3446794e211b4649437786ee426a08cc697023110de5f88bfb07f22ff2208c25905450ef6322988a876b040c2a043a7838a5ffa1d2c7c502da16342a8438789ee23c2094c12911522c6c25f8b2e86bb1b7415443338dba495a180d045074a0dcc1ae901285e719a4338867f0cee640a169cbff0042343a045c60b01150ab65a0802117050a2656b8021166104a647f83a71aee15d46c140f7af9a03dc09481331eb909de36e929284df021cc564265866e058418e424b8fb2183491e4245a5ca0c4211ece5d1cb62cb2118d0df235e0a247a8422d8e4e30e208ac4370e4604520fcc41b03f1022e04585a6841f18eca6d41f1a6a62b420f7c6410ded076e42a848e835f0b2c8e8408f811e05340ab858d2d1505de12581772c9209120cbcf410371063e7a98f490b5e3b9a0bbcf272c9242720bad2d7107d045e21b910e82230b2c061410d8ad6160c567410b8216313c623884f1895042e0858c4910923112085c855116904263ed818f07990416212982f020a03a46f0410582da040c0824107804224ca082c6690e9d024e0bf8093036d03a621280e88127010c02083368117546c44181b680c712bc4fc83bc80430844031802102ea01b4083816d24be0412031c211004205d4036925f0a6e01b40ba802100c60424049808b1aba355426b87191a7e599c6a54109a4be35a2049c02102ea01b40498211020f06649678536812708440b68175012600840cc806d259e041653e853c812705d492f809300c600840368d691aba340409692711a41024e108806d0042022c0ba9631033229fc53e8b1703960a5c94695691171022e034925f02e902260bf841080d3084403188651b3e00840368d691ace29f453f8175162e14dca2a854924e262dc6aa875301163574690856b23ca04b40a481471a023f8c21281d70001018e108802102ea01b403181cb2b7e4adc4e09849009e05f453e88b9162d018e0ba861100420664036984914fe29f458b85371aba515493898b72ede635c22e8d2119b634041c38ca902e2090c0348d3f0126018a034cca91a0203946aa856500c601a429d8d4a80d31654299822f20e9018e66d8d670ea6022c18f90f2804301b40ba882b00c6212c010821100d20bac4d982e080d32a4c5588a790a9100861088063105605d40cc8021020a05d40cc96ef02ea018c010810701262b44036827915fe05c44da89b309a601a4282860f108e066457a81090f321eec0858b0d133202240079246821717d4a778931124a157c39393db27a104260368af516061414989945104ca037c57280d10626076a083c1751056018c010819925d64c72034c063105605d40cc8069020b4bac549406982ea01b4034859b0127025c27f935680d3018c427882b02ea4c74a2a9271316e4cfcc6b9635020d00860ba882b00c6212c31e806d012614140348a930642356c1999455316e4cfc2b880e5004209dca83986f2a4a249a034c09300d201b40d781751056018c31e86e1020a2c7c5688aff0ae212040b885b3126e24ec48f889f01a2500c4f2410582ea20ac03486e1012601b4085933f14ba) (ReplayFast.packedGroup 6 0x8dc0288755009a045c2de82d710ca30fc61186c917a6635c11983cf169a197c5fc83e5209d16f64238719046e0144024929f0eaa0b5c08b86f90ace16f40288049253e1c6408b86f90ace0cbc077876e8b7b045c423877883e707cc39085bc8df3159c4b88925250a1be460a8c49186e308c25197031d2a039497d82608df325ec4aa8971124a1a7c6218c3518421c8496486172d95159e37c8c370ace308a37cc57d0ad6307a16bc719046e014402182250b2613a4432869d0db61bcc2e79461047108de38c82d70b26219430682370f7e1be4911809927011be62c982370f7e36c4ac44237a77225bc11b44fb8cca07aa16bc7190e9e21943aa82250d3a207c389881929ca08ec34482d70a3a13ec28a86f9004e19fc07c81508df30894a72869d04761c4c34482d70cc22d7430f875b0df11d8660980691aad1bee2ea85a90df50b5e389864903964bcc16b475ba9ca177494682250c6607ac07c80ff004e33bc3d59101082d1d56adf88648e9f1c64449886519564ee239ac68916011cae36085be8e0307cc62446ff84322d122dec219169116160bd94468a5f195ca868225004e1a8c028852e89af0b2c75844d39f763dc41b78fe48927410c8a8836f22fd0bc62d3847503f6081c60742d180da214c619427d9826214c621422d84fa43aa0f4c09b0de66014168880b0b0a33ca08bc117182e135c08b8c1700d231f208bc70112c631f403684bf040e2ef408b8c410a9207a208bc06d0e020bc463e8117040e2ef43a7896310a608645a798b7267e2f9c99d85bc822f1d3c3808963045a045c63e806d097e08645a7866111950bc603684d318f908b6036842d086210cc6048be729be2ef208bcc7d00da08645a78c7d00da045c1038bbd24e201b43808c7d040e2ef462584930e9e214c4b184bf181262dc5f3872b1342250c37f8734822f1c0463e874f10a6258c0368219040e2d3c5de86110e7a0664c6b82e917aa3024c5b8be7146611743958243022e268cb0e88cd267e039411682f08e9f359c0368c4c8e9b3d3c22f4749a80200a471e864523d11d0e16591a08c5b18c431680b324b24c7c0db473f8c6a48e4281473d98fa0f6439e81fb07b11cf61038c1687b30f6439e8c71004231f239ecc1707b301b41ec8c4d24be2ef239ac54918810f66415806d177a06643808ad510ca621430882e9190630241ec98b717ce28cc22e93548e571f4c03689a9267e30e2394d817004d1c06036821b18891bee30f86f98d12203a37bc0070dee0ae415b8e108def397c15e8e048cbf197c5fc46eb8dd60b1c15c8ec88deb3ec416091208dd73b2c1608f088533035c309401380260a62374c0132ac105d60098174853f004c14f41c98026072216bc01305ad09a6009826886fb004c1be46d180262aaa035c01300d51afe009935a87fb004c1fe45cd8026173235ec01319790c0e009830282cb004c0b2468d80261a322a4c0130a911ade009920085ff004c17f46a58026581a351c01323ed0bf600982fc8d13004c958468780263262342c01328cd1a0e00991a28d03004c95d467f802654ca33dc0130fe50b8e00982e28cf3004cb9b467780261ec2338c0130f9119a600987c08ccb004c9e9466180265dba241c01309050e36009838c8cbb004ca51465b80263782327c013300518fe00997848c77004c46d462b802626220d9c0130365161e0098586834f004c0d34623802652d2310c013152d187e009943a8c37004cb624615802656ca1a1c0130685184e009936e89df004c277460780261baa301c0130e85180600994908bf3004c93045f3802625b22f8c013252d17be00992e68bdb004c93345d180264b5a2e7c01323d916fe0098680804f004c01345bd984a31146258c4d187218e460598728b730ae47754263ac56098a2dac5ed0bba4e32012c35b004916c65af83d307c60fa45c045a798d201b45da4065802617a42f180650686485c01344cf899e34e46a785671abd08268f992fb2b8503767d980dd0411166e10c8b3a8ad31adc2b443f387e62da4653454d8a9a3a5a2cac8a528362c422b6c06d2c2915a66ed8ba88aa3153c7068e9106da39da2a7c54f1c1238722a7c35f06f23a022a6ce2306f23b0a2a5c611101d133672884cd0a69151e2a38fc506da3eda2a3c35f06f23ee22a0ce6326ee37ba29ecfe51fb216bc7b8453b800e39cc15d8dd68a6f548451c81e523d513361bd836f099914d67298a2a8a67175c2f3880c8a2734e40368c228a1b243c411801f05ca0dec71a410796fa041c59f44e3a14e43641b190b4838310940e08d1d29c91336abd914a864b524c7c842d9899a0b6419285630ada360a192c325099b27dc266856b0ade2c8a266c9f71642160c6be42d99b1a23ec2bc8d7e837744847ce8f13058e0b1489c908703431094785401f85b241ec84d401980321aa400f802113cd007e00c81bb0d51006600c82190d510066036853313aa0684009850d09c6144c03686a90046004400f8019137a281c0cc93d50cc2498c20e83d1085a1f4c4ed831508e623e494289a913e64cfc266450d8a66138c286851300da1aa41148023003e08ac4de8a0313aa0f9c10d89ab16fe27cc0d08a070f9e072cc5b930b082e276c213841b127114ce10386a88a1b1ecc286806d045208ac4ff84e3140e072c20b84190836110422289e1268a))) (q (ReplayFast.packedGroup 6 0x207c20d83d118320e340908d6100421c6c6a98c730406352427981c501950db6749836d1c1d112616285468887182cc4593432545110603980f107ce315a219cf7706c63e12217c2831e4510ae6168ad10af2158c6c54429ab923042095c12f024a3b2a075c12b01d501567ad814100a9107e423848e861f01cc411881f061d0fb68459035070645221f1d09d20860e0c8bf43d58baa208c40443bb8ae634e2146cddd07760a3484743d18a8631f442c81e2879f148c91343cd817a5502187c509215a0c3c8ca43cbaeda16820a4ca4302923ba21ddc2931bb90e168ed90cd0706418a1b5d8b706834e4c06e42f585ea4364853836f20350bd617a918f06d6419218dd183216a0db48d6430f8706413217ac36d0706412213dd61b0af209ea004c2eb00121652175c2eb162215ec63e42eb8af215dc589400985d60bd421780091a8d0bd616984a916250bae63e8d45085e0b4a16bc5d125890a1601081fb0b4d068e3ac85770ad6068c14242d385a6353c2b78b1085a7160c2b58b0c84e3133c0368566847b1834407420384e20a14101856104790a16372856b1a8109c663e86e51a8d09766378c6b0ad631c211ecc7b01e2353a101cc7901e23512096cc63176204b4639419781e2042603f825c81e301b41038109188e03c40cb92f1108e0f220cbc06d040e042462380db0791042610397e301e206740368073084a18443ed83cb04062f4c1f181970caa110c8c898bf18fa0cd4084899d04e24e84b2f8e5b0dcd065e0368207040603c4bf18c49086601b40398bd307c6065c0ce87db0796184411e8be5087e469c0398425045e206c8588e17133908f6039806d17a60f8c30882cd063608f2101c20701e25f8c0ce806d040662145694197908e208c6fe41098fb618440ce84250caa110cbe383cd0d760a14084962d032e582a142c4432f8e109400c8677250109c60ce87db079a18444ce810929fe3d04b1340f181e2081c1304241a3c2400a110c17d004d07e604b861100c7163403140f1840e03c20c9c603265503c60c9806d03f203c49968c4718fa150c1e440f181e208820fcc19301e201b4c828c48832701cc1e883a903ba01b40c9845307fe2f9418a820315a65f8c0fc885d0482627c9aa8bd284836214411931683f301b41018ad303ba109400c8c47053e0bd2078c0f103ba0ea44158453032701cc1e8842b08522f92083c481219503c63e9882b00e60f440ca842b00da106cb0c9453188e041c08b82d7065e11cc47c88e7250a0eec0c98835048230dc38f810301e1041e03684250032218c8d2827301de30fc61b8c2309961c6423a40f1861a100418840ef8c1a1bb42cb922b0e2a1c3c35f4073884a099c039810701de00840784107884a077417940f589e62a12039c1f903ba01cc212806d17fa6124169885301e901ce0fc842504e20b4c3e7807300da106c10d8ac5020e13641f6939308f5041e0fc8219084a041c0cc806d04362b1413882d30f9e01cc42c841b033e2fd48f598b7084e24e423d427183f2109410c925f020d01ce212807324e207e610380ee81eb03bc07a81f884271124985847c83f300840788021084a106c5f6984905a61f4c10c842d167e086c56298d7316e4cfc5e2847b17ea3a3c81540f5a4e203ba078c42517dd03be21287a918b903ae6f98f5b023e3eba069c0f516862fbc1ea8c00815b19fc1544069a71617ba01bc71f0e421f2c6a74025804a01b40758719022e03c43248069023a141419782eb277203bca8c91251f6a39cc8b98037015a5b1c06985152eb25394411888722ee410c8bf955d070903be03482eb01d603c403bd4e500920e72012c0eb00ee3054012807701d630540fc80f10c9201a4138407781d61c6408b80f100d214140108c1b05d603bc30e81cb089e4ee4ab98c1104da15aca8c975929ca003c02182130b8a1d8403b83b1031e12f42c982851fb9084e0e58823082e105422095c281df03ac17580f100d21c6411293b92ae654640108bef022e4a7c0778c11042615ac60c98d72b7e03f40c48f7120ce40d42c982bb0df21dd2175c0f10c9201a4212827190520e4428542138bfe306c08b80ef182220bc2b589a3134a24ac4aa869f0c96304c30b86232d963032075c719022e03ac010827081d71c646cf81170c9201a416b8c1501d64c942368cfa81d71c6408b82d7084a33ec6b18c151b3e03c432481cb05d655cc227876131ae353c0b881890e4203ac1a08753042503ae0e5865701fe1114b77830f01d6178c90440f1a72603c2138c27114d90b5e0368851189108de6eb82c71ce507ce0e597e081e31924034871919de072cb63844f0ea603c441484d729fa5a0c944800d022e53949928d9f1d7e37ec6eb81d9083d03c667784010a6d01a640f806880ef1d8460a8c11181a03bcad8869e80d3089411b800f009a1c64432868d05ae0144024929f108e045c078806d00d2133c5c78d631a72353c39081f319460cac03b41f380da08cc012c02519f503c638c8237022e0b5c028875500924a7c423856701e21d8460a8c1b1822303434f83b1129a039449292851b2a4bec60040f18b7a211c38c823700a2012494f875505ae013408b86f9044a003c432868d065e0f3c0f9821901e22d12346c6110d19197e5f886c9178907ce0288049253e1c6408b98d70ace07cc3ba43cf8e32) (q (ReplayFast.packedGroup 6 0xaec8a7836122b51b9e26686e71f89160e2bb858315991bd688e82bb058e44d2373c4cd14560d847dc46bd8d7a3e22372d11d05723e622b3cf9d0ace3f3a35ecf8b05723e322a3c54705723f3c3af8fd08a8f3e7c3af8f9c886710cc2a38f788d1b313c0108da28d1737241618dc08cfb458c16490968cef0b0c7bf42cfa26e0b3c8b146758cea30742bf8acc8ceb15e42b88aca8cbf492484287672b3516e625482c30b71192e71082c31ce50af632582bd0c6606ac2dcc5b91dd9192e325865f03564fa232fd41f056e3c32325d01703563bca15ec2c3057a409a319d0110572403a0d6c1ad0c6663620d6c1ad31b118ce74682b9207206c477041ad9d1a06ac0d682b91e31180e72b82b91ce9048609087948307060cb854295852a643a2fcc81d247225fc38e45c9866e0dd425b45bd86b60da447a83748adf44c484690b8821b16f4086856f186d140e08086750a050bfe97982ff101d16f60868ad280df178c2ef85ab00dd16c606f980d01b1162e34e98de8897112c7ef8fc30fda3f82225c44b0fd645e22bdc6cb1e45153e2a782c705821bd43f891168a9f153c7d382b91f25153e2a787f10acf0ae47d8454f9f3a1fc47d1443d887a473c8ce87eb233d14de0e48bee80ef01dc9244533807e011c0db4525a5120034a724045972e1bb42c5860d24ee011487787193059145e41487af0f761a0439988e289b3008467d44b783920c161828bee892f157c9cc447da49252941ce447990a6172221bd3b127ba3a62109c59724f107260368bf908f201b45fc847d039601b49388bed04262ffc3e981c909b22fe421b96a9267e2f6c5fa985f0e322fca109c06d04262fe221bc06d0a6d0726036852500da2fe40368533158a07242bb857d0ad62fcc5f892c717e90726036885b033214cc562928d316e2f6c19180190a9e2fd428b8101092e253c4a981eb27162fc436989770c5218c431985ef086e072438f8bf30ab24c9c25b81670d7a4ec45fb454f80da14cc562885b033262dc5ed832326761c945f8843712e225ec49289552cc2185c96444378eb21ddc21b98850cbd150e42e944526561e743a085ec8a2f0664036849717f2145c5f8453380da14ca29bcac50a67086c5fc4525967e08645fc4517a9160064036821b09f22b145f981010b1213dc0f5938b2a3a36f4013446588ca0b2a245c67d0915142e20986fa893301b4b1d40ef90c603ba009c22900250416223810488a7211c42043af84520eba21fc22708a5104e24c801886af10fcc178413292e0d5c2df450984561e4c2df407b8c3201ea1c4c0bb07110bfe2f382fe803b16ac00e4507a5865bd216ac84905a9132e05384e90dc6069a264cd3500da307a254d41f1dd911ee23d8f1e883f34f40368c2684475d647b9406f80de009a095c6b50445048e0918fa71fe204948ab4055976231cc07384c918b9000e02a8003083e04aa245c5f12c6504ae0958ed487df122c59c40eb80da1fda02cc05510da04ac02c8ed480ab03ac02a4135826a0fba242c2c321a111ee1618ef488d70b0c867445980422f22229c0b100ce009a224c343082d110681782bb1ed5107e02c8df30005102660c83fb9ac2047c45d43f39b5e36b431a43c59cca3ff21dbce6b1cda18d21d7c70d19de1744ae8433b865e0cc409040599be6016217ec17105b72d2c6ab428f8f7e0cda102c4531a11080e3a480de836b346c0108c0082432c440108ac8814b01b41f383e516a10206c77841b202a0d6c0c489cb24e202a4069864d083e487a02bc08100ae0d6cb5b80a880af020402b8449215640540b398ef0a9e0d6c00c80a5064a1024383881f104e57c420081ff0a3603049d287ed02421e541399314814b332c235901531de0d6c1e28a5f012a515405283eb076d02066658057089240542a798ef06b60a3c2358203040a138c0da804100320f1404b80810686209c2fc8d0931aa133a101c54f31de0c94204881f104e080c405428fa02a63bc1ad8189103e487a052ccbb08821fb4052413586b60fec1f9411f9ac2008460c40578892047c2718eef21564054c778ccb026a015c1e08141051e141429590a50d1600c42618485121a2204472405789c63bbc6658141051e63bc192815131ce4a1c83790a905b6015cafa84010eca257c85188d308b20cea09ac3af0892047c2718eef1996050414790ab202a63bc1ad8019078a10cc19287070e3204d4852971f05fa207c59387ed03fd04d6283813505562ba21d7c449023e138c7778ccb02820eba1e2d40101be38f446a92a106120ef21d7cccb31de207c0ff876d12c5047e2248eef075e3f9c1ad98ef0a9e40541028433023e0f1423d8f911dde332c147870709521c74baa97ee89531e243c382ab101641f4578447b86b663bc2a79015040a0c9420483ce878b0d6cc77854f202a08141d7814c840b00641e282050782149428b86a302be18d21e2d40101be38f446a852107790ebe23d84491dde332c14784a90a9e63bc21998e7081241bc1518401079e428c1e283af192a03445e344a9864a11ee76f8527130911ce010887488930d7c1bc854f31de112476f8ccb056e44a46f693ba88a7191ca50444986be0de4224914e86c70d8c1bc835f1d050d8e70f83631c1510ce2a3843284071a441ad80190a662d8c91c86890c3e16fc406948f0d6a5d342d841219b3e) (ReplayFast.packedGroup 6 0x1ec10f84cd05c2355c0b881cb084a053c6b18037004a113c6a784a302fa13c428a851d0a7224944b881dd18ee635c0c482f520363db420282bf20610776364832b0ee505f603d80cb043e00940368d63006e13343ac87130d521c6c34481cb00e6192432b88472d8e069c1ea821d0dba386c1178c76829f01b4065807b043e1d64266814f02fa133c126859482fb1aa4423824a829f156c03d80cb043e1d6403684cd108e12342b982eb0ac234e46a792a709fa262c38e40cb80f601b4010827e80f707ec03d81c500da133442386a91aae18243de8647256e059c0a78d4f1aea34b467d9579019612343898562829f01b40a781f5171d053e32984cd0eb201b403d8d572b7e4adc02786a9108e05f40a79311095e07a40fb812113f216346e283a50cf2009c384819b0e8a1cd20a7c84700da01ec6ab84cd0c8e56fc95b804f0b4a1aa40ee814f0b9a1e520a7c6472b7e1ef4c5e844280f7071403684cd03ea15e424681fb171e01ec3cc87bf19f605c414e8d4f029e34e425293b0829f194c0368cfb02e212bc0a7819d0fb64a3cc2c82e7106d053e03686410b5a1a54130814f03ee228c09086d3012e16dc23f844c853b07ec03684cd00f61efc67d81710af212340e280cb8ac213cc21180ca80f701b40fa81fb171e01ec2fb8d390af212343208d630b8e077403680d1053a353c75b8794829f07741d3879501ca053a14ec4f30e4215844bc93ae829f025c2c695ef089a012c0a7407b80da07ec6b1884703ea2e3c2668dfd04c21f4c0ca86950c2215e424686410b46071432881dd0a7e24c449b88a1127a247c1d384a10f2a03940688e991a72025c03d829c8a7f01b40fa81fb171e15e424684cd108e01b46b18dfd04c21f4c0ca86110c82168c0e2865101a218bc67d8171276216cc4f281f71a7211fc44a889b024224f448f8097094201ec518853f0b1a353a317c06d0c8216b49a493170c4a059c2d981f70d724bac0904625a496599419b457983f613342bc87bf00da16be67d882308d915e629781fb00da07d45c78847099a109400c87130e36158e344948e8a5f192442388288497092c306880d0faa173a246c06d091a11d2275c22b0022008c1d144cd8eb2367a25cd7b30c69127633e8fae88c312e46a885811a691166420883f0e061742210c8290d022192137c29704de5fd432d43db8dea1b92185c42107b50c06180830b096d0926576824915250f6e56480cd181d0b5e0c38b16856308a415882d68767176c2f584e7270d09262b185790492363c4268d9084f72a4c2bc857504f635e44268d7a872f19c4b19415982b25a421b7d18b0afe23b21a4d12b206a0dbc8a4434588b2328a180c301208908b678d822d22a50cd62668907058e0b24702430d98e207d410b4235956608d455a81fb157508d655d802115650766344854a830f0484036885315a504be23684b6810f021c013410b969658a416d403380da60fc063402d805a1094085402d806604bc2ef85d509da00b42d294390a5e488a097c02d0b4a147ca1c410ba77200b2019c02d244600cc36f83b280671694003849f0c5d00b6016858b0bc217540c380330bbe1394275842503b218bc003810b046a0a6c09783b283b3177c2ea803309d612742724033805a162c0c3838f084a042c31886f12b52105a016c187005a0e442128631082e00cc01686a10216177c2f085d507665994b3184e5053604be4be86c08067042c2ef85d509d6139c019803b8f0e56a2019c631030e00b41c88425082d00b601d802d0066001c7388187084a0ae4755403b805a042c25e812f1bde398c442803b121a220406f9673023a18941368099028e36b4b118dde825f00b40198007030e109409782b91d3504be0168187084a12f431885e303b237d4418888500762434440812f0c4a052c0a3970119d904be0c38425044a16942ef85d515a20c342738e9f276604bc6f1430d8b4a2b440198049030e109408584bd0bc6505c196831706521a74b39897d1bc6334c1a297bf061a0e5c6da41d9805a00cc15c80068067042cb6c402d830e109408585df0baa00b427584e70f0e56a4345402d830e12f40ec80330a820cd40168dd48067169460985af006600b42308dcc80671694609835b1b9239c46f78e63110a00cc481890910e622447b481791cb20d2472d83db180916be21286aa83b3061c21281d9066a010c34e85a50bc650d4bdf823a866b15040168dbf0b5e374a0c3cf0b030d07666fc8dd503b23aaa0c3c5d50bbe13ac0c3810b0dce17542ef84eb030e042c95c862f0de256a4003431f94660cd418f8bdc8dcf4ae437886f3044a178410e95a9103e20f46cf853a830f042c2ef85d52482529434b88ab09d5042e08582250b52177c2ea94e52ae6010c27587130c0d042e31285910b26177c2ea81870dce1a7408584eb2cc614be04d852e8217109434e862f000e0ecc38386df0db62e84bf78def1cbe37240ec8deb0216219473946e78a4e18920c3c6250a4e061c00384250c5d061e2d5804d0b4a061c2ef85d50b160ecc04d86df09d51a2e003862f8c5e373c15c8dc88c5f0b0415d8e5e8c4b177c2ea84e72cca1392297c6310c5e178c31280dd1396164c94681eb01f214ba29ac6310bc61e5406e81eb1cfe5c040589400899b1a2c48341bb83760b0415d916486c3133472885350dce))))) (q (q (q (ReplayFast.packedGroup 6 0x63e0788823031d03c60c6881f00e61094a8c882301e215341e040f1836e1094a8c830f07fe09f441188272cba0634889813700e60a640cb80f10f46092c5df41b7884a546441180d300e6207c1f690e3056e0f8a0d8c66527a106360c688230c921094a8c81b0831b06dc1234185830a0ef40c641b7903e04dc0df84252eb206da0dfc637004906de0d08cc8831f034c40f818f00e506c629582e0826f06fc123881f034204dc0df81b703623b4a0dbc1370342207c0ff81b185be01340db823503625cfa0ffc1a101a6207c78b82bb1e4d04de0d0881f03fe04dc0988f2683ff06fc0d0881f1da604f47da41bf81be03740d08425037e38949dc922106f206da0dfc0df1c7e03740d0881f00e6109410194012ae202dc059860b0c8a51c40df85e9308a208c0ff420381ba06dc0d0c2f5103e01cc17e82f50342080c0a2803f06be208c413809706120b82101c1a10682116c101434185ea207c03982fd904638aa101c42504050bd60d084252a3106860d0824685c3207c0398e2b05ea07fa123c0d3103e091a16fc42529c9063e1a484d30576124a099ca49031e04cc29e42ad83ee01b45e342a594e2036c17e41c184423062069c82301a6109429281c102eb0d044e5416f95da034453840d382de034c0ba87150802207c2128d9f08a6260434882df054a295a0bac401084a006440f82ad1b3e114c3858174855b207c200840500e6405421280190e321a148c48aed14e20344219427d903e54ec061416f903e01cc20281fe81a7207c06184012a75030e227842500320b84227805700e6109420d818901a60b440b788ad04fa00846b180c3055a03749388341033e1ab466a8d4f20461c9c5cf98a320a50ab606982d1103e136a13ec07300ae05bc45680d305a2113c1218c1504fa1c640fa82ad181a15c407a819f18210ab640f8823259509f602b80dc82df01cc02b80d304fa0f94036824302de10940c48471207109f60368b4d10a62d4a121c27d187d034e12184250836113c24780570312207c15680d320ad0ab6938844e8487109420d844f091e015c03988ad048649c4212841b089e123c02b8b4d0e023ecc03982ad27262cf49a28117033e1c641d58b468487090c03940c380da030c0888b8f108e0b441f4814f09b7208ca28424d804201b417981fb049a31ca18fc31f179113368b1875d22cd12962ed947689471484025955e8943455c15c912e891b11440369484890f58cc2df444f9396015e411805685a300dc08b42a19836300421c8bb083eb0b446074057903e184402b8dfd291e202c3ea9385084a479c26d807303fe1f649848019006e1a0408b4057903e015c411969280af113c7a1844f0faa10943ed91e70bce207c03d801900e6025404d882328a2202c15085cf03ea168402b444f903e1844411880c889b211ca9d44298e263eac3df8686882b1ed43e385be81f302c4a3d80f9004d0b0688f82c11f5d016e198805a87d7159c9a6936c87ab151c15d875f058e44ea0ddc1bb0acd0eee299862d28f660c21bdc0bf001a18d41dd802d0b3e0dea1e1c00710620ae42a043bb8a32147c4469089005a513a1bdc0b527e10de646a83bd1c790dde1bb837b06f240421bbc3772081062e0c5923f029905060a08ee502763b1a0a0c14102663db21d6c5df0b521caa1d5c3ab036a2f742148c1a875708643808b3d16925724156438f9e5e56e47784069833203fc946806902990db60108c1286c715dc1dd40f181ce03c4c134299a4e2109400c83ff0e6e0d64a908299016e140a1afc4250032272ca3a88d509f50d1624c8baa86371e5498580dc85eb10942e5988b11e9090e0b7824285d72d0c0108b8e85cf16943fe41e9868a1ab401081e88443305c42a8c14830306041104161884a058416bc3ff05a75ba441f42bf890e2e3a14ecc7d08e6305a02bc12900ae0d7c2714289a1660ac213fc21f0aee169a13bc6f33079095ea8b89ca842b0d8c10a424d87d6095a125c06d07f5090e10c8c3e842b0db473c41f7829e2f241a2856c83eb01cc2d08129063507a6600824317b9004e21281cb088a03a40098414821b043403682d283bb0eac41e417d84360a220aec0fb0f29032e42a8874806f0eb4065884f006e306a00bc0170b560574bbc414f994601b45e940cb982a00de01b80cb00da13343df85ae80f7184413b403780da032c42387590d5201ec10f84cd05c2355c01b848d01a2190c0a7817d2b3e11b467d94a703ba248474c850f1a7213cc6a792a701be0cec640819903d24d24312952318ee1a441e1838f2cd6174a0eec0cb00da1d6403d821f02fa13344238fab006e053c3548d6312f6077463b832b1016072c3ac86c30d221dcc38e87232962111466a41dd83961a1c40594b10d86111466a83190e461dca0bec06d0196211c3ac86a900f6087c26682e11aae00dc24680d1029e106c0398171086e34e40be88c7042a501c63b417d81a2190c44e8921293255ba01bc14f00f6032c10f86570d5201b46b18759099a211c324852f084a01cc01b8d390c1a072c38d87130d12202436d86f30b9e069c63b95730b52145427b822f1a9e483439090d6806f14bc0398425029e01ec065821f0cae1aa403684cd108e072c1708d570e361c4c0b88689006e0b5c064880d0baa18444bf83cf03123db201bc52f00e601b406587590d52) (q (ReplayFast.packedGroup 6 0x3c9248e4900de04ac3c380370d9e0a9a01bc00f025601bc7249249016a1c1c25b803724ba102c11493df31ce093c129811f0a1202a41c2411f8cce047a054c00f096e52bc2df90e501be127c054939308461074150412b801e01bc7249249016a1c1c25b803724ba4f7caa9812b1e4a1e2c0c785c88257003c9ef9553096e00dc92487071c9201bc0958509001e392492484b700de02d4116d25d06e904ae85b8488806f003c01b406f801e1c4438b8e4924924f7c734825f0a3a149c2968229048e01bcaa981a7039a04ac0078229016a09440138047060104ae037812b054501be007812b1c924924734825f048e01bc10a412b801e392429685270a3a4f7c38b8711001e392492482291cd2097cb5380b5045a04ac0d3931f039a17bc366412b8e7248ac0958244848f103c4bf422daaa6069c0e6867f263d03669c9856880df003c72492490a3a0c1c29685270a564f7c38b8711257a091c0078307249208a472480b500de073411683b501b101be00782cd249208a472480b50a0a1d642c381a709961ce4095806f04fa09d48e590c91e7a47148e9805d221909f68b98f27213a45dc87a805d22f909d61618efb219a438486d907908aa0dbc73e425f801e192c26b406f84525a9c17d806e848f035c29a96a7063508b600792491c9202d40aa80d8842f32348bb4215801e12dcab98037a56a00dcb9d4211837e08160ff84c31e2e0ae47934203837e07fc260917b057245120ffd173057245020dfd1770572450a0dbc00f045906be0078ae68343003c61e4087852e021a0cbc00f0595063e3498508831b31f40ae8c17040e08641ec821682bb01b42398c7c8107003c0414137a4d204da0a4c00f088e60bc1c64137801e020c0fe412f801e04bcabf4041a7c2054a01bc00f29fa00dc7b983351b8613fc34c8819104208fc724838d0102010209ac41d096d04be007849d05860b1c7c04041801e04d402094fd006e3dcc38386990e3a370c4108335047e0abc40c8e49026e550431a81cb0f2a05340ab8949139612ec2ad878702920a9c0bf812f179104de09b87950b1e0ce209bc00f03e611140878393041104d600794fd006e3dcc38386990e3a0cd46e18821103213fc11f838d1c9204d409b84b530521e540f984450026043c1044137801e53f401b8f730e0e1a6438e8dc310420cd411f84ff103239241c681350e720abcaa0899b0c6a057c1a181cb04be05741884135801e19c42f68466806f003ca7e8699008e04d4410803716f61c7409b87071c06537201bd4fd006e0584a00416f801e380c37b925882c3003c05a80b31c061bdc4bf4037903204d4a7e869902de08a4b41838d001e045c0b796830452035429381610b56057c4bf80371cd105860238161076a17bc0aa416f801e0354293852b1c061bdc842924912fe057c0b0804705a205bcb4b82ec82df0f440b782750d5105be013863b073e133a0b0c8dd2dae602a09ac13502c2149c7204161801e04d411494fd20fe421440c924908ca416209ac1610e1e1a6409a85bf0f6e003c34c813529fa380c09b8719040905860238a46826f003c2d486f704521c1c2df4135801e2064a7e86990ce6208409a813702c21bdc17385172d0505860078137026a12dc38c8673103253f40b083fd0f161b5c36a82050ca638547348aed059610742284161801e1c6439c96831c06081209bc7191042011ca7e86990efe1e1c09b800f24ba02d4ba94137801e19cc33685e10b561bdc1d680b504be5a0a09ac7191042011ca7e8a47001e0c1c37b8d0881e3003c323908925e60c1c7278e0281a717841d640c38e32012407080b32a320c1c06f96730e2a00b47c795a11db102a600782cb0f121dfc3c3814b014747148b5900b035e474c0b98f3c80e75a0c177401f8976003e07880a305a2109400f975910465394007951901a6207c03982d706c1028e00f84250032207c34e80a901461a12054c0c3084a007c9dc97591046171438c957301e22bb4085816102de04dc5498f8f064212040548134826f109400f93b92eb2208c2e280f102161c645769519019a04dc51f416f82c2109400f93b92eb2208c2e280f102161c64a8c80731ac21e8c054816f1edd058606d80f0826f1c640788aed019a109400f93b92eb2208c2e2951900e60cb416d8a71015208441f88f6e826b109400f93b92eb2546406984412079047e8898358815303c403980c3054902966ab8d4d0abe30b2051c42500320ffc14f4057851a0e3a014c377211e0b942b7401f81e2034c40f80730052015c051890f0a1a208c192801f02c21fb406d83fb14e1028e41180a32226037c014805701e2109441380a505a21c5405485d70bca5944ab88443012e2a046d38d108153209c0518029078214ccb7f94dc814b207c03984250caa0f0484f82d32029028e07884250032207c05187190e36116416840a387fe100c41180d300e60c9410a855112fd020638c82d0805302040698073084a208c0518047005223d4957947508320854c4940a3904e208c0408073202a272c06e8657003a0a62040c0d3121e03c440f8073084a143441188270312020400f921f07fe0584aa687ed015204d405282bf1f2e578c6b4811f014610ec50c40f1884a03c409b9759048d04de09b818d01e2063c20381a101a6207c29d8dd902ae0534af885450799) (ReplayFast.packedGroup 6 0x52416880cb108e07440e087d70c1a10dc16881d1038211342138c17181e2f740a4871f0196211c60898690fae2ec40768255125e272c4689229300a30041058bc883a3008443a82d102920744110845b819618343eb8847086f116c3a087470f7e526cadb864f08dd08860fd81d102920b4406588472cea08843df8d0708dd08860108197084631720e8c0630811052603182d1108e510c20440638442018c42a815c80c70b444238637032e08840e88d4518fa29bc16880cb108e31bc4e587950c1e025ca388d1b032a052466a8435281a018c6a741498292574434d86911b55032e00f8039086e070401080cb0072007c20444378072007c0cb88470382117c00f8d571a8a00e40e08c7d032e034469c8d4503aa10da22fd6d7084633ea01cc2d12d4a0b44b3682d1288a211c308845b0f3a5114c7c8038850b0a14607445b8032150a0ecc61f03b10cce30f83330d12122a007c00f0999027e007809e87ab003c1ea41bb801e06ea1e1c00f078510a60078428835b003c0d64459801e1af222ac00f0d15114e007874287d7003c1f5444f801e12a2224c00f0b710cd60078334859f003c16742bd801e0af2137c00f04dd0f6e00783da888f003c25c4421801e1082220c00f1b8d0116007804486af003c1ab443d801e16f221dc00f27bd088e00782228867003c2244425801e11f203bc00f00ed106e007874c8833003c26b4417801e1bda208c00f2239102e00784f4880f003c23341f3801e07ca202c00f09fd001600780048807003c2364401801e2ab2088c00f02210ffe007845e87f7003c21e4001801e00021f8c00f2b3d0fb6007890687d3003c59443e5801e1cb21f1c00f0ff10f7e00796ba87b3003cad7439d801e0e721e6c00f13850f060078e48877b003c87243bb801e372a1d5c00f1ad90da600783688727003c33d438f801e4be21c6c00f305d0e16007968086f3003c2314377801e370a1bac00f1c290dc60078e0286df003c7344367801e3e0a1b0c00f2b350d7e0078dd086b3003c7524353801e3a8a1a4c00f21850d0600788288677003c74e4339801e3f2a192c00f23890c8600791348637003c8b04311801e46f2187c00f1d350c360078ea68603003c8b342fd801e3aa217cc00f21910bd600790be85e7003c77942ed801e42ba172c00f20750b860078e5e85bf003c73042db801e3a7a16bc00f1b690b4e0078db68597003c8e342a5801e459214fc00f23390a660079168851b003c875427d801e424213ac00f22c5099e0078fcc84cb003c7674259801e3cda129c00f1f5109460078f1a849f003c20b423d801e446210bc00f1e19078e007915282e7003c7ea416f801e472a0b0c00f1e79048e3f781228273003c3018eb48113003c32485cf0f6e20a2040c00f0c92020401a87bf1052020401a87bf04ca003c7b98081006a1efc209800f010200d404485270e32217408b87bf066e011c0b08027073e09c484240898e261c6c344852b2b7e149c3df83070c9208f436d83370b9e602c02385a923d218ea01ac71b0e320204044816f103200d410a85270a56035c06a817302724a842748097010a13ac0134139801e020438c871b02de206410a81730112149c4238139210a01e610b86a3073e09c426781e300da01e20b9c3070b5605cc2fc4217897e01bc354807f0afa031a09cc527045a085c09c87ca838f16ac0e385f8845b003c842421784e206320c7cd39004230320c2c2270e361c4c32492a9266a16fc12c8026806b003c0b7881901121c6404083071ee61bdc116816112fe104c0b986a3006a1bf4bcb867f082100d640c80d7082605cc29592a1030a602c01a4173860e057c0b94185860e18ec0bd8173803a0d4a0b7c00f0e32020432492491b3e20a43db817324de173c25f816f00dd05ce00780811ee61c649248d9f0c9220a43db852b045a4214044871b0e26197c25f85d1107a18041e88c7d0382133c01097e7061905be42a86a88113085438c817310320204324800f0a4e0c1c37b908502de05843ca85b1263e003c06e818d033202244fa833b0dfa1654254959b00da131c1ef41738f2a003c38c81731b3e4922040c18f0102063c0c28719022d061600782451ee6003c10b80d70eb212dc38d88190a56380c37b81850bf109160079248845b003c2938f72842f192410a80dd07761e5210ac00f1ee5063e00787190c923dcc37b87130e36063c10a8819096e003c06b852b0caa25fc0c2c217030a0dd210bc00f003a057c1b34215801e3dcc06b80190ba2149c37b9249107a0b2c2e681490ea249bc32f84b708da107460b418f8f2a05ce007984c82130424096412b85e6099a08fd517044e10fc27740d9801e0dd2069c53703921362037c52914f100f6007803d1c9201bc92490b702ee037c01b80d927bd02a606986348147003c10b91ca807b003c01b8e4924921c1c11480b500de00f434886b5023e16fc25b82150f2608b201ec00f2492639c01b82f91c9201bc3c586cf015200f405140a98612165c251403d801e01bc7249249006e0be43c586cf31ce1d640b991732e0e42748be8f270d1e00f4adc86a722ba13141b89526806f003c72492490e0e08a405a93df00de00dc0548253023e1a6409541738586434c77d90df21c205cc7f5412b816a037c07080892d85047e2df925d0f2102a685b82a2806f))) (q (ReplayFast.packedGroup 6 0x1b8c315946509ce0ef4a7a4109832e106425b81110c1e025c00080af019e165c073816f0212157c0ce87e3270631aa088c505006617f427c8951128603bc0458a8d0c9a318c3cc9479005503be07780e6815b065c088925f18de0f2401580cf0c9a00046ab80ef012e00ca00ec01d09d200ca015c02b02fa10240368a550436081c10c8ad7177e4cfc5a8402b881202b401541078aca531a015c149081201b40838bbf0a62020c0154107881201b45df818914aa041c204418994aa0524204806d17d200cc04185650bfa1a3406d843103125b2c30e86171c0d0626492892b129a268cada86192b9905f661d806d1aa5041e083817c830b211cb6b840682d35c4caac414f8ce20d020a4c24b18320dac0b440ad80da02b208ac40b0f12027a075c4510195031e35c848106d902be42f96d700320e4a019c033030a01b46148513040e052406340338066053c0c2806d015e3094075841f003e144c93881cb316e0664c188c0317be039410d81151596621407e414f829e0612019c033030b144c0c78b7881d701b4289821b1596144c103814f00da031c07589ed0a92515499f8c2101ca0ec4264414f829e144a075c06d01d63092057c0eb00da144c20f8719183a02bc37086fe815f218c03680cf000a30a45ef84790992086c0578207033e031a075c513040e144c06380eb029301b410c925f168903ae3f4806d0a2603ac10d8aca81d7144c20f80eb02924cfc0a7c06d0dfd03ae289841f0bfe007c03684c90292053c3e78719183a11e4b9c8bdf129a62dca6f81f311ce5bbc0758c03067a064421683b8829f01b46144149803e0f24063410780da311c10c820716a24cec5df40fd8ad2041c24a81f700da03f45ec814f0cae086c10c8ac11676052417482ad030a320c2dd89a31256072ca2a933f01ca2f3c6ce83b109e242245e8414983ee01b45eb8149030a2f520a4c149134625dc0a781f700da086459d819904362b04083849501fa2f64391832307f24bac5e5418583ee01b40a780fd17b2041c24a8185179e11e438c8bcc830b07dc036814f04362b0410c8b3b09561a0a0a4c1f700da03f45ec87cf029e086c5608107092a10c454a9625135220d45ea85fb179d041e1b5856881fb15a40fb806d029e497c2cd40ef897a14142409763064901a63c28787029100de66a802117b900761168361098e112404f40058e320614002801d032e0f0200ec4b7083a0614002801d006e1e1c3768c0f181a30542b8812e803b108c25b4005803a061425b806901de108c002819705f20a0c22940ef80da07da034c01d030a033c0348a95007901a603484b7083a0c9c0024069806e1bb4c4686c3003a061425b80191792303c60680df045e00f40cb91a518265284240901904e60e041a54037803a061406784b7003200f40cb8403083a2a548d28719045e00dc07e81890c66407480882c705263d7c85b8edc806f00640c2803d032e1c3c38a8689096e100c20e91a51826033c00e8a95045e1c6430886bf10121ce43cc878b0ab600dc034830b1c720482034c4b7030a00f40cb8403083a1c6400c91a518261c3c38a86110d7e1ce434488090f321e2c2ad8037042a0cd41bb88212696033c00e8a95045e303c03482130b1e5d8c1508c0d1336041a01bcc0f018a037c84082131819007601b81970dde061425b8019083a108c8d282410e320b8c07e8189003a0b0c1638633203a3d7c06f90b7093e03bc76e8a51203100768088df106ca0dfc164903720820f3400e95c2806f00dc0c2c0192ae61bbc17180dd13965bbc07f844503e608245cd4149864a0584261816e80d71c3c03540cf819e587c3bd944a819f63cc30889ca8197303c0108474815b081c623406fa85e15dc2be8b708073133c138806d184a30e42b28c7c8047004401188190739008e008806f0d42008c11c83912cc653f401c84e080df20641e04035a88e272a011c819004608cc18394fd00220e743838649006a01ec037851a80f708dc20c406f880a004c1578087139500d6008839d0e0e0c1c00082370a36004c66440238022008c01a86451c9e033c29280638bba264201ac01129fa008c29294fb1032101402180350f2600e60f98cc8806b1a843e685cf00f605d2011c81900ed004642380110072367c324871b06821c4c01185d1107a00d4031808100de5b5cc4d84151e165dea037c0390022018c0408d9f108e19241a08f0f019601bc01a8197039a0f4420481370a9e192432a933500460124a8c9673030a02b2065c063049d01be008803900c602044238649068216943188f0f049d018e42380391b3e004438d87130046174441f8649075e07743ab9683066a211c01c80111b3e1c4c38d80230ba2077415a800d107a192441f840d03660d041d7875705ce178c2ea96830caa18dc1cd823b06f661844e540358072211c6cf80110e361c4c01185d1107e192432a926f0b9e16a401a83af2d4d00d642380390022367c3898649068249bc011867101025394005871b0a12070c12786a5026d008e11282290069004600f884705a2018c00880231ac2511422d8063004635841688d4518fa211c6a79869089a109c60a8c6f038a01bc66a940d032a48a468d406f908e63e2011c06308120b44423806300220524065860d0325004611580110046089400c806f2d2e1efcb6b83a28293) (q (ReplayFast.packedGroup 6 0x1b49e886e902fe5fd44fa80fd006619d48254169824201b40b48ad282d73ecc090410982423ecc090806d15a604240b4c20706d6038a084c10902c349c43ca4109826e0484036802b03920f9c6948167159e2b643e7818715a61c640b08acd006619d497e820f15a21e64323810882cf04dc090806d15b22b4c23c87191599058609b812100da2b4c0158ac7040e038c0cc81c915b2061c4d592e329165ef40b3818103e1049e10380e281df31ac0368bb6815f04ec0b080af004207ec38c8016815f1f8c09d81690066020c5d883c9108e1c64057883d1ec603bc609871f024e30420b4d2713036272a0b0c5ff0276020c4e58719002e03bc1e481fb18021f440ca816100661c64c074161815e304c2d189e7090205a4498901f0fd6077c0b04169815e304c2d189e725b205863108c10814b1cec38c80af014a4c6c25b871525521cbc7208404827731f408b8083053a01b44654125ab9e0584092813b1fed0586c86900c82bb113c22482f3056e085a096d1d709864762088cee9054e03f2068c15f3015026e04d80dc8197112c1fd82c72729031e9e489648157169401688928117065c205405580aa09e425b40558b2e1bb4306835b0032469438c870f0e2a1afc258913d09d9013e06580c70065005e07789cb0f2a087c5d88017284e013c02a884701fa022c01985fd09f225444a180ab18da182c323943f18c603440ae8863005651e43cc81098e2a110a068c6470c16013c423803309f225442b880d1078e00aa068c0330ae2044402740ab82e24f5a045c7951396005c02a80fd012a2ec4077804f108e509c30794cf18c6022c0ae827f015604b40688c6c81570254a238f43015503464238bb1043e18f401585ff07ae1f44ab29597253a253c3cc86c311ee63849cd847f092e31aa045d4cf0c1e025450694370b2e2a0409695e709664c9c0c08c6c802f2ec410f8795139603bc045810901fa005c0b4816b02c2165c04b860f0cb2157c63584af2bde139c0bf804b056603440b9416b8b82272a0b4c08b1762057413f81608213022c5d8821f0f2a272c07783472fea340c07395ef0bea0974084408b843e1e544e580ef006615c4045802b02d203f404a9447068e3d0c0b380e727ae00444258c7501ea3d8c635408b941a272c045865d0021022e4e585c301de087c0198571141a2ec43ca808b0cba05720b4c9cb0b8200cc01586cb04da03bc10f857117621e544e580e7035207bc635816901164f5c0ae81d303aa163c13382cb311a0c420b4c1a901ce00ac077821f006615c45d887950022065c425858f03aa31d493a97630e2a3d8c03883b323b9058610f89cb0b82039c2fa8bb1141a1e540778097021203f400b8149005605a4425801118ea058494d83fc82d3025c307947118c617d434f8951128658449a3815d0d8605820a4cf431921042631e97f51a0657bc0ae801118d655942798149129d005e5d8821f0c7a005c0b4802a8117039c34f895126be17d401981a927ae059ca2380fd0d92510426840559762087c3ca89cb01de509c02788470116063402a827f0212005c631803327464a3c36485fd09f201c40b3895127ae4d7c63684d108fe56fa045cbb1009e211c136863d10c6217c015824d04b61f3c0de8c6d0c8e022ca6c86c30d960584019408b941a157c2b88c6b0066371404b84910f024e7c1d24055976203bc4e58795009e063413f8054802f1e5400b89ca80ab0634423826d1762087c31e89cb0056093443286c7253a01540458c6282d3272c3ca80970c1e09b410f884728e2318c0b5980f031a09fcaef41618b2e4daa00bc161002e2ec20b0c09727460584084826082c3025c9d180210212318a088c63d0042211c068811101fa04241958c63254a067497580328223211c04a94471e86059c055803309f24f5c4a78c6d11ee5ea4adf410990ba005c084964301de042432183a910c606340b0885d108e005c08884270ed210e40be8c6b09e61c8419581690ee905f61c6884703f200cc36484f912a625dc4c9416186c615dc2b086a903f2353a088c7d301de04243218863031a211c08884f30e4220d44cf814991ee5562088c109002e044463581fb1a9d04463e980ef0212218c0c688470292006408841498fa6211c3df8413022307e401986c901a225cc4c941098752218c0c6885d108e005c07789e7182a306c5d882a10aee1f4c084894d12a607844bb8c1103f200cc3648992821315dc4f388472ace13e42e38033132e07e4608401781de635c17481b501fa044400c80d302120f4c431873d05d2635c0cc86570c2209a431f861b26764a44222801706c607a487e41118f7e104c330410985d2635c0cc80ef0c22013c084809726ae1374008836b063e07a422e90f48213305417481b50066020c60d81090022305c27c894d124a4a146ca85bb03d904260418c1b182a00cc2b8801905d2635c0cc8611234a00140cf9763182607a401b845d1822120488887270cd25f5cc3740ef850a3512027c4b70846013a056c6470f7a0d02027c6430a0a12dc0cb80ad004207ec084825b022200cc077860b029200acadf92b7009e52320a4c19709f225444a1894f11ee2534492857102de1f3c46180fd012a50fc000816118c6163c1eb8c6b253a131443b4111832e141400c860f012e00042cb816f0abe31ac3988dc5095e) (ReplayFast.packedGroup 6 0x3843e18120806301440348001001e00c41554035808e00d2018c06900022064028881d022a003c09d8031045205c429380c700fa57e416f83750eca0bf2063c2e105b608743b2830c80fb147406b87072d0608a4348824712fe5a9c2e6828926460c0a018c06900022064028881d022a003c09d815d082e0dc40408b7b1a120af40189797051e03640698cc8806309b40cb811d097a1bcc03e802b10f601fc4478031018e4d5c00b403180da0cbc018827c823f068c23a85610157353c0368c36814f20642e78351069901a608a8051032e01a40198597014e3ffc0558f8f024e36cc01e4115808a04fc82a8050819b0c1ca7240c98662160413a40c785d62d5a055c1271f1e59c2045c083004901460288215019a022cb20808b006601440af83eb022a02ac26280c6811702740288441019a03242cb82150d3a164c38e8455011648e4000881916f625f425e815f07d6047409d83d504a205f408f806701fe020c0c5826b1e7e219208fc11f030d057e066805108aa1104064878702be040c26f8001011648e40c08865013a020c0c3c215080a272c66491fd009a18520c0c0cd02be014410a87870192022c220810308aa48e400088190d3a1bcc400823b09aa027410a957303ca024c4e5415f819a1e1c02882150d3a115422080c9080a022c04e815f00022004403885d1e9a061c38e8599247204040c04187879e00940c0c34302db0134664415f819a032404e80e50f0e014410a869d08aa1104202808d2f2e046438e866f0d621acc1c381970002219442283cf03ce02e40b680330bba041e10a84050276272c664802b0be6057c026807f08ee087c07380ef02d618e4392810682db02e40f38f4d272e046a066c1570191031e13282bb042d02ae19c82bb0641022e40e800080a3032438380cd0116031c09381510d36639c9f080fb0e3a02ac0288111060e4ee2055c0ab07d90146202888d022201441a140c78116033438380c9080a031c0c085230a3e14542c98023006605b434e81892d8e063411f83cf081e0a244328689030d06361ac833b098a0b4a0c4c2d7061e13141a9416d81920604066816c830f152c4e5416d8a4605b20c0c0c90116031c06695a9103a05b607189490221031e000808b819a0324063813d0b2e022c0198197007a48c4034413d82a24a1c3c540c7819a03243c4812702a21c64c7380c682071a443c385930e39033604e80c902ae03249f080ff0d224a1c15882fb31ce1c1c2028787027600044328807019a0cac07e83330546499466440cd836e272c66480fd04de05b2064c045019204f4081804481930f941288265065a0cc406480cd181e305c045c51f0f0e1e242c8808b0065045612881150549040e0988252818f054434d83950efa4f840818819103a38bc06392310221031e3838405094a031c2df96330f2e1e6c11c840f06ee18d20bec2a5051a08f4180828104a505e63008558829b176c2f59770813b053404e417392920bdc04ec09d008905c63c283f682d72f941a28499040e2f720a1c07f01cd04fe0a1813e82d304844e5411f8c1e272a04fc0971395003eb39809f001e0f8c022815502d605a432b80fd0342089cb2c88071006200431f843d01a60cdc18e80470756047c2d283bf10cd05a604f800f07c601140aa816b1db605a4b3980fd0342596435a88072556272ca3897bd2df905ae007816a822b131418d400f822a037408a809f02d259cc0a580fd02760cac17082df02e2003c0d786bb2c7a58b4b7389ca82e31a4436685f882c74eec070881d028b0dc420b91e8822b03f404f81692ce606340a2814b012e00cc18481150d22360443486b30d6a481c2ab8038822b0cac08a412b9032104c2f781633082057c80a812a828b027ca2a8794813f59cc04f80fd14be03741f481a100ce57ec9d1965880630a6418d803105ca0f7c0d5838302f104fe13a813f04a1050e0a1813d04b1027e0b49673028a051c0b880330612027c95586b502f905c60a2967302e205cc0bec1a101f905ce0a2814709d2019cafd96592c4e05149d194df139505c60a29673009605ac07e81a100ce57ecb2c86b5087e28ec9d1825682d759cc1f480fc82d31e140b5816901f905aeb39827d054a03f414581e282d31e140b487852ce60d2414882ec82d303f41418287053d045613a82a509820c6a034c0690229059ea628032824f13a404f803282434e2c394410d982215ac60a4109898a00ca071c21506ee0cd411f40458f2a01141b58d28808b038c09b812100da26ac084813b234a1c64566886315b2061c5698479159e0114bb187a5062a45ca084c79501c604dc090806d15b22b4c08481c919562b4408682cd088a548407283b10401043609b812100da2b64071810903924a0c563842d0fa62b4c6558ad10bea18e43df94610396061c4d5833f29e2160c086857d31aa173c01982190bc21b6c2a58234821305ac09b81670241038e090806d15a6081c0718fb3026e048409381c9021204ec0b3c06d15b249c4c5b8ac71a5210749a241278056042409b88652dae2b440b5812100da2b4c31c813b15b21f3c2ff8127158e081c1ee80e303b60664c5b80331a52610c16a80fc824f04840368ad3294e049a084c121005604247d98137024201b456c81691a522b4c4d585c115a218e410380e302ce2b3c38c8199052e)))) (q (q (ReplayFast.packedGroup 6 0xde1128229010100be09a810d084633dc2b58cfa805319ac5bd94b9095e005c90894250e961a64bd1860d0841005e32386490052005c313881d104200bc02280df006e00cc02294390ab600441ce95a900761e2ca3996650de2162c099842a80770e749438124806f15fc2ba8474805f00a4410881d0c8e1924a1c8017002218a4313802f073a56a4002802b006e011c01d9665019500ee01980110d3a0e74ad4855b02a204f494393e10da21b64af080ff05f60d5c048803b024d011e01b80330c9200a440e802f0022189c00b869d073a56a432394390ab618a4ab9966309c2141c0a895e101fe0bec0488127264200ee23a85a7223610e40ad40378c9200a440e802f0022005c34e839d2b521c1c4108647287208942ad8f8f2ae6598c09e814d2c6618aa017c0290d3a208440e86470c9250e400b80110c4e0124b6c8985005e0014061802b0066156c01b966504060fea01bc205000100be2ad813b284a155408f4029802e156c0088649103a00f41e0843b048a037c85b813b29e6047a00fc03300de15cc23a4017802e03140088649103a2084014801f005e1a74b32839d2cc656a4a2880cb005500be00883c08053207400b80c50022191c32494390781007e00b881d018a00441e0801700020b1c40e801f018a00443249173005200ec1ce4029802e0004163881d003e03140088649073a3c9c8bd95a9098a00cc2cb8050803f005c008881d02de0b1c8bb4017803e00a400b802f0022192440e8036805f192406f86470c52052c0a3983103d62074410802f27225a0a017c49f034a06d417592ad0002037c00881ff048a013cb398db1005600bc1f091a8802f192401480df003e004400b881d006e052c324803301be004402396d927761c1c01e813b0e3a1a4408c803501f9011e00086490c8e517c06f801103fe01dc0d4807f005605244e5403782de06fcb6c80a2802f2074014864901be004401b8017029642dc0df816e806f191c324804b3059005e014864901be007c0088037104259cc6d8802b00fe005a01bc0df0022028c12293bb0e0e011c081951f13ea272a014c0110c9220744108fdd073a0f0401d95a9000a112c01540219fae3b447ed84e90211007e008881d06f1006616382c921290016431801f0f7e00140088019007a14941ce401990c6004400c803c803f218c008803d00320e741be880a8033546425696728023211c0088197004200dc02f8719015a1c3c38a801907fe4c4c1c29113023a1afcab884b7000a007ca8c86ef08465a0c01480fd06262f7200cc197002200843df84b70846007c0678799108e02b438c805f018a006402a8c150486059c607405f802200842028037108e1c3c38a8689101a00440108019080a46944238719032e20843df84b7000a007c21180e300aa304c60794390a4a00cc24083da806f00dc010861100c500de03588470042017c3df83ff002212b407e87190c1a1824bb1870f0c22177400c819713964a340f582b508d203ac01b804f06260f6c0a3916e80d7211c010805f0f7e0fc400886110bb2006481981011395017e00887190042183401986110c1200640cb8847096e033c002801f084622b460d8bdd1826303cc4c80af18210066008802100be00648d2801f108e001406784b7008a065c211871901be30545ee830b182607d4035831700665d8c2408fac80bf004438c80df00220084202865d01b900860528a71032e075c0108011030a042c06d871915da01cc6a780ed008a1e5406e816101be017c1b58199006628643079843062e11743568f8a81db029406d802100e6353c076819714e207540088185021600ac38c8aed01ea00ccc0793e50b2e0afc0ba8d1107ea2864189915680e7029420380ed14e2065c0eb80210022211c0c2810b01b600ac096871915da04c4139858f02ca272cc0780332ec61ae420d80731fad04c6052840714e2065c0eb81d501b600ac09680110e3201143ca80dd01be0dac0e59831052e2864374831702fe3d82076c0a514e2065c0eb802101b6004438c8aed01da04c43ca827b01ba058406f836b039660c41aa86ad27c258d422c413181da0294203855b14e2065c0eb81d500420044423818502161c6480080db005604b4576827302ca272cc0780330d724ec449b891f02ca010428882ef09e20ffcade87b70d0103b605284070042036c01580110e322bb41248451301e4f944e582bf02ea3444a5383f514321ab41319644815f067c4e54021814a036c015802114e102960088759005604c400f80af00225e2c041932d0e32305423a8c6f1a362f9421a813f0e3e1cec6a780ed074e228c45386d312560294a83413f802229bc1fe4131802258c43ca402190960084af9825a825b29f44258a6e824f04b47a2411d8be21a2424341198d9208c202bc2ab01fa015c14a8ddd085e3be208acbaf00da318a013d8410c2247f401340f98cfe4e2c4e540c7ad8e1e52055c5df005a5afa020d6830081024625e848d0aba02aa043c091010d01a68b784c522e901460988044800301440008031809614ac24f80e1277602cc05b80f0801f0344053400180a20454034800100620894024869d2a320c1c03e881d001e065c4e588370b0a17e405994dd0906009c29392eb23ea299c093815500f204648d593e1080205aa03ec81d038e03e40aa852728da) (q (ReplayFast.packedGroup 6 0x1e24017801f28720e2c06e401f80020114274801f065a0b1c0ac8020805f1c64006c00501bd002e38c800501be089400b80390d02000c005830724ae0102005c225002e00e4340830700061c5438c8005008a08ec911800d001613a4016820d029a12c44be80112a821b041ce838901ed002e0018005008a00cc01e87bf01fa00ac19480750af5000e1128715000a011400b87850f0e00d401796730476000c005800d00721a0401e8391008e4f8417d81f307b256f4089404780220e7201ec017068100e63db8340806b1e1c3c282250e1e1c540008005008a005ca8c9573096e4ee493286f10db200cc2df83410f260eec0a082c706e63f047df84c31d9900c61088000805f1c3c3c286d9029d009e008803c803f13a4019801f004e01a479040278982131c78f401f89d2007c019402589d200cc0008025008e009c2618f2305863be2013c48522e1009627480330002009401384c708d601a2013c47b0001009626084c510d9006601280190cee3eb2012c33905ea0b1418d401fa2ea3c8c2619170803b1a7438395a901821df4054400f8d2e181c11d4005804a005c00f8005029600fc52f800f01aa1c6400e81b1004e00bc2d581cd0b9a25fc1ba809f007100be06a814b003e19fc351839f010a018407e8039240d009e06a851d007e59cca8c80cd0cfe03a42d596a6803b003c012871b01aa001452f801f010259cc02a80f8801f0094002814b007e03849dd800f0d3a59cc04c9665093654641838055016602dca36911314be007c00b8011003a20648f480f125e6178c2f0980b0242203c1e1814300550076008803304060de401889cb009e0c92007c01702890016012801f018a005c0078033003a02d49449393004e4974b6c802f000a09cc008802b007a01fc40c821f01de169cb2e919301cd00be012801f003a009cb6c87070e3a1a4402b4027804a007c00e80b52512000429387190276035c0aa83b505f616ac0e680e912fe53940178374803f00dc720401d804a003c184804b003e1c6400880e1009200f43c287890039007e012800f061200cc0008011003e149c108800f006604ec025801f0102009c015801100fe009406b80170a4e03340aa95192ce61c6c000807d006a272c1c5848302f63d0c10f807901ce0ed421f8f1d0c72128408a883907ba0c6462c4035ace6511c0d683ef00da0282013c02501ae005c29380cd02aa5464b3987130a3a1c6c007830908521efcadf80270a1618d40688343014e019c1ae401f802204ec025800f00020094070925d16f601241228819003e08b4026805707320a3c01a80d901a50136019802b2f2e1b14acc404b804a003406a804b02c60044122404b804a035402595e7016602c405b80172a321a7418395a712fa02ac91c404babce009405880d5001a005400783090066000400b8715000a1e24008802b0272109412281ff00fe00c402580e709020bc2025c025002e1f0c94640318c0a060c2ee8168801f00940188017002200940268691001e08a405a87072512040c0aa8b1d2bae4a1c07d82b10096014407e81771b521e140b888650a3a0e8435281a680a31c1c114869100223e3c36f82770e3a0b741b786a512fd012eb3995190dbe0e5c303400f809a009400b8051044a59cca8c802d00961b7c183897f0c4616d4902800f011101463488017002200941b88417048a020468487850bf2072c664404d802e0094274852700ae012e016804a808f43541619174804b014400b869d009a009402987190b2614542c4808b0066011c03193e1013a01544e5406380221a742028455139618d402a809d01ca5a2c05c94e50236009c0cd810680a7009402680510d3a005c0298597005a1c74ad48705088218d40e5869d080a023c4e594e5047601542c2984300ca0272029c025009a014434e8017006648c4031804700821e2409d871d2b521c1422a89cb0c6a05ac02a83190002027420886eb098a014c308818680c7014434e84050cae01043c4871d2b52166438281010d6e598c04e40418022005c03d823f0739009602680510d3a101400b815702a601040218055088211544e5810101e6184c04181e7004a1cfa029c69d2b521c7404683ea809b4e4c028869d0022011c0268053073a272c40c805500c655cc049823a80c7272c20280630446511a031d7f50b0a11da026c5d50bc616ac4e5804d00ab0254b31404d880a06e40268476808f175c2f483071e165d64023405380a2005c9c98053013a0bec202816d29ca03a423b4053855e1a7420280432cc63c2c14d96170cfe4ea41a18105069e03a41c78153079e56a4139899a80a3005c19a8377042a08fc1b580110782085419a801706ee08fc4e580512a2a09cc38c878900660bc4048812e80a308544e5801107820cd41bb8017047e04ec02880630066014c02a809501fa4aac364836680ab206400b823f080a02747a183cb0a2a173cc35879680a7085419a801706ee08fc383813b13960144031805500220f0440c82af080a198c3378b7b03b214541e7851f01fa5a9cc3581cd02560cac23b800102e6014c876817f08ae0da4182405580220f0401588651bd60152031c2150e0e025c081805f82e6044202ac0332f2e1b141b340518276055c0979735012e09c2025c0492a320c1ca6e40478372272a01dc39129f500be3298307005d) (ReplayFast.packedGroup 4 0xc0048215002e038c1578377066a1c6400781cb088a2d84223400980121e2401340098006005c071800500121674aad800e8013000c017400780060004b32801701c600141b587948007000400284a7000200fc0028045002e003401b87190102149c295851d019a16c4b3285df005a001c9d985530066000c19682b908c20b6a001c6311cc6399c26083b68003008400580050022000412f80df0a3a031a000c0210016000c0008005002e206401880df0a0a00dc040871b0a4e14ac28e9683059a009401a8865003e00e418383752bf204d40044039834e17e435a86af0dba5fbc70283f3078a399c713805d1cdd00d632a8deb0512103c0d340318042001438980de8043002c10a87070006008438e8691002e017c071402180160084017c515066a0014063402180161c6c10a8005008a005c0718059250e0ac4001802e8017003c00580050042000c432894101b900be02d81168043001409b401f8396003e0028794801700140058e290016000cad48003002e008c1a0400b808e0124a728225000a004406f85270a561c4c04480310cde00cc00784e88007001402287190006009c3c28789001a085402c98e70221000e38c8005008a000c00595192ae6007c3c4801100ee03dcc7382a8803f4ee4002801e8017000c38c80050016))) (q (q (ReplayFast.packedGroup 3 0x1a74021823b0536001c0018405002e003405f82af003a0102006c0090d3a0004021823b1e16000c20280872512004c4e5400b8002002434e804304760014005809b0065002e0018005008a002c63e857f001a0b3c16082c705723e6a006c00b18fa12f4004869d0002010c11d8f0b0006101400280172b5228941c58b6f010d002e00080091e160c1c34e80430476000c2028005008a005c19885810192399c160823f055e004c04381fc8013002c0018011001e0f04004808310c900260048003002e038c097800b001e00340038367066a0ddc0e5888d00321304019860d00361392006c00502520b6408780288017) (ReplayFast.packedGroup 2 0x8c0bc82ff10c9003600080091e16010c00184050d3a08ec043800501b9002e004869d0002010c11d8f0b00061014002800b010e0372005c00d000600140058011073a20641af800100e2001c0dd845500123c2c34e8043047612b41838045002e073c31a80bd024600aa006c00b0e3200040048f0b060e)) (q (ReplayFast.packedGroup 1 0x54007845508664cd4280803b131e1c72007c1cf1e160c1c34e804304760a6c20287070176030431a85e10bbe16a41d6802d0efe5094008807b0b3e) (ReplayFast.packedGroup 0 0xe000c2028001000a005c0048f0b00861a74183800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40257 : (runProg 6 (evenMask 217) (s40257,get4 s40257 0) p40257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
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
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h78 h88 h92 h93 h96 h112 h118 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3083,(R Z7136 u92 92),(R u1 Z3 1)⟩,⟨(R u16 Z784 16),(R Z4176 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1494 93),(R (R Z5128 u78 78) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u43 Z2249 43),Z6298,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z172,Z3359,Z7414,Z172⟩,⟨Z999,Z4592,Z999,Z999⟩,⟨Z1742,(R Z5304 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z6526,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z335,Z3620,(R Z7528 u92 92),Z335⟩,⟨Z1191,(R Z4833 u112 112),Z1191,Z1191⟩,⟨(R u109 Z1936 109),(R Z5616 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2694 49),Z6797,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z500,Z3847,(R Z7688 u92 92),Z500⟩,⟨Z1326,(R Z4992 u96 96),Z1326,Z1326⟩,⟨Z2068,(R Z5823 u112 112),Z2068,Z2068⟩,⟨Z2871,Z6940,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R u118 Z3201 118) 126),Z7201,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4276 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u22 Z1533 22),(R Z5159 u78 78),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2311 45),Z6346,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z190,Z3460,Z7435,Z190⟩,⟨Z1031,(R Z4696 u112 112),Z1031,Z1031⟩,⟨Z1784,(R Z5376 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z6580,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3677,(R Z7573 u88 88),(R u16 Z355 16)⟩,⟨Z1209,Z4876,Z1209,Z1209⟩,⟨Z1982,(R Z5671 u96 96),Z1982,Z1982⟩,⟨Z2795,(R Z6823 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z554 107),Z3883,(R Z7740 u92 92),(R u107 Z554 107)⟩,⟨(R Z1356 u92 92),Z5044,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2101 u112 112),(R Z5865 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2961,Z6969,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3261 u125 125),(R Z7236 u88 88),(R u65 Z63 65)⟩,⟨Z936,Z4406,Z936,Z936⟩,⟨(R u93 Z1610 93),(R Z5179 u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2336 45),(R Z6404 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3510,Z7455,(R u65 Z239 65)⟩,⟨(R u22 Z1103 22),(R Z4752 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1849,Z5414,Z1849,Z1849⟩,⟨Z2626,Z6710,Z2626,Z2626⟩⟩,⟨⟨Z372,Z3719,Z7617,Z372⟩,⟨(R Z1275 u29 29),(R Z4909 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2022,(R Z5761 u96 96),Z2022,Z2022⟩,⟨Z2827,Z6860,Z2827,Z2827⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4068,Z7779,(R (R Z617 u80 80) u92 92)⟩,⟨Z1403,(R Z5072 u78 78),Z1403,Z1403⟩,⟨Z2204,Z6042,Z2204,Z2204⟩,⟨Z2986,(R Z6995 u92 92),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3295,Z7264,(R u65 Z117 65)⟩,⟨Z982,(R Z4558 u96 96),Z982,Z982⟩,⟨Z1636,Z5243,Z1636,Z1636⟩,⟨(R u49 Z2505 49),(R Z6460 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3564,Z7487,(R (R Z298 u78 78) u86 86)⟩,⟨Z1158,Z4785,Z1158,Z1158⟩,⟨Z1882,(R Z5572 u112 112),Z1882,Z1882⟩,⟨Z2665,(R Z6752 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R Z7653 u88 88),(R u65 Z440 65)⟩,⟨Z1310,(R Z4942 u96 96),Z1310,Z1310⟩,⟨Z2052,(R (R Z5780 u96 96) u112 112),Z2052,Z2052⟩,⟨Z2848,(R Z6905 u88 88),Z2848,Z2848⟩⟩,⟨⟨(R u16 Z732 16),(R Z4142 u78 78),Z7826,(R u16 Z732 16)⟩,⟨Z1423,(R Z5108 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2233 107),(R Z6130 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7030,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3099,Z7142,(R u1 Z18 1)⟩,⟨(R u16 Z788 16),(R Z4188 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1500 93),(R Z5134 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2271 107),Z6306,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z176,Z3382,Z7421,Z176⟩,⟨Z1003,Z4608,Z1003,Z1003⟩,⟨Z1756,Z5336,Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R Z6538 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3637,Z7534,Z343⟩,⟨(R Z1195 u88 88),(R Z4859 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1964 u54 54),Z5640,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u113 Z2719 113),(R Z6806 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3859,(R Z7696 u92 92),(R Z508 u78 78)⟩,⟨Z1333,(R Z5013 u96 96),Z1333,Z1333⟩,⟨Z2079,Z5834,Z2079,Z2079⟩,⟨(R u118 Z2880 118),Z6946,(R u118 Z2880 118),(R u118 Z2880 118)⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3207 u125 125) 126),Z7216,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4302,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1577,(R Z5164 u78 78),Z1577,Z1577⟩,⟨(R u109 Z2317 109),(R Z6356 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3465,Z7441,Z194⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4708 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u43 Z1801 43),(R Z5381 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3683,Z7586,Z359⟩,⟨(R u22 Z1213 22),(R Z4884 u112 112),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u118 Z1986 118),(R Z5688 u112 112),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2809,Z6833,Z2809,Z2809⟩⟩,⟨⟨Z565,Z3976,(R Z7753 u92 92),Z565⟩,⟨Z1360,(R Z5057 u78 78),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5976,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2970,(R Z6973 u88 88),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3269,Z7242,(R u65 Z67 65)⟩,⟨Z958,Z4420,Z958,Z958⟩,⟨(R u93 Z1614 93),(R (R Z5186 u78 78) u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6416,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u22 Z261 22),Z3536,Z7460,(R u22 Z261 22)⟩,⟨(R u22 Z1112 22),(R (R Z4758 u78 78) u96 96),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1858,(R Z5527 u112 112),Z1858,Z1858⟩,⟨Z2647,Z6718,Z2647,Z2647⟩⟩,⟨⟨Z386,Z3735,Z7632,Z386⟩,⟨(R u93 Z1281 93),(R Z4914 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2034,(R Z5765 u96 96),Z2034,Z2034⟩,⟨Z2831,Z6868,Z2831,Z2831⟩⟩,⟨⟨(R u109 Z659 109),Z4088,Z7784,(R u109 Z659 109)⟩,⟨(R Z1409 u92 92),(R (R Z5078 u78 78) u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2213 43),(R Z6054 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2990 126),Z7001,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z7286,(R u65 Z127 65)⟩,⟨Z986,(R Z4566 u96 96),Z986,Z986⟩,⟨(R u16 Z1641 16),(R Z5269 u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2509 113),(R Z6472 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z305,Z3575,(R (R Z7502 u88 88) u92 92),Z305⟩,⟨Z1163,Z4791,Z1163,Z1163⟩,⟨Z1886,Z5581,Z1886,Z1886⟩,⟨Z2669,Z6779,Z2669,Z2669⟩⟩,⟨⟨Z460,Z3800,(R Z7658 u88 88),Z460⟩,⟨Z1314,Z4949,Z1314,Z1314⟩,⟨Z2056,(R Z5787 u96 96),Z2056,Z2056⟩,⟨Z2858,Z6909,Z2858,Z2858⟩⟩,⟨⟨Z767,(R (R Z4151 u78 78) u96 96),Z767,Z767⟩,⟨Z1427,(R Z5112 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2237 107),Z6166,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3052,Z7073,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3103 u92 92),(R Z7190 u88 88),(R u65 Z22 65)⟩,⟨(R u16 Z792 16),Z4218,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R u93 Z1514 93) u125 125),(R (R Z5150 u78 78) u96 96),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R u107 Z2278 107),Z6314,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z181,Z3417,(R Z7425 u88 88),Z181⟩,⟨Z1007,Z4636,Z1007,Z1007⟩,⟨Z1772,Z5349,Z1772,Z1772⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6562 u92 92),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z347,Z3652,Z7546,Z347⟩,⟨(R Z1199 u88 88),(R (R Z4863 u96 96) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1968 u54 54),Z5651,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u118 Z2763 118),Z6812,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z512,Z3863,Z7725,Z512⟩,⟨Z1342,(R Z5017 u96 96),Z1342,Z1342⟩,⟨Z2087,(R Z5846 u112 112),Z2087,Z2087⟩,⟨(R u113 Z2921 113),Z6960,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3234,Z7221,(R u1 Z39 1)⟩,⟨Z907,Z4375,Z907,Z907⟩,⟨Z1581,(R Z5169 u78 78),Z1581,Z1581⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3495,(R Z7445 u92 92),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z4728,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u107 Z1818 107),(R Z5392 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6598,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3707,(R Z7595 u92 92),(R u16 Z364 16)⟩,⟨(R u22 Z1217 22),(R Z4895 u112 112),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z1996,(R Z5701 u112 112),Z1996,Z1996⟩,⟨Z2816,(R Z6847 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z582 16),Z4002,(R Z7767 u92 92),(R u16 Z582 16)⟩,⟨Z1369,(R (R Z5063 u78 78) u96 96),Z1369,Z1369⟩,⟨Z2176,(R Z5990 u92 92),Z2176,Z2176⟩,⟨Z2975,(R Z6977 u88 88),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3273,(R Z7251 u92 92),(R u65 Z71 65)⟩,⟨Z968,(R Z4474 u96 96),Z968,Z968⟩,⟨Z1618,Z5196,Z1618,Z1618⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6430,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u22 Z267 22),Z3543,Z7469,(R u22 Z267 22)⟩,⟨Z1150,(R Z4762 u78 78),Z1150,Z1150⟩,⟨Z1863,(R Z5544 u96 96),Z1863,Z1863⟩,⟨Z2653,Z6725,Z2653,Z2653⟩⟩,⟨⟨(R Z402 u88 88),Z3760,(R Z7642 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1287 93),(R Z4918 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,(R Z5770 u96 96),Z2043,Z2043⟩,⟨Z2836,Z6877,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z674 16),Z4108,Z7790,(R u16 Z674 16)⟩,⟨Z1414,(R Z5082 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2224 43),Z6068,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),Z7006,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z141,Z3325,(R Z7401 u92 92),Z141⟩,⟨Z991,(R (R Z4571 u96 96) u112 112),Z991,Z991⟩,⟨(R u16 Z1645 16),(R Z5273 u96 96),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2513 113),(R Z6486 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z323,Z3581,(R Z7507 u88 88),Z323⟩,⟨Z1173,Z4796,Z1173,Z1173⟩,⟨Z1890,(R Z5593 u112 112),Z1890,Z1890⟩,⟨Z2673,(R Z6783 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z478,Z3826,(R Z7668 u88 88),Z478⟩,⟨Z1318,Z4975,Z1318,Z1318⟩,⟨Z2060,Z5795,Z2060,Z2060⟩,⟨(R Z2862 u54 54),Z6916,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4160 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1431,(R Z5118 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2241 107),(R Z6188 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3070,(R (R Z7108 u88 88) u92 92),Z3070,Z3070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R u118 Z3195 118) 126),Z7195,(R u65 Z26 65)⟩,⟨(R u16 Z796 16),(R Z4235 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R u93 Z1518 93) u125 125),(R (R Z5154 u78 78) u96 96),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u45 Z2300 45),Z6332,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z186,Z3454,(R Z7429 u88 88),Z186⟩,⟨Z1015,(R Z4674 u112 112),Z1015,Z1015⟩,⟨Z1779,Z5360,Z1779,Z1779⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6570,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z351,Z3671,(R Z7569 u88 88),Z351⟩,⟨(R u22 Z1205 22),Z4868,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u118 Z1975 118),(R Z5666 u96 96),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u126 (R u118 Z2774 118) 126),(R (R Z6819 u88 88) u92 92),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨(R u107 Z545 107),Z3875,(R Z7734 u92 92),(R u107 Z545 107)⟩,⟨Z1352,Z5026,Z1352,Z1352⟩,⟨(R Z2096 u112 112),(R Z5856 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2946,Z6964,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3246,(R (R Z7228 u88 88) u92 92),(R u1 Z43 1)⟩,⟨(R Z931 u86 86),Z4388,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1591,(R Z5174 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z6382,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3501,(R Z7451 u92 92),(R u65 Z231 65)⟩,⟨(R u22 Z1097 22),(R Z4741 u96 96),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u107 Z1830 107),(R Z5408 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),Z6682,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3713,Z7600,(R u16 Z368 16)⟩,⟨Z1221,(R Z4904 u78 78),Z1221,Z1221⟩,⟨Z2017,(R (R Z5756 u96 96) u112 112),Z2017,Z2017⟩,⟨Z2820,Z6851,Z2820,Z2820⟩⟩,⟨⟨(R Z613 u80 80),(R Z4032 u112 112),Z7771,(R Z613 u80 80)⟩,⟨Z1383,(R Z5067 u78 78),Z1383,Z1383⟩,⟨Z2200,Z6006,Z2200,Z2200⟩,⟨Z2982,Z6990,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3283,Z7258,(R u1 Z100 1)⟩,⟨Z972,(R Z4496 u112 112),Z972,Z972⟩,⟨Z1630,(R Z5225 u96 96),Z1630,Z1630⟩,⟨(R u16 Z2455 16),(R Z6450 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3553,Z7477,(R (R Z294 u78 78) u86 86)⟩,⟨Z1154,(R Z4767 u78 78),Z1154,Z1154⟩,⟨Z1875,(R Z5548 u96 96),Z1875,Z1875⟩,⟨Z2661,Z6742,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R (R Z7647 u88 88) u92 92),(R u1 Z414 1)⟩,⟨Z1304,Z4928,Z1304,Z1304⟩,⟨Z2048,(R Z5775 u96 96),Z2048,Z2048⟩,⟨Z2840,Z6892,Z2840,Z2840⟩⟩,⟨⟨Z688,(R Z4126 u78 78),Z7807,Z688⟩,⟨Z1418,(R Z5087 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2228 107),Z6100,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),Z7021,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z162,Z3351,Z7410,Z162⟩,⟨Z995,(R Z4578 u96 96),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5287 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6496 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z331,Z3614,(R Z7523 u92 92),Z331⟩,⟨Z1187,Z4822,Z1187,Z1187⟩,⟨(R u109 Z1924 109),(R Z5611 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,Z6788,Z2677,Z2677⟩⟩,⟨⟨Z485,Z3830,(R Z7680 u88 88),Z485⟩,⟨Z1322,Z4982,Z1322,Z1322⟩,⟨Z2064,(R Z5808 u112 112),Z2064,Z2064⟩,⟨(R Z2866 u54 54),(R Z6936 u92 92),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4168 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1435,(R (R Z5122 u78 78) u112 112),Z1435,Z1435⟩,⟨(R u43 Z2245 43),Z6226,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3076,(R Z7129 u92 92),Z3076,Z3076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3089,Z7138,(R u1 Z5 1)⟩,⟨(R u16 Z785 16),(R Z4178 u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1495 93),(R Z5129 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u43 Z2250 43),Z6300,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z173,Z3372,Z7415,Z173⟩,⟨Z1000,Z4596,Z1000,Z1000⟩,⟨Z1743,(R Z5306 u112 112),Z1743,Z1743⟩,⟨Z2522,Z6528,Z2522,Z2522⟩⟩,⟨⟨Z336,Z3632,(R Z7530 u92 92),Z336⟩,⟨Z1192,(R Z4839 u96 96),Z1192,Z1192⟩,⟨Z1939,Z5622,Z1939,Z1939⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6800,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z501,Z3848,(R Z7691 u92 92),Z501⟩,⟨Z1327,(R Z4997 u112 112),Z1327,Z1327⟩,⟨Z2069,(R Z5828 u112 112),Z2069,Z2069⟩,⟨Z2872,Z6941,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R u118 Z3202 118) 126),(R Z7205 u92 92),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4294 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u22 Z1536 22),(R (R Z5160 u78 78) u112 112),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2312 45),Z6348,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z191,Z3462,Z7436,Z191⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4698 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z5377 u96 96) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z6582,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3679,(R Z7576 u88 88),Z356⟩,⟨Z1210,(R Z4878 u112 112),Z1210,Z1210⟩,⟨(R u118 Z1983 118),Z5672,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2796,(R Z6824 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u107 Z556 107),Z3884,(R Z7743 u92 92),(R u107 Z556 107)⟩,⟨(R Z1357 u92 92),(R Z5047 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5867 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2962,Z6970,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3262,(R Z7237 u88 88),(R u65 Z64 65)⟩,⟨Z941,Z4408,Z941,Z941⟩,⟨(R u93 Z1611 93),(R Z5182 u78 78),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2338 45),Z6406,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3512,Z7456,Z244⟩,⟨(R u22 Z1106 22),(R Z4754 u78 78),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1850,(R Z5511 u96 96),Z1850,Z1850⟩,⟨Z2628,Z6712,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z373 16),Z3721,Z7622,(R u16 Z373 16)⟩,⟨(R Z1276 u29 29),(R (R Z4911 u78 78) u96 96),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2025,(R Z5762 u96 96),Z2025,Z2025⟩,⟨Z2828,Z6861,Z2828,Z2828⟩⟩,⟨⟨Z618,Z4076,Z7780,Z618⟩,⟨Z1404,(R Z5074 u78 78),Z1404,Z1404⟩,⟨Z2205,Z6044,Z2205,Z2205⟩,⟨Z2987,(R Z6996 u92 92),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z3301 126),Z7271,(R u65 Z118 65)⟩,⟨Z983,(R Z4560 u96 96),Z983,Z983⟩,⟨(R u16 Z1637 16),(R Z5248 u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2506 113),(R Z6466 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3569,Z7488,(R (R Z299 u78 78) u86 86)⟩,⟨Z1159,Z4787,Z1159,Z1159⟩,⟨Z1883,(R Z5577 u112 112),Z1883,Z1883⟩,⟨Z2666,Z6755,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z449 65),Z3794,(R Z7654 u88 88),(R u65 Z449 65)⟩,⟨Z1311,Z4943,Z1311,Z1311⟩,⟨Z2053,(R (R Z5782 u96 96) u112 112),Z2053,Z2053⟩,⟨Z2849,Z6906,Z2849,Z2849⟩⟩,⟨⟨Z750,(R Z4144 u78 78),Z7836,Z750⟩,⟨Z1424,(R Z5109 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2234 107),Z6134,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z7035,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3100 u92 92),Z7144,(R u65 Z19 65)⟩,⟨(R u16 Z789 16),Z4202,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1503 93),(R Z5137 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2272 107),Z6308,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z178,Z3388,Z7422,Z178⟩,⟨Z1004,Z4624,Z1004,Z1004⟩,⟨Z1768,Z5339,Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R Z6549 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z344,Z3639,Z7536,Z344⟩,⟨(R Z1196 u88 88),(R Z4860 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1965,(R Z5643 u112 112),Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z6808 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z509,Z3860,Z7703,Z509⟩,⟨Z1338,(R Z5014 u96 96),Z1338,Z1338⟩,⟨Z2081,(R Z5838 u112 112),Z2081,Z2081⟩,⟨(R Z2891 u88 88),(R Z6947 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,(R Z7217 u92 92),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4312,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1578,(R Z5165 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2319 109),Z6358,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3488,Z7442,(R u1 Z195 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4712,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u43 Z1802 43),Z5382,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3684,Z7587,Z360⟩,⟨(R u22 Z1214 22),Z4885,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u118 Z1988 118),(R Z5693 u112 112),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2810,(R Z6839 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z576 16),(R Z3978 u78 78),(R Z7754 u92 92),(R u16 Z576 16)⟩,⟨Z1361,(R Z5059 u78 78),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5978,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2971 u62 62),(R Z6974 u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3270,Z7246,(R u65 Z68 65)⟩,⟨Z959,(R Z4430 u96 96),Z959,Z959⟩,⟨Z1615,(R Z5187 u78 78),Z1615,Z1615⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6418,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z262,Z3539,Z7461,Z262⟩,⟨(R (R u22 Z1121 22) u54 54),(R Z4759 u78 78),(R (R u22 Z1121 22) u54 54),(R (R u22 Z1121 22) u54 54)⟩,⟨Z1859,Z5529,Z1859,Z1859⟩,⟨Z2648,(R Z6719 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z392,Z3756,(R (R Z7633 u88 88) u92 92),Z392⟩,⟨Z1283,(R Z4915 u78 78),Z1283,Z1283⟩,⟨Z2035,(R Z5767 u96 96),Z2035,Z2035⟩,⟨Z2833,Z6869,Z2833,Z2833⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4092,Z7786,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1410 u92 92),(R Z5079 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2214 43),(R Z6056 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2991 126),Z7002,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3322,Z7292,(R u65 Z128 65)⟩,⟨Z988,(R Z4568 u96 96),Z988,Z988⟩,⟨(R u16 Z1642 16),(R Z5270 u96 96),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2510 113),(R Z6474 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z310,Z3577,(R Z7503 u88 88),Z310⟩,⟨Z1164,Z4792,Z1164,Z1164⟩,⟨Z1887,Z5583,Z1887,Z1887⟩,⟨Z2670,Z6780,Z2670,Z2670⟩⟩,⟨⟨Z471,Z3818,(R Z7659 u88 88),Z471⟩,⟨Z1315,Z4967,Z1315,Z1315⟩,⟨Z2057,Z5789,Z2057,Z2057⟩,⟨Z2859,Z6910,Z2859,Z2859⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4152 u78 78) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1428,(R Z5114 u78 78),Z1428,Z1428⟩,⟨(R u107 Z2238 107),Z6178,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3063,Z7081,Z3063,Z3063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3104 u92 92),Z7191,(R u65 Z23 65)⟩,⟨(R u16 Z793 16),Z4226,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R u93 Z1515 93) u125 125),(R (R Z5151 u78 78) u96 96),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R Z2294 u112 112),Z6316,(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨Z182,Z3418,(R Z7426 u88 88),Z182⟩,⟨Z1008,Z4648,Z1008,Z1008⟩,⟨Z1774,(R Z5353 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2550 113),(R Z6564 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z348,Z3653,Z7552,Z348⟩,⟨(R u22 Z1202 22),(R Z4864 u96 96),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z1969 u54 54),(R Z5663 u96 96),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6813,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R u43 Z522 43),Z3864,Z7726,(R u43 Z522 43)⟩,⟨Z1343,(R Z5018 u96 96),Z1343,Z1343⟩,⟨Z2088,Z5849,Z2088,Z2088⟩,⟨(R u113 Z2928 113),(R Z6961 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3235,Z7225,(R u1 Z40 1)⟩,⟨Z923,Z4376,Z923,Z923⟩,⟨Z1582,(R Z5171 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2326 109),Z6368,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3496,(R Z7446 u92 92),(R u65 Z225 65)⟩,⟨(R u93 Z1088 93),(R Z4733 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u107 Z1819 107),Z5393,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z6599,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z365,Z3708,(R Z7596 u92 92),Z365⟩,⟨Z1218,(R Z4897 u112 112),Z1218,Z1218⟩,⟨Z2003,(R Z5753 u96 96),Z2003,Z2003⟩,⟨Z2817,Z6848,Z2817,Z2817⟩⟩,⟨⟨Z593,(R Z4010 u96 96),(R Z7768 u92 92),Z593⟩,⟨Z1371,(R Z5064 u78 78),Z1371,Z1371⟩,⟨Z2177,(R Z5992 u92 92),Z2177,Z2177⟩,⟨Z2976,(R Z6980 u88 88),Z2976,Z2976⟩⟩⟩,⟨⟨⟨Z87,Z3274,(R Z7254 u92 92),Z87⟩,⟨Z969,(R Z4476 u96 96),Z969,Z969⟩,⟨(R Z1623 u96 96),(R Z5198 u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6438,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z269,Z3545,Z7473,Z269⟩,⟨Z1151,(R (R Z4763 u78 78) u112 112),Z1151,Z1151⟩,⟨Z1867,(R Z5545 u96 96),Z1867,Z1867⟩,⟨Z2654,Z6730,Z2654,Z2654⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3761,(R (R Z7643 u88 88) u92 92),(R (R Z403 u80 80) u88 88)⟩,⟨Z1290,(R Z4920 u78 78),Z1290,Z1290⟩,⟨Z2044,(R Z5771 u96 96),Z2044,Z2044⟩,⟨Z2837,Z6883,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z682 16),Z4120,Z7795,(R u16 Z682 16)⟩,⟨Z1415,(R (R Z5083 u78 78) u112 112),Z1415,Z1415⟩,⟨(R u43 Z2225 43),Z6074,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7007,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z159,Z3326,Z7402,Z159⟩,⟨Z992,(R (R Z4572 u96 96) u112 112),Z992,Z992⟩,⟨Z1647,(R Z5274 u96 96),Z1647,Z1647⟩,⟨(R u113 Z2514 113),(R Z6490 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z328,Z3585,(R Z7509 u88 88),Z328⟩,⟨Z1174,Z4798,Z1174,Z1174⟩,⟨(R u45 Z1892 45),Z5595,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,Z6784,Z2674,Z2674⟩⟩,⟨⟨Z480,Z3827,(R Z7672 u88 88),Z480⟩,⟨Z1319,Z4976,Z1319,Z1319⟩,⟨Z2061,(R Z5797 u112 112),Z2061,Z2061⟩,⟨(R Z2863 u54 54),Z6933,(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨Z776,(R Z4162 u78 78),Z776,Z776⟩,⟨Z1432,(R Z5119 u78 78),Z1432,Z1432⟩,⟨Z2242,(R Z6194 u92 92),Z2242,Z2242⟩,⟨Z3073,(R Z7109 u88 88),Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z3197 126),Z7196,(R u65 Z27 65)⟩,⟨(R u16 Z797 16),(R Z4236 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1519,(R (R Z5156 u78 78) u96 96),Z1519,Z1519⟩,⟨(R u45 Z2307 45),Z6338,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z187,Z3455,(R Z7432 u88 88),Z187⟩,⟨Z1018,(R Z4676 u112 112),Z1018,Z1018⟩,⟨Z1780,(R Z5373 u96 96),Z1780,Z1780⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6574,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z352,Z3672,(R Z7570 u88 88),Z352⟩,⟨Z1206,(R Z4871 u112 112),Z1206,Z1206⟩,⟨Z1976,(R (R Z5667 u96 96) u112 112),Z1976,Z1976⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z6820 u88 88),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R u107 Z547 107),Z3880,(R Z7735 u92 92),(R u107 Z547 107)⟩,⟨Z1353,(R Z5031 u112 112),Z1353,Z1353⟩,⟨(R Z2097 u112 112),Z5859,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2949,Z6965,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3255,(R Z7229 u88 88),(R u1 Z44 1)⟩,⟨(R Z932 u86 86),Z4392,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1592,(R Z5175 u78 78),Z1592,Z1592⟩,⟨(R u45 Z2331 45),Z6394,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3503,(R Z7452 u92 92),(R u65 Z232 65)⟩,⟨(R u22 Z1098 22),(R Z4746 u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1833,(R Z5409 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6686,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z369,Z3715,Z7602,Z369⟩,⟨Z1226,(R Z4905 u78 78),Z1226,Z1226⟩,⟨Z2018,(R Z5757 u96 96),Z2018,Z2018⟩,⟨Z2821,Z6853,Z2821,Z2821⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4036,Z7775,(R (R Z614 u80 80) u92 92)⟩,⟨Z1385,(R (R Z5068 u78 78) u112 112),Z1385,Z1385⟩,⟨Z2201,Z6008,Z2201,Z2201⟩,⟨(R u126 Z2983 126),Z6991,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3284,Z7260,(R u1 Z102 1)⟩,⟨Z979,Z4512,Z979,Z979⟩,⟨(R u16 Z1631 16),(R Z5230 u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2456,(R (R Z6454 u88 88) u92 92),Z2456,Z2456⟩⟩,⟨⟨(R Z295 u78 78),Z3555,Z7478,(R Z295 u78 78)⟩,⟨Z1155,Z4768,Z1155,Z1155⟩,⟨Z1876,(R Z5550 u96 96),Z1876,Z1876⟩,⟨Z2662,Z6747,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z420 1),Z3771,(R (R Z7650 u88 88) u92 92),(R u1 Z420 1)⟩,⟨Z1307,(R Z4932 u112 112),Z1307,Z1307⟩,⟨Z2049,(R Z5776 u96 96),Z2049,Z2049⟩,⟨Z2845,Z6895,Z2845,Z2845⟩⟩,⟨⟨Z696,(R Z4134 u78 78),Z7817,Z696⟩,⟨Z1419,(R Z5102 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2229 107),Z6114,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),Z7022,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z164,Z3352,(R Z7411 u88 88),Z164⟩,⟨Z996,(R Z4580 u96 96),Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5293 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z6498,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z332,Z3615,(R Z7524 u92 92),Z332⟩,⟨Z1188,Z4823,Z1188,Z1188⟩,⟨(R u109 Z1925 109),(R (R Z5612 u96 96) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,Z6792,Z2678,Z2678⟩⟩,⟨⟨Z488,Z3831,(R Z7681 u88 88),Z488⟩,⟨Z1323,Z4985,Z1323,Z1323⟩,⟨Z2065,(R Z5810 u112 112),Z2065,Z2065⟩,⟨(R u118 Z2867 118),Z6937,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4170 u78 78) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1437,(R Z5123 u78 78),Z1437,Z1437⟩,⟨(R u43 Z2246 43),Z6230,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3077,(R Z7131 u92 92),Z3077,Z3077⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3092,Z7139,(R u1 Z6 1)⟩,⟨(R u16 Z786 16),(R Z4180 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1497 93),(R Z5132 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u43 Z2251 43),(R Z6302 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z174,Z3373,Z7417,Z174⟩,⟨Z1001,Z4600,Z1001,Z1001⟩,⟨Z1754,(R Z5330 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6534 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3633,Z7532,Z340⟩,⟨Z1193,(R Z4844 u112 112),Z1193,Z1193⟩,⟨Z1943,(R Z5633 u112 112),Z1943,Z1943⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6801,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z506 u78 78),Z3854,(R Z7692 u92 92),(R Z506 u78 78)⟩,⟨Z1328,Z4999,Z1328,Z1328⟩,⟨Z2076,(R Z5829 u112 112),Z2076,Z2076⟩,⟨(R u118 Z2877 118),Z6944,(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3203 126),Z7206,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4296 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1552 93) 126),(R Z5161 u78 78),(R u126 (R u93 Z1552 93) 126),(R u126 (R u93 Z1552 93) 126)⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z192,Z3463,Z7437,Z192⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4700 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u43 Z1792 43),(R Z5378 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2575,Z6584,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3680,(R Z7577 u88 88),Z357⟩,⟨Z1211,Z4879,Z1211,Z1211⟩,⟨Z1984,(R Z5675 u112 112),Z1984,Z1984⟩,⟨Z2797,(R Z6826 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u107 Z557 107),Z3885,(R Z7745 u92 92),(R u107 Z557 107)⟩,⟨Z1358,(R Z5048 u112 112),Z1358,Z1358⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5870,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2966,(R Z6971 u88 88),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3263 u125 125),(R Z7238 u92 92),(R u65 Z65 65)⟩,⟨Z945,Z4410,Z945,Z945⟩,⟨(R u93 Z1612 93),(R (R Z5183 u78 78) u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 Z2360 109),(R Z6410 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z247,Z3528,Z7458,Z247⟩,⟨(R u22 Z1107 22),(R Z4755 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1853,(R Z5516 u112 112),Z1853,Z1853⟩,⟨Z2645,Z6713,Z2645,Z2645⟩⟩,⟨⟨Z380,Z3722,Z7626,Z380⟩,⟨Z1278,(R Z4912 u78 78),Z1278,Z1278⟩,⟨Z2026,(R (R Z5763 u96 96) u112 112),Z2026,Z2026⟩,⟨Z2829,Z6862,Z2829,Z2829⟩⟩,⟨⟨(R u45 Z622 45),(R Z4082 u96 96),Z7781,(R u45 Z622 45)⟩,⟨(R Z1407 u92 92),(R Z5075 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2206,Z6050,Z2206,Z2206⟩,⟨Z2988,(R Z6999 u92 92),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3315 u96 96) u112 112),Z7281,(R u65 Z125 65)⟩,⟨Z984,(R Z4562 u96 96),Z984,Z984⟩,⟨Z1638,(R Z5253 u112 112),Z1638,Z1638⟩,⟨(R u113 Z2507 113),(R Z6468 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3570,(R Z7489 u88 88),Z300⟩,⟨Z1160,(R Z4789 u96 96),Z1160,Z1160⟩,⟨Z1884,(R Z5578 u112 112),Z1884,Z1884⟩,⟨Z2667,Z6758,Z2667,Z2667⟩⟩,⟨⟨Z455,Z3795,(R Z7655 u88 88),Z455⟩,⟨Z1312,Z4946,Z1312,Z1312⟩,⟨Z2054,(R Z5783 u96 96),Z2054,Z2054⟩,⟨Z2850,(R Z6907 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z761,(R (R Z4149 u78 78) u96 96),Z7841,Z761⟩,⟨Z1425,(R (R Z5110 u78 78) u112 112),Z1425,Z1425⟩,⟨(R u107 Z2235 107),Z6136,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7036,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3101 u92 92),Z7162,(R u65 Z20 65)⟩,⟨(R u16 Z790 16),(R Z4214 u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1506 93),(R (R Z5148 u78 78) u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2276 107),(R Z6310 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z179,Z3412,(R Z7423 u88 88),Z179⟩,⟨Z1005,(R Z4632 u112 112),Z1005,Z1005⟩,⟨Z1770,(R Z5342 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z6550 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z345,Z3641,Z7538,Z345⟩,⟨(R Z1197 u88 88),(R Z4861 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1966 u54 54),(R Z5644 u112 112),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u113 Z2726 113),Z6809,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3861,Z7704,(R Z510 u78 78)⟩,⟨Z1339,(R Z5015 u96 96),Z1339,Z1339⟩,⟨Z2082,(R Z5843 u112 112),Z2082,Z2082⟩,⟨Z2893,Z6950,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3220,Z7218,(R u1 Z37 1)⟩,⟨Z883,Z4370,Z883,Z883⟩,⟨Z1579,(R Z5166 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2321 109),(R Z6362 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3489,Z7443,(R u1 Z200 1)⟩,⟨Z1042,Z4718,Z1042,Z1042⟩,⟨Z1807,(R Z5385 u112 112),Z1807,Z1807⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3686,(R Z7588 u92 92),(R u16 Z361 16)⟩,⟨(R u22 Z1215 22),(R Z4889 u112 112),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u118 Z1989 118),(R Z5698 u112 112),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2813,(R Z6842 u92 92),Z2813,Z2813⟩⟩,⟨⟨(R u16 Z577 16),(R Z3980 u78 78),(R Z7757 u92 92),(R u16 Z577 16)⟩,⟨Z1362,(R Z5060 u78 78),Z1362,Z1362⟩,⟨Z2155,(R Z5982 u88 88),Z2155,Z2155⟩,⟨(R Z2972 u62 62),(R Z6975 u88 88),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3271,Z7247,(R u65 Z69 65)⟩,⟨Z960,(R Z4432 u96 96),Z960,Z960⟩,⟨Z1616,(R Z5189 u78 78),Z1616,Z1616⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6422,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u22 Z263 22),Z3540,Z7467,(R u22 Z263 22)⟩,⟨Z1148,(R Z4760 u78 78),Z1148,Z1148⟩,⟨Z1861,(R Z5542 u96 96),Z1861,Z1861⟩,⟨Z2650,(R Z6721 u92 92),Z2650,Z2650⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3758,(R Z7634 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1284,(R (R Z4916 u78 78) u112 112),Z1284,Z1284⟩,⟨Z2038,(R Z5768 u96 96),Z2038,Z2038⟩,⟨Z2834,Z6871,Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4102 u112 112),Z7788,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1411 u92 92),(R Z5080 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2222 43),(R Z6062 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2996,Z7003,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3323,(R Z7399 u88 88),(R u65 Z130 65)⟩,⟨Z989,(R (R Z4569 u96 96) u112 112),Z989,Z989⟩,⟨Z1643,(R Z5271 u96 96),Z1643,Z1643⟩,⟨(R u113 Z2511 113),(R Z6476 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3578,(R Z7504 u88 88),Z320⟩,⟨Z1165,(R Z4794 u112 112),Z1165,Z1165⟩,⟨Z1888,Z5585,Z1888,Z1888⟩,⟨Z2671,(R Z6781 u88 88),Z2671,Z2671⟩⟩,⟨⟨Z472,Z3823,(R Z7666 u88 88),Z472⟩,⟨Z1316,(R Z4969 u96 96),Z1316,Z1316⟩,⟨Z2058,(R Z5791 u112 112),Z2058,Z2058⟩,⟨Z2860,Z6911,Z2860,Z2860⟩⟩,⟨⟨(R Z773 u80 80),(R Z4154 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1429,(R Z5115 u78 78),Z1429,Z1429⟩,⟨(R u107 Z2239 107),Z6182,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3065,Z7086,Z3065,Z3065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3117 45),(R Z7192 u92 92),(R u65 Z24 65)⟩,⟨(R u16 Z794 16),(R Z4233 u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R u93 Z1516 93) u125 125),(R (R (R Z5152 u78 78) u96 96) u112 112),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u45 Z2298 45),Z6328,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z184,Z3451,(R Z7427 u88 88),Z184⟩,⟨Z1009,(R Z4654 u112 112),Z1009,Z1009⟩,⟨Z1775,Z5355,Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R Z6566 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z349,Z3654,(R Z7567 u88 88),Z349⟩,⟨(R u22 Z1203 22),(R Z4865 u96 96),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u118 Z1972 118),(R Z5664 u96 96),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u126 (R u118 Z2771 118) 126),Z6815,(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R u43 Z531 43),Z3866,Z7732,(R u43 Z531 43)⟩,⟨Z1350,(R Z5020 u96 96),Z1350,Z1350⟩,⟨Z2091,(R Z5853 u112 112),Z2091,Z2091⟩,⟨(R u113 Z2934 113),Z6962,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3236,Z7226,(R u1 Z41 1)⟩,⟨Z924,(R Z4382 u96 96),Z924,Z924⟩,⟨Z1589,(R Z5172 u78 78),Z1589,Z1589⟩,⟨(R (R u109 Z2328 109) u125 125),Z6370,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R Z7447 u92 92),(R u65 Z226 65)⟩,⟨(R Z1091 u86 86),Z4734,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u107 Z1827 107),(R Z5398 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z6600,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z3710,Z7598,Z366⟩,⟨Z1219,Z4898,Z1219,Z1219⟩,⟨Z2006,(R Z5754 u96 96),Z2006,Z2006⟩,⟨Z2818,Z6849,Z2818,Z2818⟩⟩,⟨⟨Z606,(R Z4012 u96 96),Z7769,Z606⟩,⟨Z1381,(R Z5065 u78 78),Z1381,Z1381⟩,⟨Z2178,Z5994,Z2178,Z2178⟩,⟨(R u126 Z2978 126),(R Z6981 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3281,(R Z7255 u92 92),(R u1 Z89 1)⟩,⟨Z970,Z4484,Z970,Z970⟩,⟨Z1627,(R Z5203 u112 112),Z1627,Z1627⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6442,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z277,Z3546,Z7474,Z277⟩,⟨Z1152,(R Z4764 u78 78),Z1152,Z1152⟩,⟨Z1869,(R (R Z5546 u96 96) u112 112),Z1869,Z1869⟩,⟨Z2659,(R Z6736 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3762,(R (R Z7644 u88 88) u92 92),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z4924,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,(R Z5773 u96 96),Z2046,Z2046⟩,⟨Z2838,(R Z6889 u88 88),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z683 16),(R Z4122 u78 78),Z7796,(R u16 Z683 16)⟩,⟨Z1416,(R Z5084 u78 78),Z1416,Z1416⟩,⟨(R u107 Z2226 107),Z6094,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),Z7008,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z160,Z3328,Z7405,Z160⟩,⟨Z993,(R Z4574 u96 96),Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5276 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6492 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z329,Z3608,(R Z7511 u88 88),Z329⟩,⟨Z1185,(R Z4816 u96 96),Z1185,Z1185⟩,⟨(R u45 Z1904 45),(R Z5608 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2675,Z6786,Z2675,Z2675⟩⟩,⟨⟨Z483,Z3828,(R Z7673 u88 88),Z483⟩,⟨Z1320,Z4979,Z1320,Z1320⟩,⟨Z2062,Z5798,Z2062,Z2062⟩,⟨(R Z2864 u54 54),(R Z6934 u88 88),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4164 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1433,(R Z5120 u78 78),Z1433,Z1433⟩,⟨(R u43 Z2243 43),Z6198,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3074,(R Z7112 u88 88),Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 (R u118 Z3198 118) 126),Z7197,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4266,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u22 Z1530 22),(R Z5157 u78 78),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2309 45),Z6342,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z188,Z3456,(R Z7433 u88 88),Z188⟩,⟨Z1019,Z4680,Z1019,Z1019⟩,⟨Z1781,(R Z5374 u96 96),Z1781,Z1781⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6576,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z353,Z3674,(R Z7571 u88 88),Z353⟩,⟨Z1207,Z4872,Z1207,Z1207⟩,⟨(R u118 Z1979 118),(R Z5668 u96 96),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u118 (R Z2783 u86 86) 118),(R Z6821 u88 88),(R u118 (R Z2783 u86 86) 118),(R u118 (R Z2783 u86 86) 118)⟩⟩,⟨⟨(R u107 Z548 107),Z3881,(R Z7736 u92 92),(R u107 Z548 107)⟩,⟨(R Z1354 u92 92),(R Z5037 u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2099 u112 112),Z5861,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2956,Z6966,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3258 u125 125),(R Z7231 u88 88),(R u1 Z45 1)⟩,⟨Z933,(R Z4402 u112 112),Z933,Z933⟩,⟨(R Z1593 u29 29),(R Z5177 u78 78),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u45 Z2333 45),Z6398,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3505,Z7453,(R u65 Z233 65)⟩,⟨(R u22 Z1100 22),Z4747,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1837,(R Z5411 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6688,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3716,Z7603,(R u16 Z370 16)⟩,⟨Z1254,(R Z4907 u78 78),Z1254,Z1254⟩,⟨Z2020,(R Z5758 u96 96),Z2020,Z2020⟩,⟨Z2822,Z6855,Z2822,Z2822⟩⟩,⟨⟨(R Z615 u92 92),(R Z4050 u78 78),Z7776,(R Z615 u92 92)⟩,⟨Z1386,(R Z5069 u78 78),Z1386,Z1386⟩,⟨Z2202,Z6010,Z2202,Z2202⟩,⟨(R u126 Z2984 126),(R Z6992 u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 Z3291 126),Z7262,(R u1 Z104 1)⟩,⟨Z980,(R Z4554 u96 96),Z980,Z980⟩,⟨(R u16 Z1633 16),(R Z5237 u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2490 49),(R (R Z6456 u88 88) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3559,Z7481,(R Z296 u86 86)⟩,⟨Z1156,(R Z4774 u96 96),Z1156,Z1156⟩,⟨Z1879,(R Z5554 u112 112),Z1879,Z1879⟩,⟨Z2663,Z6749,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R (R Z7651 u88 88) u92 92),(R u65 Z434 65)⟩,⟨Z1308,Z4939,Z1308,Z1308⟩,⟨Z2050,(R Z5778 u96 96),Z2050,Z2050⟩,⟨Z2846,Z6900,Z2846,Z2846⟩⟩,⟨⟨Z724,(R Z4136 u78 78),Z7818,Z724⟩,⟨Z1420,(R (R Z5105 u78 78) u96 96),Z1420,Z1420⟩,⟨(R u107 Z2230 107),Z6118,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),Z7026,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z166,Z3353,Z7412,Z166⟩,⟨Z997,(R Z4586 u96 96),Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5298 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z6500,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z333,Z3616,(R Z7525 u92 92),Z333⟩,⟨Z1189,Z4826,Z1189,Z1189⟩,⟨(R u109 Z1930 109),(R Z5613 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,(R Z6794 u88 88),Z2679,Z2679⟩⟩,⟨⟨Z489,Z3842,(R Z7686 u88 88),Z489⟩,⟨Z1324,(R Z4986 u112 112),Z1324,Z1324⟩,⟨Z2066,(R Z5818 u112 112),Z2066,Z2066⟩,⟨(R u118 Z2868 118),Z6938,(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4172 u78 78) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1439,(R Z5124 u78 78),Z1439,Z1439⟩,⟨(R u43 Z2247 43),Z6294,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3078,(R Z7132 u92 92),Z3078,Z3078⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3095,Z7140,(R u1 Z9 1)⟩,⟨(R u16 Z787 16),(R Z4186 u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1498 93),(R (R Z5133 u78 78) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2270 107),(R Z6304 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z175,Z3375,Z7418,Z175⟩,⟨Z1002,(R Z4604 u112 112),Z1002,Z1002⟩,⟨Z1755,(R Z5335 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z6536 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z341,Z3635,Z7533,Z341⟩,⟨Z1194,Z4846,Z1194,Z1194⟩,⟨Z1956,(R Z5638 u112 112),Z1956,Z1956⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6805,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z507 u78 78),Z3858,(R Z7695 u92 92),(R Z507 u78 78)⟩,⟨Z1330,(R Z5012 u96 96),Z1330,Z1330⟩,⟨Z2078,(R Z5831 u112 112),Z2078,Z2078⟩,⟨(R u118 Z2878 118),Z6945,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R u118 Z3204 118) 126),(R Z7215 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4298,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,(R Z5162 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R Z6354 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z193,Z3464,Z7438,Z193⟩,⟨(R Z1038 u88 88),(R Z4706 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z1793 43),(R Z5379 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2576 49),Z6590,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3682,(R Z7578 u92 92),(R u16 Z358 16)⟩,⟨(R u22 Z1212 22),Z4880,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u118 Z1985 118),Z5680,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2807,(R Z6828 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u107 Z558 107),Z3886,(R Z7747 u92 92),(R u107 Z558 107)⟩,⟨(R Z1359 u92 92),(R Z5050 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5972,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2968 u62 62),(R (R Z6972 u88 88) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3264,Z7239,(R u65 Z66 65)⟩,⟨Z957,Z4418,Z957,Z957⟩,⟨(R u93 Z1613 93),(R (R Z5184 u78 78) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6414,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u22 Z255 22),Z3533,Z7459,(R u22 Z255 22)⟩,⟨(R u22 Z1109 22),(R Z4756 u78 78),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1856,(R Z5522 u96 96),Z1856,Z1856⟩,⟨Z2646,Z6714,Z2646,Z2646⟩⟩,⟨⟨Z383,Z3733,Z7631,Z383⟩,⟨(R Z1279 u29 29),(R Z4913 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2032,(R Z5764 u96 96),Z2032,Z2032⟩,⟨Z2830,Z6863,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z657 109),(R Z4084 u96 96),Z7782,(R u109 Z657 109)⟩,⟨(R Z1408 u92 92),(R Z5076 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2212 43),Z6052,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2989 126),(R Z7000 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3318,Z7282,(R u65 Z126 65)⟩,⟨Z985,(R Z4564 u96 96),Z985,Z985⟩,⟨(R u16 Z1639 16),(R Z5268 u96 96),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2508 113),(R Z6470 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z302,Z3572,Z7492,Z302⟩,⟨Z1161,Z4790,Z1161,Z1161⟩,⟨Z1885,(R Z5580 u112 112),Z1885,Z1885⟩,⟨Z2668,Z6763,Z2668,Z2668⟩⟩,⟨⟨Z459,Z3799,(R Z7657 u88 88),Z459⟩,⟨Z1313,(R Z4947 u112 112),Z1313,Z1313⟩,⟨Z2055,(R Z5785 u96 96),Z2055,Z2055⟩,⟨Z2857,Z6908,Z2857,Z2857⟩⟩,⟨⟨Z764,(R (R Z4150 u78 78) u96 96),Z764,Z764⟩,⟨Z1426,(R Z5111 u78 78),Z1426,Z1426⟩,⟨(R u107 Z2236 107),Z6138,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3047,Z7071,Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3102 u92 92),Z7189,(R u65 Z21 65)⟩,⟨(R u16 Z791 16),(R Z4216 u96 96),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1509 93),(R (R Z5149 u78 78) u96 96),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2277 107),(R Z6312 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z180,Z3413,(R (R Z7424 u88 88) u92 92),Z180⟩,⟨Z1006,Z4634,Z1006,Z1006⟩,⟨Z1771,(R Z5347 u112 112),Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R Z6552 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z346,Z3651,Z7545,Z346⟩,⟨(R Z1198 u88 88),(R Z4862 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1967 u54 54),(R Z5646 u112 112),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u126 (R u118 Z2762 118) 126),Z6810,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨(R Z511 u78 78),Z3862,Z7721,(R Z511 u78 78)⟩,⟨Z1341,(R (R Z5016 u96 96) u112 112),Z1341,Z1341⟩,⟨Z2085,(R Z5844 u112 112),Z2085,Z2085⟩,⟨(R u49 Z2902 49),(R Z6959 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3232,Z7220,(R u1 Z38 1)⟩,⟨(R u22 Z894 22),Z4374,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1580,(R (R Z5167 u78 78) u112 112),Z1580,Z1580⟩,⟨(R u109 Z2322 109),(R Z6364 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3493,(R Z7444 u92 92),(R u1 Z206 1)⟩,⟨(R u93 Z1082 93),Z4720,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u107 Z1815 107),Z5389,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z6597,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z363,Z3688,(R Z7591 u92 92),Z363⟩,⟨(R u22 Z1216 22),(R Z4894 u112 112),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1991,(R Z5699 u112 112),Z1991,Z1991⟩,⟨Z2815,(R Z6843 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z579,Z3984,(R Z7762 u92 92),Z579⟩,⟨Z1365,(R Z5061 u78 78),Z1365,Z1365⟩,⟨Z2175,(R Z5984 u88 88),Z2175,Z2175⟩,⟨(R u126 Z2973 126),(R Z6976 u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3272,(R Z7248 u92 92),(R u65 Z70 65)⟩,⟨Z967,(R Z4450 u112 112),Z967,Z967⟩,⟨Z1617,(R Z5191 u78 78),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6426,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u22 Z264 22),Z3542,Z7468,(R u22 Z264 22)⟩,⟨Z1149,(R Z4761 u78 78),Z1149,Z1149⟩,⟨Z1862,(R Z5543 u96 96),Z1862,Z1862⟩,⟨Z2651,Z6722,Z2651,Z2651⟩⟩,⟨⟨(R Z401 u80 80),Z3759,(R Z7641 u88 88),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),(R Z4917 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R (R Z5769 u96 96) u112 112),Z2041,Z2041⟩,⟨Z2835,Z6872,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4104 u112 112),Z7789,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,(R Z5081 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2223 43),Z6066,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),Z7004,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z139,Z3324,Z7400,Z139⟩,⟨Z990,(R (R Z4570 u96 96) u112 112),Z990,Z990⟩,⟨(R u16 Z1644 16),(R (R Z5272 u96 96) u112 112),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2512 113),(R Z6482 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z321,Z3579,(R Z7506 u88 88),Z321⟩,⟨Z1167,Z4795,Z1167,Z1167⟩,⟨Z1889,(R Z5588 u96 96),Z1889,Z1889⟩,⟨Z2672,Z6782,Z2672,Z2672⟩⟩,⟨⟨Z475,Z3825,(R Z7667 u88 88),Z475⟩,⟨Z1317,(R Z4974 u112 112),Z1317,Z1317⟩,⟨Z2059,Z5792,Z2059,Z2059⟩,⟨(R Z2861 u54 54),Z6915,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4156 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1430,(R (R Z5117 u78 78) u96 96),Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R Z6186 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3067,Z7098,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3119 45),Z7193,(R u65 Z25 65)⟩,⟨(R u16 Z795 16),(R Z4234 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R u93 Z1517 93) u125 125),(R (R Z5153 u78 78) u96 96),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u45 Z2299 45),Z6330,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z185,Z3452,(R Z7428 u88 88),Z185⟩,⟨Z1011,(R Z4656 u112 112),Z1011,Z1011⟩,⟨Z1778,(R Z5358 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2552 113),(R Z6568 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z350,Z3656,(R (R Z7568 u88 88) u92 92),Z350⟩,⟨(R u22 Z1204 22),(R Z4867 u96 96),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z1973,(R Z5665 u96 96),Z1973,Z1973⟩,⟨(R u118 Z2772 118),Z6817,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u107 Z542 107),Z3868,(R Z7733 u92 92),(R u107 Z542 107)⟩,⟨Z1351,(R Z5024 u112 112),Z1351,Z1351⟩,⟨Z2094,(R Z5854 u112 112),Z2094,Z2094⟩,⟨(R Z2942 u125 125),Z6963,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3237,(R Z7227 u88 88),(R u1 Z42 1)⟩,⟨(R Z930 u86 86),(R Z4384 u96 96),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1590,(R (R Z5173 u78 78) u112 112),Z1590,Z1590⟩,⟨Z2329,Z6374,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R Z7448 u92 92),(R u65 Z227 65)⟩,⟨(R u22 Z1096 22),Z4737,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1828 107),Z5405,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),Z6626,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3712,Z7599,(R u16 Z367 16)⟩,⟨Z1220,Z4900,Z1220,Z1220⟩,⟨Z2015,(R Z5755 u96 96),Z2015,Z2015⟩,⟨Z2819,Z6850,Z2819,Z2819⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4030 u112 112),Z7770,(R (R Z612 u80 80) u92 92)⟩,⟨Z1382,(R Z5066 u78 78),Z1382,Z1382⟩,⟨Z2180,Z5996,Z2180,Z2180⟩,⟨(R u126 Z2979 126),(R Z6982 u92 92),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3282,(R Z7256 u92 92),(R u1 Z91 1)⟩,⟨Z971,(R Z4494 u112 112),Z971,Z971⟩,⟨(R u16 Z1628 16),Z5205,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6448,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z286,Z3547,Z7476,Z286⟩,⟨Z1153,(R Z4765 u78 78),Z1153,Z1153⟩,⟨Z1873,(R Z5547 u96 96),Z1873,Z1873⟩,⟨Z2660,Z6739,Z2660,Z2660⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3763,(R (R Z7646 u88 88) u92 92),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R Z4927 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,(R (R Z5774 u96 96) u112 112),Z2047,Z2047⟩,⟨Z2839,(R Z6891 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z685 16),(R Z4124 u78 78),Z7802,(R u16 Z685 16)⟩,⟨Z1417,(R Z5085 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2227 107),Z6098,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3031 107),Z7016,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z161,Z3337,Z7406,Z161⟩,⟨Z994,(R Z4576 u96 96),Z994,Z994⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5280 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6494 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z330,Z3613,(R Z7522 u92 92),Z330⟩,⟨Z1186,(R Z4821 u112 112),Z1186,Z1186⟩,⟨(R u109 Z1918 109),(R Z5610 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2676,Z6787,Z2676,Z2676⟩⟩,⟨⟨Z484,Z3829,(R Z7677 u88 88),Z484⟩,⟨Z1321,(R Z4981 u96 96),Z1321,Z1321⟩,⟨Z2063,(R Z5807 u112 112),Z2063,Z2063⟩,⟨Z2865,Z6935,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z779 16),(R Z4166 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1434,(R Z5121 u78 78),Z1434,Z1434⟩,⟨(R u43 Z2244 43),Z6222,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3075,(R Z7117 u88 88),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 (R u118 Z3199 118) 126),Z7200,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4274 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1531,(R Z5158 u78 78),Z1531,Z1531⟩,⟨(R u45 Z2310 45),Z6344,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z189,Z3458,(R Z7434 u92 92),Z189⟩,⟨Z1025,(R Z4694 u112 112),Z1025,Z1025⟩,⟨Z1782,(R Z5375 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z6578,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3675,(R Z7572 u88 88),Z354⟩,⟨Z1208,Z4875,Z1208,Z1208⟩,⟨(R u118 Z1981 118),(R Z5669 u96 96),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2787,(R Z6822 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),Z3882,(R Z7739 u92 92),(R u107 Z551 107)⟩,⟨(R Z1355 u92 92),(R Z5042 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2100 u112 112),(R Z5863 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2960,Z6968,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3260 u125 125),(R Z7235 u88 88),(R u65 Z62 65)⟩,⟨(R Z934 u86 86),(R Z4404 u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u93 Z1609 93),(R (R Z5178 u78 78) u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 Z2334 45),(R Z6402 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3506,Z7454,(R u65 Z237 65)⟩,⟨(R u22 Z1101 22),(R Z4751 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1844,Z5412,Z1844,Z1844⟩,⟨(R u113 Z2617 113),Z6706,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3718,Z7604,(R u16 Z371 16)⟩,⟨Z1257,(R Z4908 u78 78),Z1257,Z1257⟩,⟨Z2021,(R Z5760 u96 96),Z2021,Z2021⟩,⟨Z2823,Z6857,Z2823,Z2823⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4052 u78 78),Z7777,(R (R Z616 u80 80) u92 92)⟩,⟨Z1397,(R Z5070 u78 78),Z1397,Z1397⟩,⟨Z2203,Z6034,Z2203,Z2203⟩,⟨(R u126 Z2985 126),(R Z6994 u92 92),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 Z3292 126),Z7263,(R u65 Z115 65)⟩,⟨Z981,(R Z4556 u96 96),Z981,Z981⟩,⟨Z1634,(R Z5242 u112 112),Z1634,Z1634⟩,⟨(R u49 Z2496 49),(R Z6458 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3561,Z7482,(R (R Z297 u78 78) u86 86)⟩,⟨Z1157,(R Z4779 u112 112),Z1157,Z1157⟩,⟨Z1880,(R Z5567 u112 112),Z1880,Z1880⟩,⟨Z2664,Z6751,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z437 65),Z3774,(R Z7652 u88 88),(R u65 Z437 65)⟩,⟨Z1309,Z4940,Z1309,Z1309⟩,⟨Z2051,(R (R Z5779 u96 96) u112 112),Z2051,Z2051⟩,⟨Z2847,Z6902,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z729 16),(R Z4138 u78 78),Z7822,(R u16 Z729 16)⟩,⟨Z1422,(R Z5106 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2232 107),(R Z6122 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7029,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z167,Z3357,(R Z7413 u92 92),Z167⟩,⟨Z998,(R Z4588 u96 96),Z998,Z998⟩,⟨Z1731,(R Z5303 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2520 113),Z6502,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z334,Z3619,(R Z7526 u92 92),Z334⟩,⟨Z1190,(R Z4828 u96 96),Z1190,Z1190⟩,⟨(R u109 Z1931 109),(R Z5614 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,(R Z6796 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z499,Z3843,(R Z7687 u88 88),Z499⟩,⟨Z1325,Z4988,Z1325,Z1325⟩,⟨Z2067,Z5819,Z2067,Z2067⟩,⟨(R u118 Z2869 118),Z6939,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4174 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1493 93),(R Z5126 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2248 43),Z6296,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3080,(R Z7134 u92 92),Z3080,Z3080⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40257 ok40257)
