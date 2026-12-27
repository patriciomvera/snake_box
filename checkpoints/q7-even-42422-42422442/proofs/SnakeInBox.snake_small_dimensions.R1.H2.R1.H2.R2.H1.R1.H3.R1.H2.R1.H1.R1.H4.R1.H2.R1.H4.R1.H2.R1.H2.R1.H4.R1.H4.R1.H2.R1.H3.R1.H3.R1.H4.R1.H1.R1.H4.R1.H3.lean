import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s32361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067180221) (lf 8781442903887011250214) (lf 57349)) (node (lf 127005875364007) (lf 1134996726899245086) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100905971885) (lf 1080958476085461020) (lf 139100905971885) (lf 139100905971885)) (node (lf 106994141370981130044981282) (lf 9372080998813587701818) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3260709) (lf 9445588746434104508464) (lf 110511187370119)) (node (lf 26941189349415) (lf 837748699420655632) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412634141899923931268) (lf 954849988058611742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 855787288863948860) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957263) (lf 3391829) (lf 8781695118660283990078) (lf 5435957263)) (node (lf 7583703057) (lf 9371846788543219826704) (lf 7583703057) (lf 7583703057)) (node (lf 14832738501) (lf 1135007169977434152) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 7010609499510527197192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84122774184073) (lf 878301992559493136) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292339) (lf 8855256894083166552088) (lf 12819292339) (lf 12819292339)) (node (lf 1098995421161226388) (lf 9298077843139431333934) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329300565) (lf 8781587009179482718228) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1204363) (lf 115457138711704186097745982) (lf 8707908129171172032550) (lf 1204363)) (node (lf 57727649128457) (lf 1080963977066709046) (lf 57727649128457) (lf 57727649128457)) (node (lf 8523341855) (lf 918833285130780700) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 9371900865823608832078) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3457327) (lf 8781713125362212110384) (lf 11476787339)) (node (lf 61027123585063) (lf 8855148803294062952464) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120437257) (lf 8855247890182446678046) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 1098994321514725456) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936845489248256136) (lf 3178857) (lf 9003074071839315427408) (lf 936845489248256136)) (node (lf 92487031319406406334308386) (lf 774702701744455704) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532684431) (lf 1144046255204073512) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084202577) (lf 9002947931467330224136) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 4093878293) (lf 783715955561054232) (lf 4093878293) (lf 4093878293)) (node (lf 12215287960) (lf 7600977376260437671960) (lf 12215287960) (lf 12215287960)) (node (lf 5973385289) (lf 7600977391653600460852) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 6936768495413189017636) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221568645) (lf 17249067261) (lf 8707664936990316838954) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1144026468625399884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551833759) (lf 927843783054671900) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443547813) (lf 950357387842568212) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3440955) (lf 8560145037491505184828) (lf 1171471)) (node (lf 105015105904807) (lf 8855211853688846254096) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912455598217) (lf 9371846796239801221150) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091565) (lf 7674584199774221926408) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661834789) (lf 6862900447727854010392) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843385361) (lf 6863008545114027376684) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225898279994892218925104) (lf 9445525677347623534606) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 237585) (lf 94568939094044) (lf 237585) (lf 237585)) (node (lf 105015911276699) (lf 774706000279355420) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 8855274924974350483510) (lf 2056395) (lf 2056395)) (node (lf 2023657) (lf 8707709969688055742500) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13355835527) (lf 3178761) (lf 9003083058147849257002) (lf 13355835527)) (node (lf 130304007577771) (lf 6641512492847125954576) (lf 130304007577771) (lf 130304007577771)) (node (lf 565315) (lf 954876376337989660) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 950363986388828202) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113811198713999) (lf 3375433) (lf 8781695117560772362300) (lf 113811198713999)) (node (lf 3288719405) (lf 8855247882485865283600) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 810742494416699432) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 7674611221371986198536) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691241495) (lf 3539325) (lf 3691241495) (lf 3691241495)) (node (lf 16443154611) (lf 7527046284777389129752) (lf 16443154611) (lf 16443154611)) (node (lf 1745107) (lf 9371873825534146887724) (lf 1745107) (lf 1745107)) (node (lf 141303419314353) (lf 9002749779680795328532) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88255274414891845003001860) (lf 131948911812636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107771) (lf 102258474024988) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 8855392018564662329398) (lf 16980353229) (lf 16980353229)) (node (lf 17114816699) (lf 9445777891021384646692) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 90119) (lf 139104664527037) (lf 8560136018197622521894) (lf 90119)) (node (lf 1035923583015338118) (lf 98966985670696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 138551150198956) (lf 819750793317302300) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876163) (lf 9372026963314640552008) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 8781532981377116962864) (lf 7379382255801213173892)) (node (lf 34637904994343) (lf 954842291477118992) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302198343) (lf 6420241643651337650206) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 1062952873400885308) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398537) (lf 3359063) (lf 9003083069142965534782) (lf 44533509398537)) (node (lf 132503030849681) (lf 7822347307946563190800) (lf 132503030849681) (lf 132503030849681)) (node (lf 1695823) (lf 1144016568389681192) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8707709954294892953608) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84122707067016) (lf 1135014318145765392) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819292327) (lf 7527109335172172431384) (lf 12819292327) (lf 12819292327)) (node (lf 729111) (lf 8855392014166615818286) (lf 729111) (lf 729111)) (node (lf 112434676543674628493180980) (lf 6936723459416915230756) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1597587) (lf 1153061709118619886) (lf 8781713119864653971494) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 900827140340645946) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 69823216705583) (lf 1135006070465789980) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315693605) (lf 9298239993616737894484) (lf 7315693605) (lf 7315693605))) (node (node (lf 11611021451) (lf 3244337) (lf 9445804919216218685488) (lf 11611021451)) (node (lf 91277957943850287122169870) (lf 783705503087001616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135754527527676485877828) (lf 7379517371482252951582) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110016824881924623630630956) (lf 1099008065611399276) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403094675) (lf 3178861) (lf 8781713156148537688168) (lf 10403094675)) (node (lf 100617462112403) (lf 837753097467166744) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071971074416623758) (lf 6862972516317008347180) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129722695761) (lf 9003056017858387312648) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 105014032031887) (lf 900809545872900120) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064487979) (lf 9371864807339775852568) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 9371864822732938641460) (lf 1007709) (lf 1007709)) (node (lf 2023667) (lf 8560081973902582349860) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11074183301) (lf 17249050865) (lf 8560136020396645777450) (lf 11074183301)) (node (lf 26941055131685) (lf 1080980471888609364) (lf 26941055131685) (lf 26941055131685)) (node (lf 1144019321196298398) (lf 1144016568389681180) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7449944167) (lf 950352990869733412) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863536647) (lf 3350935) (lf 7674728343549600366652) (lf 43433863536647)) (node (lf 131404458746027) (lf 6715398548333900709904) (lf 131404458746027) (lf 131404458746027)) (node (lf 936859236700815496) (lf 9371864810638310735902) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 9445471630853560107016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283283) (lf 3277173) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412517) (lf 7822131139562495524888) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858284177) (lf 9297978762848117375020) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107185) (lf 8781496933888400261134) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 352291) (lf 100066497314844) (lf 352291) (lf 352291)) (node (lf 102816351084699) (lf 837756396002066460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 8855337975369133785142) (lf 1810525) (lf 1810525)) (node (lf 2105577) (lf 8560145024297365651492) (lf 2105577) (lf 2105577)))) (node (node (node (lf 40133315338247) (lf 3211535) (lf 7231970450385677025328) (lf 40133315338247)) (node (lf 15906218155) (lf 7526956208386795044880) (lf 15906218155) (lf 15906218155)) (node (lf 1613893) (lf 1080980466318344220) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 1062965521945559082) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 113811198828687) (lf 3375437) (lf 9003074060844199149628) (lf 113811198828687)) (node (lf 62125695688745) (lf 7527091316375616405520) (lf 62125695688745) (lf 62125695688745)) (node (lf 12249124504285802504266) (lf 1080958476085461032) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110621361578709332567638062) (lf 7010555456314998652936) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893319) (lf 3441023) (lf 10268893319) (lf 10268893319)) (node (lf 12148056213) (lf 9371720692151699734552) (lf 12148056213) (lf 12148056213)) (node (lf 1744981) (lf 9372080991117006307372) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 8560081965106489327636) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1026919682631049378) (lf 138549404860444) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 68723570860077) (lf 116553870016540) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248788689) (lf 9372026953419035902006) (lf 17248788689) (lf 17248788689)) (node (lf 2072701) (lf 9445804912619148918820) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 9445872513900345000124) (lf 9445579733737291612198) (lf 1138821)) (node (lf 22542605918217) (lf 139651063988264) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341807) (lf 927837185984806940) (lf 4228341807) (lf 4228341807)) (node (lf 1892547) (lf 8855392030659290234956) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609028) (lf 3326247) (lf 8707800048277673082928) (lf 900803498022609028)) (node (lf 61026184060943) (lf 711647908646338576) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503794375) (lf 7379472335485979164702) (lf 15503794375) (lf 15503794375)) (node (lf 16846250155) (lf 1153024867290472508) (lf 16846250155) (lf 16846250155))) (node (node (lf 14026940559) (lf 3391835) (lf 8781713136357328388164) (lf 14026940559)) (node (lf 131953275027600) (lf 8855391997673941401616) (lf 131953275027600) (lf 131953275027600)) (node (lf 100949364644900102929465358) (lf 1080976068271767592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 7231979435594699227144) (lf 1974385) (lf 1974385))) (node (node (lf 3959644179) (lf 89620398440472) (lf 3959644179) (lf 3959644179)) (node (lf 16577388711) (lf 9297996766251510611992) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038938879508502) (lf 9372080992216517935150) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664576213) (lf 8781397866791225835556) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 1153061708850118846) (lf 9445831935316424818726) (lf 2483101701)) (node (lf 102816082665643) (lf 1135014320964337722) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911309487) (lf 918834384642424860) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906709733) (lf 950349690455752712) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758734481) (lf 3277107) (lf 8707709977384637136946) (lf 13758734481)) (node (lf 97318524510351) (lf 927820693310341136) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485861384) (lf 8855256897381701435422) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507057873101) (lf 6936615357632695353352) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 9445804950002544263272) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 954846689523630104) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 7822203208151649861676) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084153425) (lf 9445795890026731372552) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 104464276209806) (lf 927831143637172248) (lf 104464276209806) (lf 104464276209806)) (node (lf 105016045559987) (lf 9371873814539030609944) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608356753915930) (lf 8855392017465150701620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 9445525689442251440164) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 8707718980185845383210) (lf 1006706695)) (node (lf 59926403964965) (lf 1144046259834699888) (lf 59926403964965) (lf 59926403964965)) (node (lf 8657559613) (lf 1080973869248479260) (lf 8657559613) (lf 8657559613)) (node (lf 16577798375) (lf 1044951123033391140) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044590043146) (lf 3473729) (lf 9002893916859104002108) (lf 81605370723245044590043146)) (node (lf 131403384938639) (lf 9297942718657935556624) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 9371873817837565493278) (lf 1663051) (lf 1663051)) (node (lf 9298240007368015970476) (lf 6936723444023752441864) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810731505810817156) (lf 3187075) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299797) (lf 774702701744554008) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027432137) (lf 7527172396562072010796) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363505) (lf 9445615749340171108366) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1400995) (lf 109962102112284) (lf 1400995) (lf 1400995)) (node (lf 9224227824150620029082) (lf 954849988058529820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 7822338321638029361206) (lf 8389369933) (lf 8389369933)) (node (lf 8389615675) (lf 8560226089090658467876) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 8781496952580097933360) (lf 40134926082057)) (node (lf 12685025453) (lf 9297843639466133225488) (lf 12685025453) (lf 12685025453)) (node (lf 97926681079912863791333380) (lf 1144046255204073500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960214593576) (lf 950362887279837232) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842271574581174410) (lf 3490125) (lf 9445831947411052724284) (lf 7600842271574581174410)) (node (lf 3288703017) (lf 9297978747454954586128) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871749) (lf 837768490630152232) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735783) (lf 8707655911099364409352) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546503) (lf 734170311808974864) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 8855220865286147522584) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 9297978763947629002798) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 9002812830075578630164) (lf 1990771) (lf 1990771))) (node (node (lf 1368103) (lf 878300893987373086) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 783720896249823260) (lf 8389107765) (lf 8389107765)) (node (lf 17181671632) (lf 9371864826031473524794) (lf 17181671632) (lf 17181671632)) (node (lf 70926889492541) (lf 8560054953404329705510) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 8707800042780114944038) (lf 1138823)) (node (lf 57727112241161) (lf 927848737702264884) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309023) (lf 1144009971319816220) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 9372026965513663807564) (lf 1990851) (lf 1990851))) (node (node (lf 1171595) (lf 3260715) (lf 8707908134668730171440) (lf 1171595)) (node (lf 34637770743823) (lf 6715326490739862650896) (lf 34637770743823) (lf 34637770743823)) (node (lf 8486430125394151096454) (lf 9297933719155262193694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930667) (lf 1071972722542493758) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11879456905) (lf 3195235) (lf 8781695128555888640080) (lf 11879456905)) (node (lf 63225610018867) (lf 9372026932528314974224) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405666967751) (lf 1135020364117164072) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946225) (lf 9002893888271801679880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550660251) (lf 878288798956634136) (lf 12550660251) (lf 12550660251)) (node (lf 12282405017) (lf 7822320290746845429784) (lf 12282405017) (lf 12282405017)) (node (lf 2023623) (lf 9297978767246163886132) (lf 2023623) (lf 2023623)) (node (lf 16443547861) (lf 7674611236765148987428) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630814725) (lf 8658083965) (lf 8707655929791062081578) (lf 4630814725)) (node (lf 129205167038635) (lf 954875284275494988) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866543) (lf 1135007169977434140) (lf 140200551866543) (lf 140200551866543)) (node (lf 16443613413) (lf 1153037512211431432) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648376964) (lf 3424567) (lf 9445588747533616136242) (lf 918828891648376964)) (node (lf 131403519221927) (lf 6641602564839673528336) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 9371783745845017919518) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 6272631650169745866760) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074117) (lf 3375473) (lf 9445831973799331790956) (lf 46730922074117)) (node (lf 8929043885775664726162) (lf 6346391613663047041048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434513) (lf 6862999537914772619308) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184944) (lf 7010510423617259749390) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 253981) (lf 1134996726496591896) (lf 253981) (lf 253981)) (node (lf 103916399648939) (lf 9298239960631389061144) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 9372026952319524274228) (lf 1810587) (lf 1810587)) (node (lf 17249001717) (lf 7010609514903689986084) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 8560226092389193351210) (lf 10134560903)) (node (lf 59927477755949) (lf 5829855753602429288464) (lf 59927477755949) (lf 59927477755949)) (node (lf 499761) (lf 954875276826345500) (lf 499761) (lf 499761)) (node (lf 16040911047) (lf 1153037514224697382) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 3195205) (lf 8781587031169715273788) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 7379508356586416799760) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893214411) (lf 9298239963929923944478) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574799) (lf 8781397851398063046664) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363716799950764670996) (lf 6420241640352802766872) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14027399313) (lf 9371846803936382615596) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856689) (lf 6493992585651732906004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 55528357437477) (lf 113260637044764) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 94560953106460) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 7822347328837284118582) (lf 1810637) (lf 1810637)) (node (lf 16980599019) (lf 9445669804630327558180) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 79791760605869320014209030) (lf 3391773) (lf 8560145030894435418160) (lf 79791760605869320014209030)) (node (lf 15906218149) (lf 774698303697944592) (lf 15906218149) (lf 15906218149)) (node (lf 125908377215173) (lf 810734797835272222) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241481) (lf 1098994319367241776) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973577) (lf 3457359) (lf 8707800055974254477374) (lf 1140973577)) (node (lf 62125695672337) (lf 9297996761853464100880) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027432133) (lf 1144013269854748712) (lf 14027432133) (lf 14027432133)) (node (lf 132507191861423) (lf 6936777487219280986120) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1253401) (lf 107212047613968) (lf 1253401) (lf 1253401)) (node (lf 11437260579116744491030) (lf 7600869289869380583448) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704470204565) (lf 9297996778346138517550) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 8707709960891962720276) (lf 16846315699) (lf 16846315699))) (node (node (lf 88859811120685952419553314) (lf 918841536971112478) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 68723570810909) (lf 900814488306286620) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 9298113878533520130106) (lf 876647) (lf 876647)) (node (lf 114852675792889672658288700) (lf 7010555472807673069606) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 90117) (lf 141304224719037) (lf 9002803832771928522790) (lf 90117)) (node (lf 127005338427527) (lf 1135014319085289502) (lf 127005338427527) (lf 127005338427527)) (node (lf 103916332548268) (lf 1135001672419213340) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892581) (lf 7822338331533634011208) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432581) (lf 3309861) (lf 7674728336952530599984) (lf 84122371432581)) (node (lf 34637904994347) (lf 900799095143366672) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670170696942895236) (lf 1080950779504033822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 950373883201585212) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398543) (lf 3424597) (lf 9445777905315035807806) (lf 44533509398543)) (node (lf 91882494582086001678942224) (lf 7822338300747308433424) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15906480325) (lf 1144014369366392872) (lf 15906480325) (lf 15906480325)) (node (lf 140203773255855) (lf 7231970428395444469768) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893333) (lf 878304191582781456) (lf 10268893333) (lf 10268893333)) (node (lf 12282388647) (lf 9297978751853001097240) (lf 12282388647) (lf 12282388647)) (node (lf 9003002017000365523092) (lf 9371864819434403758126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 9003056024455457079316) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335435) (lf 115457138711701987074490430) (lf 8781695105466144456742) (lf 1335435)) (node (lf 1400875) (lf 1080971125167358006) (lf 1400875) (lf 1400875)) (node (lf 34638576148527) (lf 927840484519739420) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852597349) (lf 9298239990318203011150) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3522863) (lf 9003074054247129382960) (lf 13624270987)) (node (lf 61026049777679) (lf 9297870661063897497616) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 9297969747952281223198) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 1062977069569114216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3211625) (lf 9445795929609149972560) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 783709901133414424) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071971074416656582) (lf 1144052852273938472) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 70926084202545) (lf 9445669789237164769288) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10478164998020038606868) (lf 819744752580083736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1531963) (lf 7822338305145354944536) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 7822338320538517733428) (lf 5973385241) (lf 5973385241)) (node (lf 9298262528114529304756) (lf 7010555471708161441828) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1220741) (lf 17249067249) (lf 9445534699940041080874) (lf 1220741)) (node (lf 8633913990596238000266) (lf 954876383787122766) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200551768223) (lf 954865381221548060) (lf 140200551768223) (lf 140200551768223)) (node (lf 15369543845) (lf 950362885400789012) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 3506491) (lf 8707718990081450033212) (lf 25840603766799)) (node (lf 96218744414351) (lf 9297933711458680799248) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 7822338308443889827870) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 8560027915313891016712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840616371454885892) (lf 3506545) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661834773) (lf 7379409281792660979736) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448525) (lf 7527091331768779194412) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107241) (lf 7231970431693979353102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 204817) (lf 107213926793244) (lf 204817) (lf 204817)) (node (lf 138001528610995) (lf 783713199668314140) (lf 138001528610995) (lf 138001528610995)) (node (lf 1663131) (lf 9297996782744185028662) (lf 1663131) (lf 1663131)) (node (lf 17248985321) (lf 8781496945983028166692) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 6936777509209513541680) (lf 11208417415)) (node (lf 11611234469) (lf 6715299469142098378768) (lf 11611234469) (lf 11611234469)) (node (lf 1614019) (lf 1080977167783411740) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 950367284923760682) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3408201) (lf 9003056046445689634876) (lf 96217938911371)) (node (lf 62125695688749) (lf 9297969740255699828752) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 819749693805658152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438094895) (lf 8560054936911655288840) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691175943) (lf 3359103) (lf 3691175943) (lf 3691175943)) (node (lf 12685058213) (lf 7600833261072361553944) (lf 12685058213) (lf 12685058213)) (node (lf 1728707) (lf 9371900847131911159852) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 9445471637450629873684) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88255274414894044026257412) (lf 131952334995484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504349) (lf 109955994943516) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 9298113876334496874550) (lf 778319) (lf 778319)) (node (lf 16846315707) (lf 8781713118765142343716) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 548883) (lf 139104127525053) (lf 8707709970787567370278) (lf 548883)) (node (lf 1035927981061849222) (lf 107214866432040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 138551150149804) (lf 837765192095219740) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876131) (lf 9372081006510169096264) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3227943) (lf 9002893910262034235440) (lf 900799099506311300)) (node (lf 26941189316623) (lf 1080943082922541072) (lf 26941189316623) (lf 26941189316623)) (node (lf 6912860231) (lf 6641602572536254922782) (lf 6912860231) (lf 6912860231)) (node (lf 15906726091) (lf 1062965523153518652) (lf 15906726091) (lf 15906726091))) (node (node (lf 5436219409) (lf 3424599) (lf 9445804926912800079934) (lf 5436219409)) (node (lf 97318457409680) (lf 8855364976076177129488) (lf 97318457409680) (lf 97318457409680)) (node (lf 61028331806735) (lf 1080973869248479272) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762365821102) (lf 8781496930589865377800) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269787) (lf 1143993478645309456) (lf 1269787) (lf 1269787)) (node (lf 12819292311) (lf 7600896311467144855576) (lf 12819292311) (lf 12819292311)) (node (lf 680007) (lf 9371900848231422787630) (lf 680007) (lf 680007)) (node (lf 16980549875) (lf 7010510435711887654948) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099734106302) (lf 9003074048749571244070) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 918841538850160698) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69823216705567) (lf 1144013269854748700) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564549) (lf 9372026969911710318676) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758505099) (lf 3162419) (lf 9445831940813982957616) (lf 13758505099)) (node (lf 91277957943850287122137102) (lf 810727101253877776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135164195684672269221896) (lf 7527091324072197799966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 110016382146554406048989228) (lf 1153051255569743955) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 3244397) (lf 9003074085033454960744) (lf 12013707411)) (node (lf 102816485367955) (lf 900803493189877784) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071970524325265550) (lf 7379481350381815316524) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722695729) (lf 9445777875628221857800) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014031999119) (lf 918817891967852568) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576115755) (lf 7822347312344609701912) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 8855364995867386429492) (lf 761883) (lf 761883)) (node (lf 2089207) (lf 8707655926492527198244) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13221666949) (lf 2105597) (lf 8707709972986590625834) (lf 13221666949)) (node (lf 33538393350187) (lf 1144030866671910996) (lf 33538393350187) (lf 33538393350187)) (node (lf 1144019320927797406) (lf 918844280247222300) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047274535) (lf 950356289404665892) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3375425) (lf 8560172059089269456956) (lf 43433863667727)) (node (lf 131403384971407) (lf 6862972500923845558288) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 7822347315643144585246) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167116) (lf 6272640657369000624136) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108257235077) (lf 3309941) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 8855148807692109463576) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948559) (lf 8855274919476792344620) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 9445579720543152078862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 417827) (lf 107214597963804) (lf 417827) (lf 417827)) (node (lf 138001260109995) (lf 900806791724777500) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 9298059833138968330294) (lf 6241820749) (lf 6241820749)) (node (lf 140753999134952) (lf 8707718976887310499876) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 22541666230281) (lf 3244303) (lf 7674692308155511570480) (lf 22541666230281)) (node (lf 103915728511141) (lf 7600743184681767469072) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734412161093) (lf 1135023662652096540) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807456308923179341512744) (lf 1071972721200316458) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6420178585566483398790) (lf 3391821) (lf 9445795918614033694780) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 7600878292670588829712) (lf 3288719377) (lf 3288719377)) (node (lf 12249124504285601153092) (lf 1135001672419213352) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110621361578709332299202606) (lf 7231916385199915925512) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12282175639) (lf 3473791) (lf 12282175639) (lf 12282175639)) (node (lf 16443154597) (lf 6715398552731947221016) (lf 16443154597) (lf 16443154597)) (node (lf 64327135043605) (lf 7822230230848925761582) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 8707655917696434176020) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1026915284114751620) (lf 138551552344092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 68723570860061) (lf 131948911853596) (lf 68723570860061) (lf 68723570860061)) (node (lf 17181671632) (lf 9372080996614564446262) (lf 17181671632) (lf 17181671632)) (node (lf 68727732084797) (lf 9445831934216913190948) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1204357) (lf 9445872513899808129212) (lf 8560145025396877279270) (lf 1204357)) (node (lf 57727112241189) (lf 1080971124630487086) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228341791) (lf 954858784151683100) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 9298113888429124780108) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3162411) (lf 8781587024572645507120) (lf 1138699)) (node (lf 34637770743847) (lf 6346391609265000529936) (lf 34637770743847) (lf 34637770743847)) (node (lf 13490512007) (lf 7527046288075924013086) (lf 13490512007) (lf 13490512007)) (node (lf 15772246187) (lf 1153037515701092412) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 3490139) (lf 9445795923012080205892) (lf 97316511015049)) (node (lf 131953275011216) (lf 9298113855443775946768) (lf 131953275011216) (lf 131953275011216)) (node (lf 100949364644900102929432590) (lf 1135019264605519912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 7674701293364533772296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959644171) (lf 83567380234264) (lf 3959644171) (lf 3959644171)) (node (lf 105015642841255) (lf 9371783742546483036184) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 7527091336166825705524) (lf 1728711) (lf 1728711)) (node (lf 16980549861) (lf 9445480653445977653284) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630585349) (lf 1148555360443678910) (lf 6936768498711723900970) (lf 4630585349)) (node (lf 96218878664843) (lf 1144016568389681187) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911309471) (lf 927841584031383580) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443580645) (lf 950352988990685192) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758734469) (lf 3391797) (lf 9002857882564526833714) (lf 13758734469)) (node (lf 131403519221931) (lf 1080943082922639376) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614661) (lf 9297978755151535980574) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057873069) (lf 7674485120582419595272) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 3244399) (lf 9445831971600308535400) (lf 1220629)) (node (lf 133603213598867) (lf 1080947480969052184) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523155985) (lf 8855220876281263800364) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084153393) (lf 9445831918823750402056) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 104464276177038) (lf 927848735823216664) (lf 104464276177038) (lf 104464276177038)) (node (lf 105016045559979) (lf 8855392002071987912728) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810643) (lf 9298113875234985246772) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 6936777502612443775012) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 9002866885365735079978) (lf 2617319431)) (node (lf 59927477723179) (lf 1144052854756982908) (lf 59927477723179) (lf 59927477723179)) (node (lf 516145) (lf 1135017065582231580) (lf 516145) (lf 516145)) (node (lf 15638257863) (lf 1062965521542905892) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044590043142) (lf 3506497) (lf 9445615774628938547260) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 9371729694952907980816) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302231115) (lf 8855392005370522796062) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 7010510420318724866056) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954846693886673028) (lf 3219847) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 918817891967893528) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 7600959372857044434988) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 8560226076996030562318) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1466531) (lf 109964249595932) (lf 1466531) (lf 1466531)) (node (lf 9224227824150619963546) (lf 1080950779503951900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 8855355989767643299894) (lf 6241755165) (lf 6241755165)) (node (lf 8523833403) (lf 8707800041680603316260) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 79790579942186610048679940) (lf 3293461) (lf 9002857881465015205936) (lf 79790579942186610048679940)) (node (lf 130304812916909) (lf 9371630615761105649680) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681115941660810297348) (lf 1144052852273938460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145191) (lf 950373882396278832) (lf 16175145191) (lf 16175145191))) (node (node (lf 7600842271574581174406) (lf 3359055) (lf 7674728344649111994430) (lf 7600842271574581174406)) (node (lf 62125695672361) (lf 9371765723749927010320) (lf 62125695672361) (lf 62125695672361)) (node (lf 13758980293) (lf 918833285130780712) (lf 13758980293) (lf 13758980293)) (node (lf 132507192058031) (lf 8781442887394336833544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282224791) (lf 878285499884830736) (lf 12282224791) (lf 12282224791)) (node (lf 9002857884217955877012) (lf 9297942723055982067736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 9371765740242601426990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679219) (lf 9445534687845413175316) (lf 7852679219) (lf 7852679219))) (node (node (lf 30239724216359) (lf 819744752982736926) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094009373) (lf 810742494416699420) (lf 4094009373) (lf 4094009373)) (node (lf 2097360) (lf 7822347331036307374138) (lf 2097360) (lf 2097360)) (node (lf 68727329366077) (lf 9002776811174164250662) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1204359) (lf 70927023726655) (lf 8781587019075087368230) (lf 1204359)) (node (lf 26940786647049) (lf 1135014320561684532) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523341879) (lf 819754091852234780) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 9372081008709192351820) (lf 1990819) (lf 1990819))) (node (node (lf 1269899) (lf 3309867) (lf 8781695110963702595632) (lf 1269899)) (node (lf 61027123585067) (lf 7379409277394614468624) (lf 61027123585067) (lf 61027123585067)) (node (lf 1646665) (lf 9371720695450234617886) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 1062965523690389572) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14026940553) (lf 3228003) (lf 9003056057440805912656) (lf 14026940553)) (node (lf 32439284424723) (lf 9372080975723843518480) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912858267791) (lf 1144027563506122792) (lf 114912858267791) (lf 114912858267791)) (node (lf 70926084202601) (lf 8560226073697495678984) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12550627475) (lf 89620398538776) (lf 12550627475) (lf 12550627475)) (node (lf 1499317) (lf 8855337958876459368472) (lf 1499317) (lf 1499317)) (node (lf 1630359) (lf 8855274923874838855732) (lf 1630359) (lf 1630359)) (node (lf 16443547829) (lf 8560054952304818077732) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1122437) (lf 8658083953) (lf 8781442906086034505770) (lf 1122437)) (node (lf 129205167055019) (lf 1080976073842098252) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551866527) (lf 1144014369366392860) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676933) (lf 950352989393338382) (lf 15906676933) (lf 15906676933))) (node (node (lf 112161729937546) (lf 3522871) (lf 9445795913116475555890) (lf 112161729937546)) (node (lf 105015240155279) (lf 6715389541134645952528) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614601) (lf 7822320294045380313118) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091621) (lf 6493992579054663139336) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801155093) (lf 3408241) (lf 9445831974898843418734) (lf 46732801155093)) (node (lf 8929061900174174208146) (lf 6420178589958019465240) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843418185) (lf 8855247897879028072492) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225344864161882050265136) (lf 6494019603950962294798) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 253977) (lf 1135014318682636312) (lf 253977) (lf 253977)) (node (lf 103916399648923) (lf 9372026936926361485336) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 9372080995515052818484) (lf 1728715) (lf 1728715)) (node (lf 2023669) (lf 7231970443788607258660) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8707800044979138199594) (lf 11208302727)) (node (lf 59927477723173) (lf 684626310882066448) (lf 59927477723173) (lf 59927477723173)) (node (lf 1056829) (lf 1080976068271767580) (lf 1056829) (lf 1056829)) (node (lf 16040911015) (lf 950356289807319082) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 3260741) (lf 9002947960054632546364) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 7527082309176361648144) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 9372026940224896368670) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 9445480638052814864392) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087250813060) (lf 3441021) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058227) (lf 6715389545532692463640) (lf 12685058227) (lf 12685058227)) (node (lf 16174948497) (lf 9298077842039919706156) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347153) (lf 6567779561946705330196) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88253503491431971867082756) (lf 113262784528412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094124085) (lf 95660598951964) (lf 4094124085) (lf 4094124085)) (node (lf 2072797) (lf 8855364996966898057270) (lf 2072797) (lf 2072797)) (node (lf 16980598971) (lf 8707908128071660404772) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 79791760605869320014209028) (lf 3178789) (lf 8707718983484380266544) (lf 79791760605869320014209028)) (node (lf 15906349229) (lf 783705503086903312) (lf 15906349229) (lf 15906349229)) (node (lf 125908377247941) (lf 900806791724859422) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145161) (lf 1153037514895786032) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854089) (lf 3490127) (lf 8781587032269226901566) (lf 26939175854089)) (node (lf 3288670225) (lf 9371783738148436525072) (lf 3288670225) (lf 3288670225)) (node (lf 14832771277) (lf 918834384642424872) (lf 14832771277) (lf 14832771277)) (node (lf 140203773485263) (lf 7674647250169005228040) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677910025) (lf 878288798419763216) (lf 1677910025) (lf 1677910025)) (node (lf 11437512784544503578662) (lf 9297969744653746339864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653364932) (lf 9371783754641110941742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 9002857866071852417044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811084653856798556166) (lf 927848736225869854) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 95509714816837451367415836) (lf 918828887084204060) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942183) (lf 9371900854828492554298) (lf 942183) (lf 942183)) (node (lf 114852675792889672121417788) (lf 7674638259462424887334) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 155653) (lf 141304224653533) (lf 9445525690541763067942) (lf 155653)) (node (lf 819750800901554310) (lf 1144021518340046878) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1135011022429913260) (lf 1144008871808172060) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1925349) (lf 9371900862525073948744) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3326245) (lf 8560172052492199690288) (lf 110511187435657)) (node (lf 26941189349391) (lf 918813493921284112) (lf 26941189349391) (lf 26941189349391)) (node (lf 8412670172895966150788) (lf 1134993975837786142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960491) (lf 1044938474622967868) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288473609) (lf 3473749) (lf 8781713133058793504830) (lf 3288473609)) (node (lf 97318524526737) (lf 9298077826646756917264) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906611405) (lf 918836583665713192) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017742) (lf 7674692286165279014920) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893321) (lf 918841536031588368) (lf 10268893321) (lf 10268893321)) (node (lf 12282388631) (lf 9371765728147973521432) (lf 12282388631) (lf 12282388631)) (node (lf 729159) (lf 7822347324439237607470) (lf 729159) (lf 729159)) (node (lf 13724936101522781798452) (lf 6272640672762163413028) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 9003056034351061729318) (lf 1597579)) (node (lf 32438747504683) (lf 1135014320695902262) (lf 32438747504683) (lf 32438747504683)) (node (lf 34638576148511) (lf 954862082686615580) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 9372026966613175435342) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3178801) (lf 9445795912016963928112) (lf 11476885643)) (node (lf 61027123585039) (lf 9371657637358869921808) (lf 61027123585039) (lf 61027123585039)) (node (lf 57729796874249) (lf 9371756724247253647390) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429645) (lf 1099005866588143720) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3422724115) (lf 3309929) (lf 9445804936808404729936) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 810731499300290584) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 936862535504150670) (lf 6641611587432091074604) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856716849) (lf 8707908112678497615880) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 878301993096364056) (lf 1302559) (lf 1302559)) (node (lf 34638710399027) (lf 8855355973274968883224) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973286937) (lf 8855355988668131672116) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 7231916400593078714404) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1351813) (lf 2105599) (lf 7231970447087142141994) (lf 1351813)) (node (lf 8633913991695749628042) (lf 1135020368882270286) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 860289795624386718) (lf 1080966172666970140) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003074085041038983332) (lf 1062965520469164052) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789811215) (lf 3522875) (lf 8781505966376422457404) (lf 43432789811215)) (node (lf 131403384971431) (lf 9371720687753653223440) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 8855355976573503766558) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 8707601867903835865096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190675) (lf 3178869) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299827) (lf 7526983234382605828120) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858316945) (lf 7600878308063751618604) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419363565) (lf 8560136005003482988558) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 303139) (lf 107214061027356) (lf 303139) (lf 303139)) (node (lf 105015911211163) (lf 810734797835190300) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 9371783759039157452854) (lf 2056347) (lf 2056347)) (node (lf 2105589) (lf 9002857874867945439268) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13356032135) (lf 3293449) (lf 8707664940288851722288) (lf 13356032135)) (node (lf 12684992683) (lf 6862873421732043227152) (lf 12684992683) (lf 12684992683)) (node (lf 1630403) (lf 1135020364117164060) (lf 1630403) (lf 1630403)) (node (lf 62129454243913) (lf 950373881993625642) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113810124955787) (lf 3424585) (lf 9445777904215524180028) (lf 113810124955787)) (node (lf 3288719401) (lf 9371756716550672252944) (lf 3288719401) (lf 3288719401)) (node (lf 12249052440094493458500) (lf 837764092583575592) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110621361578709332567834670) (lf 8707628889501600137224) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (node (lf 12685058197) (lf 8855211858086892765208) (lf 12685058197) (lf 12685058197)) (node (lf 1990867) (lf 9298239971626505338924) (lf 1990867) (lf 1990867)) (node (lf 141303419117745) (lf 8707610881700160389140) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 125906229502117) (lf 131948912074780) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860085) (lf 112155286634524) (lf 68723570860085) (lf 68723570860085)) (node (lf 1040479) (lf 9371900852629469298742) (lf 1040479) (lf 1040479)) (node (lf 16846250171) (lf 9003074047650059616292) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131228) (lf 8781496947082539794470) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 112163272884264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 900815587817930780) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 7822347340931912024140) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3260711) (lf 9445615768031868780592) (lf 900803497552822404)) (node (lf 61026184060967) (lf 1134986279256293392) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181895) (lf 6715389548831227346974) (lf 5302181895) (lf 5302181895)) (node (lf 15906726059) (lf 1062952873400983612) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956873) (lf 3490135) (lf 8707800059272789360708) (lf 9731956873)) (node (lf 131953275027628) (lf 9298086833846011674640) (lf 131953275027628) (lf 131953275027628)) (node (lf 100949364644900102929465414) (lf 1144024264971190312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762097385646) (lf 9002857859474782650376) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3959660571) (lf 1144021517400522768) (lf 3959660571) (lf 3959660571)) (node (lf 16577454263) (lf 7822257240352062128152) (lf 16577454263) (lf 16577454263)) (node (lf 974919) (lf 9298239972726016966702) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 7674593222366639472676) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1089541) (lf 1153061709118619838) (lf 9445795906519405789222) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 954870335869190202) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823216672815) (lf 837769590141796380) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852564517) (lf 9372081013107238862932) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758734475) (lf 3195187) (lf 7674692309255023198258) (lf 13758734475)) (node (lf 97318524510375) (lf 837748699420753936) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135754491495030974873608) (lf 7600878300367170224158) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 110016824868412175078228012) (lf 1153051261139943532) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013723795) (lf 3342701) (lf 9445795942803289505896) (lf 12013723795)) (node (lf 133603213615283) (lf 918817891967795224) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 7527055302971760164908) (lf 1712209) (lf 1712209)) (node (lf 70926084186161) (lf 8781713103371979554824) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 87421510402190) (lf 918817891968114712) (lf 87421510402190) (lf 87421510402190)) (node (lf 94905178124558541550665754) (lf 8855364980474223640600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 680011) (lf 9298086853637220974644) (lf 680011) (lf 680011)) (node (lf 2023655) (lf 8781442902787499622436) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221798021) (lf 17249050865) (lf 8781496949281563050026) (lf 13221798021)) (node (lf 59926672416811) (lf 1135039060579942512) (lf 59926672416811) (lf 59926672416811)) (node (lf 4228358193) (lf 927851479636181020) (lf 4228358193) (lf 4228358193)) (node (lf 7449927719) (lf 950357388916310052) (lf 7449927719) (lf 7449927719))) (node (node (lf 81604190059559036492267526) (lf 3408193) (lf 8707746011679214305340) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 7822203192758487072784) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044949476249747592) (lf 8855364983772758523934) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298240007368016167084) (lf 6494001586253917896712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 9297870665461944008728) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448465) (lf 9297996777246626889772) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074417) (lf 8781505941087655018510) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1351843) (lf 102265520603164) (lf 1351843) (lf 1351843)) (node (lf 7010609527555859234970) (lf 918821190502694940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 9371846809433940754486) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 7674728330355460833316) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133852274697) (lf 3293455) (lf 8560136023695180660784) (lf 40133852274697)) (node (lf 11879686309) (lf 7822104113566684741648) (lf 11879686309) (lf 11879686309)) (node (lf 55531042054213) (lf 1144030862041055260) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282128667113555558440) (lf 1098994318964588586) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600770206283894702214) (lf 3440973) (lf 9003083068043453907004) (lf 7600770206283894702214)) (node (lf 7583703087) (lf 7822239221555506102288) (lf 7583703087) (lf 7583703087)) (node (lf 12249124504285802504260) (lf 1144008871808172072) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140203907735787) (lf 7674638242969750470664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546515) (lf 3506559) (lf 10671546515) (lf 10671546515)) (node (lf 16443154581) (lf 7527055291976643887128) (lf 16443154581) (lf 16443154581)) (node (lf 102762974726248130400632900) (lf 8855247898978539700270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464106941382832) (lf 9445525680646158417940) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1026919682161262724) (lf 139648916504604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094074925) (lf 138546786926620) (lf 4094074925) (lf 4094074925)) (node (lf 1802448) (lf 9371846811632964010042) (lf 1802448) (lf 1802448)) (node (lf 70926889558125) (lf 6494019617145101828134) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1335429) (lf 9335178535360133824700) (lf 8707745999584586399782) (lf 1335429)) (node (lf 26940786663433) (lf 1135014320159031342) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341883) (lf 1080959575597105180) (lf 8523341883) (lf 8523341883)) (node (lf 1925315) (lf 9371900864724097204300) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3195179) (lf 9002947953457562779696) (lf 2885804043)) (node (lf 25841409253391) (lf 6420178585559972954128) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503843527) (lf 7600833264370896437278) (lf 15503843527) (lf 15503843527)) (node (lf 9224444023324234301610) (lf 1044951124778221630) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 3318163) (lf 9445804930211334963268) (lf 114908697059465)) (node (lf 1466419) (lf 9371900831738748370960) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 1144026463994478632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084202605) (lf 8560145008904202862600) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671579283) (lf 107212584484888) (lf 10671579283) (lf 10671579283)) (node (lf 100617327796375) (lf 7527172385566955733016) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023635) (lf 7600878312461798129716) (lf 2023635) (lf 2023635)) (node (lf 16980549845) (lf 6494019616045590200356) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483200005) (lf 2105473) (lf 7674638261661448142890) (lf 2483200005)) (node (lf 129204361732267) (lf 1144021520219095098) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866551) (lf 954863182198259740) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241477) (lf 950373879711924232) (lf 15638241477) (lf 15638241477))) (node (node (lf 94567664795780) (lf 3359031) (lf 9445579740334361378866) (lf 94567664795780)) (node (lf 105015240155303) (lf 1143993478645350416) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147973) (lf 9371765731446508404766) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 7674512142180183867400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 3285391) (lf 9003083094431732973676) (lf 46731190509587)) (node (lf 6863008549520194945170) (lf 1134990677302804504) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434569) (lf 9297942734051098345516) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 6936714440123032567822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 855771350710796430) (lf 954870333587488792) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105016045559963) (lf 9298113859841822457880) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810635) (lf 9371900851529957670964) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 9002812838871671652388) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617368583) (lf 3227907) (lf 9445588743135569625130) (lf 2617368583)) (node (lf 33538393350181) (lf 1144052856904466556) (lf 33538393350181) (lf 33538393350181)) (node (lf 8657559601) (lf 1144024264971190300) (lf 8657559601) (lf 8657559601)) (node (lf 15638257831) (lf 1153037514090479652) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3522881) (lf 8560226102284798001212) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 6715425569931664982032) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181295691) (lf 9298113863140357341214) (lf 7181295691) (lf 7181295691)) (node (lf 9298240007367613317292) (lf 7674593206973476683784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087250813074) (lf 3375485) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11363464594523139899412) (lf 1080947480969150488) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14027432081) (lf 8855337969871575646252) (lf 14027432081) (lf 14027432081)) (node (lf 141303419347177) (lf 8707800029585975410702) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1351717) (lf 112161125400604) (lf 1351717) (lf 1351717)) (node (lf 9224218816401005428890) (lf 1134993975837704220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369885) (lf 9298077847537477845046) (lf 8389369885) (lf 8389369885)) (node (lf 17114833147) (lf 8781587017975575740452) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 79791760605864921497911300) (lf 3424537) (lf 9445579739234849751088) (lf 79791760605864921497911300)) (node (lf 15906250925) (lf 711647907975233552) (lf 15906250925) (lf 15906250925)) (node (lf 97926681115943859833552900) (lf 774706000279437342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257865) (lf 1044951123838697520) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842271574514024582) (lf 3408207) (lf 8560172060188781084734) (lf 7600842271574514024582)) (node (lf 3288702993) (lf 7822257235954015617040) (lf 3288702993) (lf 3288702993)) (node (lf 15906480331) (lf 1080962874132037672) (lf 15906480331) (lf 15906480331)) (node (lf 140203907735759) (lf 9002803816279254106120) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159239) (lf 89619861569552) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 9371729699350954491928) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 7379535394676855488558) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 7674692292762348781588) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628540203047) (lf 878301993499017246) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107757) (lf 819749693805658140) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 9298086856935755857978) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 6567833615037838524454) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1335431) (lf 115457138711704186634747998) (lf 9002947947960004640806) (lf 1335431)) (node (lf 57727649128485) (lf 918841538581725238) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228243487) (lf 837768490630152220) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 8855392031758801862734) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1400971) (lf 3326251) (lf 9003056039848619868208) (lf 1400971)) (node (lf 61026049810447) (lf 7526983229984559317008) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259986953) (lf 9297942726354516951070) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930661) (lf 1153037516237963332) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14027202705) (lf 3309923) (lf 9445777915210640457808) (lf 14027202705)) (node (lf 63225878470707) (lf 711652306021744664) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967695) (lf 1080980466318344232) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 8707800026287440527368) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627467) (lf 774708756306296856) (lf 12550627467) (lf 12550627467)) (node (lf 1499289) (lf 9298059816646293913624) (lf 1499289) (lf 1499289)) (node (lf 2023575) (lf 9297996781644673400884) (lf 2023575) (lf 2023575)) (node (lf 16443416757) (lf 8707628904894762926116) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10000343173) (lf 8658067569) (lf 9002803834970951778346) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1135019269370642508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 105015642808479) (lf 900822184887795740) (lf 105015642808479) (lf 105015642808479)) (node (lf 15906676901) (lf 950349691261059092) (lf 15906676901) (lf 15906676901))) (node (node (lf 112161729888388) (lf 3359035) (lf 9445831941913494585394) (lf 112161729888388)) (node (lf 131404458762415) (lf 6862963493724590800912) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147913) (lf 8855337962174994251806) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823949) (lf 6936714436824497684488) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190509573) (lf 3441009) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929061901273685835922) (lf 6641539518842936737816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 9297969755648862617644) (lf 44535388905489) (lf 44535388905489)) (node (lf 111225898279995991998988336) (lf 6936768483318561112078) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 253969) (lf 89620801110044) (lf 253969) (lf 253969)) (node (lf 138001394393267) (lf 9372080980121890029592) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 7527109351664846848054) (lf 2056403) (lf 2056403)) (node (lf 17249001705) (lf 7674692301558441803812) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 8781587021274110623786) (lf 13355786375)) (node (lf 103915728511147) (lf 6346364587667236257808) (lf 103915728511147) (lf 103915728511147)) (node (lf 1056817) (lf 1135019264605519900) (lf 1056817) (lf 1056817)) (node (lf 16577781927) (lf 950357389318963242) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 3293509) (lf 9445669817824467091516) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 7600869285471334072336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893197963) (lf 9372080983420424912926) (lf 13893197963) (lf 13893197963)) (node (lf 62129856700463) (lf 6494019600652427411464) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 12148170917) (lf 6862963498122637312024) (lf 12148170917) (lf 12148170917)) (node (lf 8855378520966094717072) (lf 9371864818334892130348) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419347121) (lf 6936714443421567451156) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88255274414894044227608610) (lf 116559171977244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094124077) (lf 98959536488476) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 9298086854736732602422) (lf 14832804045) (lf 14832804045)) (node (lf 17114816755) (lf 8781695104366632828964) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 84122371432583) (lf 3195173) (lf 8781505959779352690736) (lf 84122371432583)) (node (lf 8707709976289488486564) (lf 810727101253779472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670172896167502018) (lf 918821190502776862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080992019110461640) (lf 846774592051052594) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898505) (lf 3539279) (lf 9445669818923978719294) (lf 44531361898505)) (node (lf 7583703081) (lf 7822320286348798918672) (lf 7583703081) (lf 7583703081)) (node (lf 15906513101) (lf 927841584031383592) (lf 15906513101) (lf 15906513101)) (node (lf 140203773485231) (lf 8560090965708674318344) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677893641) (lf 878300893047848976) (lf 1677893641) (lf 1677893641)) (node (lf 11437512784544503578646) (lf 7527091320773662916632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990909030104334484) (lf 9371846805035894243374) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 9445579723841686962196) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120682653817520134) (lf 954870333990141982) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103916399665325) (lf 927836086473162780) (lf 103916399665325) (lf 103916399665325)) (node (lf 942187) (lf 9298239979323086733370) (lf 942187) (lf 942187)) (node (lf 114852675792886373586534460) (lf 8560081975002093977638) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))))) (node (node (node (node (node (lf 548869) (lf 141304224653501) (lf 8560090982201348735014) (lf 548869)) (node (lf 1035927981531652258) (lf 107213926793256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 138551150198964) (lf 810743593928343580) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990885) (lf 9298239987019668127816) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3162407) (lf 8707746005082144538672) (lf 684626317392527492)) (node (lf 61026184060971) (lf 927820693310242832) (lf 61026184060971) (lf 61026184060971)) (node (lf 1630279) (lf 1144001175226744862) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1044951124644003900) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957257) (lf 3490133) (lf 9445795919713545322558) (lf 5435957257)) (node (lf 132503030849709) (lf 9371864802941729341456) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 1135009369000722472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9372026984762366017710) (lf 8560136001704948105224) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268876937) (lf 1080971122617221136) (lf 10268876937) (lf 10268876937)) (node (lf 16577388723) (lf 7379535382582227583000) (lf 16577388723) (lf 16577388723)) (node (lf 974937) (lf 9298086850338686091310) (lf 974937) (lf 974937)) (node (lf 13724904574675183108148) (lf 6494001601647080685604) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 9445777892120896274470) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1144021519950659638) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823216705591) (lf 1080962874132037660) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258149) (lf 9372081009808703979598) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3211569) (lf 9003083061446384140336) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 774698303698042896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745161) (lf 6863008537417445982238) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 1153049062116687976) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 3342697) (lf 9445831958406169002064) (lf 10134659219)) (node (lf 102816619602099) (lf 819738698689249304) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071971074416656526) (lf 6715398563727063498796) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 70926084186217) (lf 8781695088973470040072) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4228112399) (lf 878304192119652376) (lf 4228112399) (lf 4228112399)) (node (lf 34638710399019) (lf 9298077831044803428376) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 9298077846437966217268) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 7674638258362913259556) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1613957) (lf 17249067249) (lf 7674692304856976687146) (lf 1613957)) (node (lf 1417261) (lf 1144027568137027662) (lf 1417261) (lf 1417261)) (node (lf 1144019321196298414) (lf 1135009369000722460) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1892455) (lf 1153037513016737812) (lf 1892455) (lf 1892455))) (node (node (lf 43433863553039) (lf 3244349) (lf 9445588753031174275132) (lf 43433863553039)) (node (lf 105015105904783) (lf 6641611572038928285712) (lf 105015105904783) (lf 105015105904783)) (node (lf 1044949476249747652) (lf 9298077834343338311710) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 8781388844198808289288) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235091) (lf 3228021) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 7600770210677578252312) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 8855256905078282829868) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 8707709957593427836942) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 319523) (lf 98966985670684) (lf 319523) (lf 319523)) (node (lf 138001528610987) (lf 819741997224149020) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126020867216195738) (lf 7527172402059630149686) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2007273) (lf 9445579732637779984420) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1122313) (lf 3326217) (lf 7010609521500759752752) (lf 1122313)) (node (lf 130304812884139) (lf 7379382255796850196496) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663171) (lf 1144027563506122780) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 1044951123436044330) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938911367) (lf 3490121) (lf 8781713131959281877052) (lf 96217938911367)) (node (lf 26941189333009) (lf 6863008529720864587792) (lf 26941189333009) (lf 26941189333009)) (node (lf 12249124497688531386436) (lf 954857684640038952) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110620845065368920025317422) (lf 6936768480020026228744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671562903) (lf 3408255) (lf 10671562903) (lf 10671562903)) (node (lf 16443220149) (lf 9297933715856727310360) (lf 16443220149) (lf 16443220149)) (node (lf 1728659) (lf 9372026947921477763116) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 6936768486617095995412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 810742502000967812) (lf 131954482479132) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 33539064438813) (lf 113254932480028) (lf 33539064438813) (lf 33539064438813)) (node (lf 778271) (lf 9298239977124063477814) (lf 778271) (lf 778271)) (node (lf 9372081034555501134010) (lf 9445795905419894161444) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 1106053) (lf 9445872513900345131196) (lf 9002857875967457067046) (lf 1106053)) (node (lf 26940786663461) (lf 131954482479144) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228341815) (lf 918829986595848220) (lf 4228341815) (lf 4228341815)) (node (lf 1990887) (lf 9371873843126332932172) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609030) (lf 3309863) (lf 8560226095687728234544) (lf 900803498022609030)) (node (lf 61027123601455) (lf 1143993478645252112) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893181639) (lf 6862963501421172195358) (lf 13893181639) (lf 13893181639)) (node (lf 16040943787) (lf 1098994320172548156) (lf 16040943787) (lf 16040943787))) (node (node (lf 11879456911) (lf 3359067) (lf 9003056050843736145988) (lf 11879456911)) (node (lf 1080961229026328720) (lf 9371873810140984098832) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 100948774286038799349235726) (lf 954875276826345512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372022478413690945710) (lf 9445579717244617195528) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3959676955) (lf 83565232750616) (lf 3959676955) (lf 3959676955)) (node (lf 12282290327) (lf 8855274908481676066840) (lf 12282290327) (lf 12282290327)) (node (lf 974871) (lf 9372026949020989390894) (lf 974871) (lf 974871)) (node (lf 16443662517) (lf 8560036937906308562980) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409359877) (lf 1153061709118554302) (lf 9003083055948826001446) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1080971125435793466) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 69823216672799) (lf 900819985864507420) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778560549) (lf 9372081028500401651824) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611021445) (lf 3227955) (lf 8560136024794692288562) (lf 11611021445)) (node (lf 105015240155307) (lf 900799095143464976) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485877768) (lf 7822239229252087496734) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091627) (lf 6124958618387998687240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013756563) (lf 3162479) (lf 9003083092232709718120) (lf 12013756563)) (node (lf 102816619585683) (lf 927825091356753944) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 7600842279266732589100) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 9003074032256896827400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 104464276209814) (lf 918841536568459288) (lf 104464276209814) (lf 104464276209814)) (node (lf 94905178124558541550600218) (lf 9298086838244058185752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 9371873829932193398836) (lf 1007691) (lf 1007691)) (node (lf 2023607) (lf 9002803831672416895012) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1105927) (lf 2105585) (lf 9445579735936314867754) (lf 1105927)) (node (lf 33538124898341) (lf 1144046257687216240) (lf 33538124898341) (lf 33538124898341)) (node (lf 516157) (lf 954873077803057180) (lf 516157) (lf 516157)) (node (lf 16040927463) (lf 950362886474530852) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723237347941498886) (lf 3440961) (lf 8781532987974186729532) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 8855220860888101011472) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044949476249731208) (lf 9298086841542593069086) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8855504637150434525356) (lf 6567788562548890320904) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283269) (lf 3449251) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299813) (lf 9371657641756916432920) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595473) (lf 9371783753541599313964) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 7674728318260832927758) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1368227) (lf 107214866432028) (lf 1368227) (lf 1368227)) (node (lf 9224227824150620029098) (lf 927828389891653660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 7600977392753112088630) (lf 6241820701) (lf 6241820701)) (node (lf 8523849851) (lf 8707745998485074772004) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 40134926016521) (lf 3227925) (lf 8707709976285125509168) (lf 40134926016521)) (node (lf 130304007577765) (lf 8855121781696298680336) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734412128261) (lf 1135039055815114780) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960348811304) (lf 1153037514493132842) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600842263877932630150) (lf 3457357) (lf 9445804925813288452156) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 8855256889685120040976) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432139) (lf 810743593928343592) (lf 14027432139) (lf 14027432139)) (node (lf 132507192090799) (lf 8560081958509419560968) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159251) (lf 3539327) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460757) (lf 7600842268271616311320) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 9371756733043346669614) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818463007429755056) (lf 6936777493816350752788) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8412526040113556504708) (lf 139651063988252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 139646432772124) (lf 4094074909) (lf 4094074909)) (node (lf 2097372) (lf 7822338323837052616762) (lf 2097372) (lf 2097372)) (node (lf 70926889558077) (lf 6936741474914936373286) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 1597573) (lf 9445872510601273245884) (lf 8560226090190170095654) (lf 1597573)) (node (lf 57727649128487) (lf 1144021519413788718) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309039) (lf 1135002771930857500) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 9298239989218691383372) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3244331) (lf 9445669811227397324848) (lf 5033517067)) (node (lf 61026049810471) (lf 6641539514444890226704) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893165191) (lf 8855211861385427648542) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 1062965523287736382) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559503) (lf 3514795) (lf 8707908152260916215888) (lf 114910844559503)) (node (lf 32439284441139) (lf 9298239956233342550032) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 1080977167783411752) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946257) (lf 7674728314962298044424) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579275) (lf 734173610880778264) (lf 10671579275) (lf 10671579275)) (node (lf 135801968418983) (lf 7600959361861928157208) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728663) (lf 8855256909476329340980) (lf 1728663) (lf 1728663)) (node (lf 16980549813) (lf 6936741473815424745508) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630683653) (lf 70927023841393) (lf 8560081977201117233194) (lf 4630683653)) (node (lf 102815948431499) (lf 954875282128011340) (lf 102815948431499) (lf 102815948431499)) (node (lf 105015911243935) (lf 1080963973643681820) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241445) (lf 1044951121154342920) (lf 15638241445) (lf 15638241445))) (node (node (lf 112159850840196) (lf 3408183) (lf 8707718984583891894322) (lf 112159850840196)) (node (lf 97318524477583) (lf 6420241635954756255760) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 9297996769550045495326) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190542357) (lf 3342703) (lf 9445804952201567518828) (lf 46731190542357)) (node (lf 8929061901273753084066) (lf 1143997876691763224) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523123217) (lf 9371729710346070769708) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279995991999184976) (lf 6494001589552452780046) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2080612369) (lf 1080971123154092056) (lf 2080612369) (lf 2080612369)) (node (lf 138001528627387) (lf 9371900836136794882072) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056413) (lf 9298239976024551850036) (lf 2056413) (lf 2056413)) (node (lf 17114783927) (lf 9445534696641506197540) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 7674728333653995716650) (lf 9597689991)) (node (lf 59926672416805) (lf 684626310076760080) (lf 59926672416805) (lf 59926672416805)) (node (lf 1056831) (lf 927853678659469340) (lf 1056831) (lf 1056831)) (node (lf 16577847527) (lf 950352991003951142) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 3547567) (lf 8707800054874742849596) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 6862999522521609830416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214667) (lf 9371900839435329765406) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716799950764785684) (lf 1143997876691861528) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16174948553) (lf 9298059827641410191404) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 8781587005880947834894) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 24741763391493) (lf 112163272884252) (lf 24741763391493) (lf 24741763391493)) (node (lf 9224227823600260169882) (lf 1144001175226662940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 9371864823832450269238) (lf 1810645) (lf 1810645)) (node (lf 16980599027) (lf 9002947946860493013028) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79791760605869319544422404) (lf 3375389) (lf 7231979457584931782704) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 79167521783824) (lf 12684992677) (lf 12684992677)) (node (lf 117111747322053) (lf 783713199668396062) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145189) (lf 1062965522348212272) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 3440975) (lf 8560226103384309628990) (lf 1187857)) (node (lf 7583703085) (lf 8855274904083629555728) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323589) (lf 1135006070465789992) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735727) (lf 9445525674049088651272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6715326495144419672198) (lf 79169333723152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 7527082313574408159256) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 7822257252446690033710) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 8560136008302017871892) (lf 16577880243) (lf 16577880243))) (node (node (lf 88858040197222780681601030) (lf 878304192522305566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8389107741) (lf 837764092583575580) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 8855392020763685584954) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 6936768496512700645414) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1597575) (lf 115457138711704186634616894) (lf 9445669805729839185958) (lf 1597575)) (node (lf 57727112224777) (lf 927848737836482614) (lf 57727112224777) (lf 57727112224777)) (node (lf 8523341871) (lf 900818886352863260) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 9298113889528636407886) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3359023) (lf 9445777897618454413360) (lf 1663115)) (node (lf 34637770711055) (lf 7822131135164449013776) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874309) (lf 9371729702649489375262) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 1062965524495695952) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114910844559497) (lf 3342691) (lf 8781713142954398154832) (lf 114910844559497)) (node (lf 92484965266054652776169490) (lf 83565568294936) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 1135039055815114792) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 8781587002582412951560) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 837756402512576650) (lf 878296495538143256) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1482905) (lf 9371846792941266337816) (lf 1482905) (lf 1482905)) (node (lf 135254024700054) (lf 9371783757939645825076) (lf 135254024700054) (lf 135254024700054)) (node (lf 139104664461525) (lf 8781415881189735350308) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074084997) (lf 17249067261) (lf 9445525692740786323498) (lf 11074084997)) (node (lf 8633913991695816810658) (lf 1144026466477916236) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551833775) (lf 918836583665713180) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443547845) (lf 950352989795991572) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161729937540) (lf 3391803) (lf 7231979464182001549372) (lf 112161729937540)) (node (lf 131403519221903) (lf 7379472327789397770256) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 9298059819944828796958) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823917) (lf 7010501413119470108680) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 6715326495137909162008) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 9371756731943835041836) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279995991730552880) (lf 8707655914397899292686) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 237593) (lf 107212987154460) (lf 237593) (lf 237593)) (node (lf 105015911276715) (lf 86864103194652) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 7600896327959819272246) (lf 1728667) (lf 1728667)) (node (lf 2105591) (lf 8560136017098110894116) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 8781713122063677227050) (lf 11208351879)) (node (lf 11879686315) (lf 6420151563962208682000) (lf 11879686315) (lf 11879686315)) (node (lf 1441222253663977520) (lf 1144026463994478620) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 15503777959) (lf 950362886877184042) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124972175) (lf 3342661) (lf 8707908141265799938108) (lf 113810124972175)) (node (lf 1450033) (lf 7822230214356251344912) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 783720896249823272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 6936741458422261956616) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691192343) (lf 3506557) (lf 3691192343) (lf 3691192343)) (node (lf 12148170901) (lf 7379472332187444281368) (lf 12148170901) (lf 12148170901)) (node (lf 696403) (lf 9298086849239174463532) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 8560027921910960783380) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88255274378863047984037892) (lf 116561319460892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124061) (lf 100059182333980) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 9371873831031705026614) (lf 16980353237) (lf 16980353237)) (node (lf 17114816747) (lf 9003056033251550101540) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 110510650499207) (lf 3227941) (lf 9002866888664269963312) (lf 110510650499207)) (node (lf 1433647) (lf 819734300642738192) (lf 1433647) (lf 1433647)) (node (lf 7822338331541218279556) (lf 927828389891735582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 950362887414054962) (lf 1925227) (lf 1925227))) (node (node (lf 3288473615) (lf 3375445) (lf 8707908142365311565886) (lf 3288473615)) (node (lf 62125695639569) (lf 9298059812248247402512) (lf 62125695639569) (lf 62125695639569)) (node (lf 130306960629957) (lf 1080963973643681832) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 9445534681248343408648) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573011789929414664) (lf 819744752043212816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 7600878297068635340824) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098999269653364884) (lf 7822338317239982850094) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 9445615752638705991700) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88859811120685952352403462) (lf 1080971123556745246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100906021045) (lf 954857684640038940) (lf 139100906021045) (lf 139100906021045)) (node (lf 876611) (lf 9372026955618059157562) (lf 876611) (lf 876611)) (node (lf 141304224768237) (lf 8707655927592038826022) (lf 141304224768237) (lf 141304224768237)))))))
set_option maxRecDepth 524288 in
private def p32361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x214476081c5006a076c4408935129218b42fd822b0bfa1e122fdc8511d8218b40e2800903f617ec32587891e3615ac3188f17008e46e28e2c8511d8218b47768255038a3c743f98683229e47dc115872d012a3c8c8fe8eb2a367214476081c51dda3c1412a803503b621fc4a6892b0c5a46cc347868d238a47da8d9cf0510a23b040e28eed04aa00d40ed887f129a24ac316809d048609141348f1d0fe647dc16491b2a3ef3c7478f91470d531a0435451f190a23b040e28eed04aa3b541d191f523623b828f4c893110e074c4288ec1038a0dd48f4838103ee17e43268f130012015478f8eb323e208ac770868f0596028412283b923dd47c60e988511d82091c12a82491e0a3b8404e83b9059608f2212ced51dda074c4288ec1084a0cd48fb88511d820e8c0e291f123eb224c4438229044e17e400481faa3630efc8d94cef8746214476081c5232647c2212c8931daa3bb40e988511d82071401080130052048c097812d02563ad401a8cef23ea0cdc30386130ee21ddc3ba8f210c5a0d4c0f0887f1102253449a892b129247e4212824323623c141338f1d23fe1e243f48406a3ff2144760862d1c6a15a42b58f170906121425a84e11e361cac35551b190a23b041a9862d04d23c743f991b10d5947ee78b84ff090910964288ec1006a07141a9862d03c2220449a894910e2224c4438eed1dc2472c114822b0c96193400480951e363c7c0fb8eb3084a47ec782827d23721e241f58142a3f721447608035038a0d4c31681e110fe2534495827b1e3a47ec8a7840f0fda3c4c79191fd85a6252a8fdc72d19171f2479144259a4a0b4c7898425035e322a8fcc8511d82091c12482431dc147d64288ec123ea47de12a824922f147d61d188511d82071411491f099df21447608893110e3b5477681c50bf207e40fd800900aa3acc67783a319e247c677083bf23d70ee48f78f1299e30714124822699df19fc4288ec102563ad4096812f00423bb40e983370eea3c841a991eb1e3a33bc67891f11dc21a1478f82d31e2610940d78c78a3d719fc34191eb23e7091477051f1858e090c789826723df113478251ed8e221b2a8f5c6830d023b841658f1ea3d3214476081c506ea0e0c76a820f03f1479e3168627233e3c828f2c361070a04b419c51e38c4e467a8f0c213233d477e3bb859ea3bb1d0c33e51db8f8e3c828e9d1d31e2d4766032820aa3af0e0c0e787750f760ce400d812d0416475632f859ea3a72144760834706923ad479091d1809635f28e7c33f039e21447608f05226a0d041a78efb1e420e0c3ba9140a39b06740cd802aa3970724443889303f6002411551c9912e215c07951c78d0a3c7a8e2c7f31e39470e161805f0482183410651c18eea3c828dfc1c704fe07e40fd837700aa3c4c1638eb2a37b192438f8668a3771a442e34801901620048a251b98ad215ac78b91b788c646d6281848488eb1184315856b08e913fe27f84f10b8d46ce2268f1291572544455494b904e111a42dc7890286216c4a551b18f1213848d84817859e3c4a407c80f0b6e205a428c2771e0a214422c8eeca36315a42b584851e2d46be2318484a35b01942cf51ab8c9e19f246dc8db235324d44a4427786c60734022827703cd469e02f8208a34b19040e6836b03d1468e3e28f22a3432544443519b839a091c8cd519f8f8e3c6a8cec1cd009a190c0f6519b808a079a8ccc1cd0c8201140f65177a2ee221a42bc8571115465e23280610a42465632c8498a2f345e477051938d0608a28c8c6cb231f1a2434585c6a31b221c4a888a4a30f0ee48c3518b914a0c0a428c26d10a145d64a98894863f049418f42a190121b3214fc2931dc209fc150829f22e94626231804d0c8612028c3c68d0485216e42d8872a30b254444949459112254c4564851808a460c78b81cd03ce07ac19f836906ba0dac1b186050c3e18f475a8efb1e423c1478e81250ad6072c3b987f30f12251442888ab064a0e8c1d483a51dc23c4c157823ea3070734026864303d5460602280b4a2ff253443f517d8c5200d40f1517b8d26029c121517987723c128bbc851124219a28baceb31e3e02848b9c68f048145c62eb85ec8da31b4430286d481e7072402a829503f503c6078801901e544d67608f05069a3ad27bbcf77226a44ac38a91329eef44d48974f5f9eee3d7c1a88fbe9eef0d3c1a98f76a277014c32581fa9e33118401c847508e23c6424f856b1d693c66790849f1e3144d689a87270e2644ea89ad1350e3644e28b7ced51dda0a04770516d8ab217b28b5c765062145a618082eb16e1459e2b0859e9d87085c1078ec2a2cb213c2f75163858a458225ac4b50b3d45863478708a2bf1a44120515d87aa456e3f287e30c3937b60cb802a83fb192c0fe4d7d88c615e431f84848ce32564480466f8ce217d433748fb89a6139242fc85f11f535d66be8d75088637b26bec437087635f28accdfb088635da8abc48f0a51455624785470a49454e3f0882ea2a31544386c5d90bd51c2e347824487c71c34306870a879f06341f183ac879b0f3c2e283cca29f1a0c35446c58c921a1437346b58d6a1b1430e46c78d6e1b1c30e514d833206ba8a5c40f062e0df28a4c71d0e2e437a8a3cf1f1e3a1c6477651458136027c2e3514383920a6c1d38228a28304ac19c513f838a077a89ec043016d) (ReplayFast.packedGroup 6 0x3b0471a824f04b63b8478e83cb066702f40a1c4f50a0a171a091c8511d8204ac75a803504ba0ccc195812f024600a400983a3038a38d48bd8f05226a461c78e81a1236a3c8431c88730fd21f6c1fd88c7129a21fc43781e3028618bc2b491fa90e721447608035038a1e8c3e385691e36050c313887303c6245444151b590a23b0401a81c50c5a078c440893510e205048d8c1790741461e095885122f644d47828eb504ba0e8c76081c522fa21fc4a688c7230e3c843f981a107f5461e095885122f644d476081c51d6a45f443f894d12563c144288ec10c5209743e387c51e363c8c39387f1229e114477083bf1e2545ee4288ec102563ad401a825d0656006c1d1823b03a6071471a85fb07720ec47708f13053e100c1a98f2112923c748c98897129a21fc0ef87c71e36475c678c2131da9252613986a99012102a201c8511d8207140f1887b12a2224c8c98229044e3c74342809504e63c7c75982bf1a490a7e13f82930513081476a425d8476074c4288ec1038a0a7c3548cf1066e0cd430386190ee21dd4009812b1e423ad4316803506a6078c43f8881129a24d4495894905123c14201840704ba09cc3f48ee11e3a1e2434185690ad61ab48c38f16851308ec4288ec1053e074c67883370eea3c8419a812b1d6a0d4c354828899e30a7c11d8cf104e2100a678c38119df3c4c2278f048d530a7c11d81d310a23b0412383291dc2093c3544329848e0ca4354c4031e090ca64288ec104b60ca214fc23b03a62144760835b1e0a0a7c127825b1dc20ca678e809d0d1a33ba14fc8511d820d84790862d06be3ad401a835b1e0a0cfc11d81d3038a078c43d8951110e224c6788329067a0dd41c083831e263b543548ee104be0274677823d053e1a3c1588f1f1d6619344a5c05503fd1aa614983a70452089c2fc800903fd0ca64288ec1038a18b419f803503c6220449a887103a6048c09783290d5206840a146a98052004c0108e350ad215ac78b894b1dc20684354494b84be33bc8bd86050d22121428085c68d5315ac78b88511d820714316803503c621fc4a688c7125646c431a863b1e363c743f9914f07f61aa439383a71e3e3c8c78982bd129546c62b58f170ad200a400988511d8218b424291b909c23c743f986830d59461e270848499e30d84790833f06be3ad41ad8f05051208ea677c25f04851aa638986a885131dc4309860710a23b040e2862d006a078c440893512921e143c387e90fde1fcc2b58f231e3a3c5c3ae85030d9508ee0e988511d8238d47768289041e087476a8f1b07061954105801b00ca018c11d91df067912d6230856b08e508ee77688511d820a241078ed50706074c10e8f1b0caa082c02f8eb300c6019400f801b040e09fc0e28e350746477c19c833f06be0d6c1b08eb51e0a3c8401a862d0676095477081e3047621ec30e89510c62224c6778f1c867707141248095044e225c4a6887f03c50a2677681d305120e0c19d83a3230e3b8425a820b10a23b04307865b0caa3c7c78d862719e112d671a806500c6477c25a51879dda0a2419d9187058247aa8c3c38303a6461c25a820499e3074c4288ec1038a092414386850452225c4a6887f03ba077c19f803522823ad225ac3a30706074c4288ec10036017c19c8eb306b63c1425a887b12a2224c8d88ee1050a025467851878706074c71a860f0eee08348b7c065102f018c2cf433b85120e0c0e9833b102e183c103481783a60e0c19e801b040915e60e9860d0c260834226c01b06790cee776828907060cec0e9844d230e006c02f83351d660d6c78284b510f62544449857922de3b82226ceed0512205c1c1833b03a6214476081c50c1a183c32a91f9066e3c6c8b7833f06b6189c77081dd1e0a113443d8f1312a20b344498eb30af302542bc518785120e0c0e9820aa2871a148a1516f9dda0a2440b838305823c4c8f781d306b60cdc30982650485205e1c1833b03a600640108093066a0cf41ad860f1e0a083425a887b12a2224c2bc809d1dc115e64288ec104aa07141158cf10d0a0e9c40b8f1e8677074c13f833b084b0064010820d0c1e0cf219dc27f03a60cec106801b00be0cf47598613050a47ca19dc27f0c1a196c1228f1f050e3b82144ceed03a63b5419d827f051645bc14682891d663c7c78980a10d1e0efc122433b9daa3bb40e988511d82071471a842512a221ec25a8f0506b615e42fd81df005a00040018039006a3c5c75a8463025605440ac81830aea0cec30387790eee45142cf802b0926018424084f30b8e0eec0cf8335070206ca19dc12b03a6214476081c522820cec1ba83a3077207dc770888922ea089a2fdc85123ce3b022bcc1d310a23b04123824904ae3b8478e809d230d12d60e988511d8207141ec82550bf63c841b08775096a3c7431481dd03be44d40168039228204ac78b8579073a055a25ac1d30eea47941b088511d82071471a86392366076c0ef91350c5e189c8a08f171e360e1c231804b0af212d424151b38c722144760802d007200d478b8eb508c615e48da45fb838a18b41a781dc884b3b5477681d310a23b040e28887112647a4212833f06be0d6c1b08eb51e0a3c8401a825503b621fc4a6892b23e246cc77091f5074e3c4c8e285fb0fde3c8c8fe8f1f0c9a1a148e551fd904e111c16987c91d663c6c32580f28bf7)) (q (ReplayFast.packedGroup 6 0x1a1432691c9045d0ed61d98f05053e0edc1da83a304ce3b8413f81231df6214476081c5033a47d41a3834912a23ad4790887b078246cc0ef43b384ce3b840918efb10a23b041a0824f03390a7e0918efb10a23b041d9819d067e0d247908809080d06761338ee110a23b040ed819d10f63acc4a882d3053e3c7a1d9c2671dc2048c77d88511d82071412382491dda0aec15e8eb31e3e1a1432680f3110e22244a8895310f624641d983fb1e4218b43b981e1000f001c30043fb901210221d9c1231df62144760833f069210144048f2084cf048c77d88511d82074415782c91dda3c7c32691bf110e2544494887b04ce095412b8f051e3a0ecc1fd42679e3e048c77d88511d8207140ed833f06920d047908f050766077478e91470c521a0435581df09c200e48e941dd84ce202420241db90a23b040e281db03ba00b401c80350c5218b478b8eb51e3a3c842818d7c87f71a3404e826904850f064288ec11c6a0f02052c0a50b8d02fe15e91c7017d0f260e98424817f214476081c504fe0aec11580951d6502ee05d8011017d0f0e13f82ad045a3b821e0c62f0c523c5c78e804b09fe35f21cbc1d30eee0e5c226820a853f1a1414f43bd9e3e3acc1ddc685053a025411543b9856e19548d3419d80aa0a540e283b903f617d42fc81dd033a0cba1dcc1c5110e22244a8895310f622540ee85f7065f025414a822a853f0a5c32691ca8527175c2bf428980ca082212ec3970b3d08b64288ec1049e07148a182271e3e025415f8eb28247048c1c0822d19dd08ee2fc81fe845b048c1c18ed507023c4c12e832f064e0e8c11d88511d82071471a85fb07720ef41dd8ee1052608b41448f1d0d06464c44b889d129a232443f892d04e20a7c1e08043081602f40ac85df22890f064288ec1038a3ad401a917d06a6077c8f08f20853f09c427086ad0fd2102a144ce3504e60a240a1812e851321447608eb5129200d47908353080508b609183811e2609741dc8ee1064e2144760824704a23c74205880708ae3c8a097c043017a2004205412384ba2144760812f1e3a048c12d825122f1048e0978f1d10a23b0409183cb1e4218b412e83a30476071414f827104be3c1477084f50fe61a0c14481e310f621fc4a8894d112624ac463822d0d5a0fec049809509c23acc08780b70086068475a4289825e3c7411d829f04be3b84341812307963c841388f050fe613d44288ec10c5a09741d181d3038a000c01a822d1d6a225c1af9141129a1dc4144429f825e3c7409183cb1e4209740e988511d8238d414f802d007200d478b8eb508c60d7c8a086070ef20f0478284f50fe634f440a85e10bbe12121e0c35f0776102c0ac85df0b8e45141e1429f82460f2c79081d310a23b0471a83c1053e0cfc27a835306723c1475a87790086056420585df0b8e45142bd83c389e602f214fc8511d82048c1e58f210c5a09740e281e3053e3b841dc83bf19dd0a7e43f894d125621ec4a88893025e3c744288ec102460f2c790862d04ba0e8c11d81d3038a1a0c8c9822d04fe0a7c04a8f131d660ec40878f05061e1fcc388914e878304bc78e88511d82048c1e58f210c5a09741d181d3038a0eec1e483c11e0a3b8478984f50d060a7c0f18229033b461443d412f90a23b0409183cb1e4218b412e83a30476074c0e283c3025e06741dd83c903320f047828ee11e2613d4127829f0c3e078c43d89511126450c1138f1f012a3acc13a810f057e02d400780ea8c3f2144760802d00723c5c281827501790f2e0e983610eea0ce214fc29905260a7c759805f1da90f0e091825d0476074c4288ec1038a1a243bc83bd07961f6c1e183391e0a3b84789833f06be0d841278eb51e4200d431681e310f6220c4a88915112623748a18f1f0e9209d44288ec11e4218b436686d10c7618c42708f171e323c6a097ce35028604ba2c1c91511b904be11d8275025d13d60e988511d820cfc1a791c106710a264a38784825f074c097868d05120274120428984ba0ee4782868d077e048c11d81d310a23b040e2827f055a0acc1588ed51e3e3acc326805505121b3c303861f0c7618c419c8f171e360cfc01c821303c207ec199d1a110f50a26789875d08a23c8a097c12304ba08ec0e988511d8238d47708333001e0044097824f1e0a0d6c1d8804700860ce47898f171d6a181c3098775053e1b4c3678f2110160d4c2b580bb0b060c246b5412f866600b40078ee104ba0e8c11d81d309ea0f4c144812f10f62544449830d10a23b040e2827f057a471c114412f8246074c4288ec1038a04bc78d86310d9e184c19c87c7067e3c8431681e290570ad4186428990a23b040e287590e923c6c78f812f0d0a21ec4a88893045209fc14b828889eb048c12e823b03a62144760835b07620ce478986070c1e184c3bb820b0da61b3c76a88070eb21d24791882b1e363c7c40d821319d90cce09181d31c6a02f4199835b0672181c30988010da50cce05e80931dc209741d1823b03a6214476081c51e0a093c19986d10eb21d2478d8f1f0c4e1a14324822d112e253443f891b025e001c01a86011d6a1dc41af9140825f21447608627038a04ba199cf05017a38d48a2880508b63c8a097c1e303be473c678412384ba21447608e350042004c0978123048e13d478283b9077a3b8412883331e3913d6123825d10a2) (ReplayFast.packedGroup 6 0x17bc5ec87ab0b6e20a42dc85b30be6281c2798c75037e07045a88aa702ce15642a681ad0b3e03648ca46238fa20f843fc461f905217fe37686f10c3917ee0b981ae89ff06fc5a844f5832e03540d644f383722f62242c8d71175089e1f8822688af25944b1444d87ee089a212c5e50f4e106c40f44038bca1e9c217881e87f71e9c20d82a08787123c26643c192b2255a1dec95b06de15c21dac9030ff2253c4ad43b392020dde4ac88e286df253c4814329886605cc8a64321845a33aa150c5e50f9e20e4113881f053f255c144c95912cd09ee327882884cf1eac339861d0fbe1bb441442618f161e4c30e423b92b221e2116c5db109617ba114c9651195089e41c81ff8f9e1fe20fec1672299077e01c81de83f313748aa41dd813a0b148b941db80ea0766443895110c1075e3478706825f1f84091c7b7105902fe31186688127073c32f91d8805b073c01683910b3e197c144402d839e081c005c7ad23a9001e02180bc800b027405a4003800a3bb400184531e2500160018f1304fe048c77d88511d8207140168f21069218b43b9800707460eac1d28ee11e0a074415882ad05663acc76a8f1f00aa0ddc32681ff110e22244a8895310f622b41918005024a078c75a83650651001e0918efb005a3c843b988511d8218b41a4827f038a38d40498ee1000e3b540e782b9056e02fc78f8eb3012a08bc44b894d115e246c190832506ea002c30086470c92082c78d806500c61f042cf400781263b840918efb005a3c843b988511d820d240018f1304fe07141bb8321116224d44468899025e3acc15f8f1f0d0a1934003412f812a015411d822e8127048c77d802d1e421dcc4288ec10692000c789827f038a0ac415682b31d663b5478f837700aa1934190894503fd00b64288ec10126478c016409380063c4c13f81231df6214476081c50cfe17e405f8ed506ee024c78f82b3057e04bc7708eb31e3a0eac02a80950c721d240ff888912a62254113822d048e0a84782409382463bec0018f13017e3b541bb85f90bfe19fc13f88511d82071434286811dc23c740e882b104c246cc759805503fe22244a9885303ae0e8c1d282431e0a024c00681251d6a0dbc0ee41d784fe214476081c5017e3b542fc81231df6000c78983770d0a3b841588eb300aa07fc4448953115a1a0478e82610bfa0c8419f83410d523c1205fc2ad0572471c770402d805a02fc78f82b907663b5205fc649233d00b60168f1d025e02fc78f412f80063c4c13f81231df6214476081c505660ae415f8ee11daa3acc0eb837700aa225c42b81fe817f00b478e80031e2609fc0918efb10a23b040e2812f12a622540eb8ee105620ab47598ed500aa0ddc0ff888b129a24cc05f41d7838a0eac1289192825f00b478e80031e2609fc49880bf8f8a3c8c40d87150dc900b60018f1304fe048c77d88511d8207148d986390f8e3c6c0168f0504e6202405f8ee1075604bc76a82b9056e3c7c7598095045e22544a989312346067640d871b0dc904be0018f1302463bec31c87c71e3646cc0168f0504e6202405f8ee1075609fc4288ec1038a0ddc10981f9110e22244a8895310f622540f0822f068e024c04a8eb51d66010c08780b4817f000c789827f02463bec4288ec1038a0ac415682b30d1a3acc76a8f1f0d9a01541bb82130e221d740fe8f231116206c4a689330dc900b60018f1302463bec4288ec1038a0d04016824f1dc20ac41568eb31daa01541bb821303fa0ccc0f0402d82463bec4288ec10682000c78983a504fe07140f1887b12a2221c449822907863b8476a82b106ee252c759400783fe0024117400384fe214476081c5000602fc7708007048e0924128824f03b23bb478e8f05056a0aec15e8ed51d663c7c10980950d0a193478d8759005a08bc44b894d12361f1c0918efb10a23b040e28f21025e1dcc300402d90a23b0405f8ee1000e094478e82491dda000c15a8ed504263c6c3ac82bd1e3e193434282bb1d66025402a824f1e0a07640eb824704fe048c77d81c5074600b47908773025e180448f88c9112221740ff831b001904be3188e3508c23c5c28180470daa200405e40bf8006214476082af05823bb41078ed4800f000c4288ec1038a001c4a68897017e3bb41078ed5059e0b341de40078006048c77d88511d8221fc48d85fb025e0ad415e8ed51e3e084c342864d1e36476c0e283490ee6001c0f1412f8bf622bc43f800310a23b040e28eed041e087476a8f1b059e0b3478f8eb307762274464892d025e3c748fb91db0fda322a097c1231df6214476081c51c6a1f1c79083490ee6078c0028039006a0c9478b8eb50752140c782836504f604ba016c80904e60d9c202400382463bec4288ec1038a000c76a82b505820b3c1668eed1dc23c7c75982490d0a0eec44b889d129a232443f892d03b60d2479091e302463bec4288ec103b60d2479083471d6a07140ef802d007246cc78b8f1d228e35f427086aa800709fc0918efb10a23b040e282671dc20a7c78e86290d0609440ce83491e420ed418b83c1129a225c11580030012077c19981f68783071443f888b03be00040fb43b590a23b041288629038a464c8fa889712a2253443d888b03be00040fd83b38c96467a14fc3b31e0a099c770827f10a23b040e2829f07460ed41248eed05760af47598f1f012a))) (q (q (ReplayFast.packedGroup 6 0x15ec271919391de24128c3c513113220821d9c5cb08d60ecc2bd517d8a1a1cdc8bdc85f128545e60b6802a903f1f3c40f5173835a066422351638d3e1cf28afc63f0901453e2448512a28f1b74289513b89a6143a761c627227d322e0b6813092cb196c10649598182143a42cc8590c01254e31a848092a31c4c286494f813a02f24a6c4d30a19053e3808749029e12024a3c04b0901250636d842d104524de36c850c926b00f4020857c925f01742cf447b88f61c02493c7bf0b3d24762eb85ea82df05bc01549198a621a7c48bc4e30a1a23cc47444798ac211e219dc285067524563d3894684cf210c133419d8c920672489c2f11915077e31781de889b1754226491183a2470a197c1c7065d0c7e10a8ec28397072c18f48d7843244ea0fbc1c703ed0c8e0e58322864b072c19241fb838e07ea115c1c9045508be0e4822e88e31184238447388c211ca0f1c1c503c5143e2f1850e8ae3157c2b8456d8abe15b22b9c55f0ae5207e2f2881e90431794410481d8bca2072412c5e5104914562f185148a27178c289450d8bc61432288c5e30a2107860e281e0918b235c46245b1922e16c21c2c9170709239e48b88e6801b25340064863929a218a485c953121523664a988d890fb254c43e48ef928223ba2c8c94f0b211dd64ac877491d7256447548b392b222ca42ac96510a922f64b288bc913f259444f48c9919224da487c8c9124d237e46488de90db24544364865922a2192438c93510e124364a8892e8c032474300490b923218022d8c9130b61215648785b08eeb24442d84591921616421c2c90d0b21003642a800c86c30d843ba812d070a0ce223bc5dd08ed450e0b381ae904717944114893909a224a372c1d30dc90e5e32e839688eb00dc23a43bb83920eea8a0c1cf234d07760e881dca26b196c8b14ec183a2457a385c1d10e1507be0e681ee83db07340f6447d88c611f2241c46309051dee2b2877a8263159c09841e9839a07a20f5c1cd03d5079e0e681e68417073c105420d839e083211ec1d1047908260e78208840f073c1034205839e08122bec5610af9137e23384de88ff118c23f492d813644f2240c463090112662328498848b0744122423f83a208fa121c1d1048509060e8824090a32144760433d83a60cf219cc1d306710cd60e98334866f074c19b47b1886624b23c9c7b10f250ee60e783b89e4705cc21e81b49e43123c2a484cc9e3f19ec3e54f1d81ba3c660cc843703613c5e01d80868f6b1104041427b8f6a09ea77dc48f0b3d24f625e859e877b1e0c1de4903909e3b52478c73f11cb24f4472456f8b42157c2ea869f08d623c42b788ed9206253c47684ec91e317540d087fb09da0fe64af891711e10ef62af85d507f20ef2770c90712bd0dde24488fb09560ddc4754ed98c6e19f21dec7f9027e0ef21d9c3b309513b562ab85f281ab035406c802a9d8f17642a885ec9d6b0d941d04eb3837e2d9271ac1f31fed35f6114845e94bb1f643eb861c8d77253c47246af8d761aba4b1c1c1037e2972449c5db11251abe357861c89ff258c17284fe9ad7176c42685ee917f1f4c2f284270f4e207a144c289117d33be3e98427079d33b61ce8446824711040914ceb91e623822bdc55f0add11e62bd847708f21b3a674c9390e7d339e24484ae927b253c49e4ce588d612a242cc00d122a2162671c0850242026405e8047008613242cd818899c303848aa4907922e241a66fcf271d8e084c76c48f392ca23ca1ffc7db07fe1e5c4084c8b85fa0bec5604c75807602d24a3c42d128d2f6622b893896a31f2c3c9826690eb158443a4aa78b12161c1bf44778ac211da49fc941127d281e3d686730f95255e2cf87cb0cf612624a5c7ab1059252621d81fc90eb1e5443a48a391ae228a4a3c1f306fd2516155893392d622864a088a08aff15842bf4931878223320a4c14f029200aa496c173125706640da49298bbe205248fc4d90b8d246e1c1837292130f943fc49018b6e16e41e8412f886a04ba47cc51d01e1020e2dc85fa80fb020c03e802a91c7063c1be88b7875a22dc46ec959117d23562af846b0ad9231e3e78402917700ec05c48b592ca22d237ec6fd116122e64b289090b2122c63d887b50c3922be2ab85ea915b235c46a489992d622564a088f89127156c2f843cf862e0f3a446c43b2299222e42088878bb617ba2bfc14d0afd21fe2a7852890f317642a985ea90eb177c2bf487392ca258c21242938ac20a4a437c5d90aaa17b242ec34f1f6d214e1be880b929e22e2340c94f10e913ce3d687a90c390c8619084f318e913fe4b2885286431a04676822d19d61f3c405884f19d220d45ec83f7064213fa114c22912c50c863408ced073a0c846718ce5083610940fe843712c6337c4b282ed10a7232c22f43218d0233b420a87d30bca0e7c1ce8ce119c60c5c3d383cf117e25644b3881f10720c82405cbd909fe1a04676839f073a338467183ef045a17bc67585c90bae0fec3c18ce690031f7c3ee861c8f2715943ee877a8f0b18c433e45818ac216023b8c7e1087620ca3acc5610bba15fa3a4c5610afd11de23b857a8e0315842bd46e582560cd2048c4430dee20c2047c08f001e024236ac5db1021099e33b82668d5b193c31891dc8d571bf4380861c8d531e3c3cd861c8c3f210c3d5878b0f261f5430f4681908a) (ReplayFast.packedGroup 6 0x17144094f278dc6284a76bc6dd0db2285a75bcf27204608447ee431f9d6e3ff418f8f8f04363b5a980c7bb0b3d4bfe93c91f2878b0f142e352fda53609f27feceb71dde3ea41088ffca46f118c2329236a5f7158c23287af02d6167a97cc1770b3d239629a8ce711ca1d024a8c84323e50ece95286cb0d1220a209bc4890ba6169423581370af60ecc47f88f312a1458e29f9162a5ef175c2be52f5907210923fec439239d1fde17c92f28b531fdc2d487fca5e71a8439e52a981421a3c95452f1803202d28dbc0470c7646da977c1d303a20f52976c77b0c3946360dd8b2a91af01548c641c7838e235a914c11924514bae08d80b48cd3498c33452e98452208a973c01501794a560229294a5cb18dc0f5c04503d54b8e1cf8b1ca5c30e2496fc655040d0c963b98324a5bb00fc0f552db80ea219444146cf8c1a1b3a95ec1bb1781080e11a823304064af410542d585aa196c38252d9898a022a101c611040600aa96bc65504154b5610582d8a5a7016c02b82d8a5a31954967c05b04151a0e341822aa59b1b646c352cb8cb6081a964c05f04091b1628586c4a58f016c10452c580b6081219dc03506754b0e02d92c18caa082295fc4210836105465352bd803e187295dc05322114ae632d8208a56f129433552b58e3e4ace324866aa56303dc05b42a380aa0a8c88452af8c9219a2884c64d03f5056e04a815aa0ff1c4495250538d7218722c7c09901d90dee050870a8537015c076428f8cb64502141c28320fe40f414d90a685070a0c884828720a50a0e141828f20c10de61bd858f06f106060c090f0a55b02841618240a55700c489f415b8d0a0a1c181815b04554aa61658240a31b0a2c181918d03f54a9e3718820a4ff00ec086927ea54b1a1c36552a38bbe1e5438052a1898618d4020848291db1684476529f8c6218e43e544298fa610a294ec6d9126e1e9c8f0529b813a0912945c0410c6a130c2404ecd8c7618fc4074eb79d9a087410b82211d6d3b36945821f04263b32945d28b1d7540de00980b6a00f401c8248fbf049241b2803d007049609547cd50079f52093c81b4efd8d1e48aa767cefd043e084c7674efda00e084477e5299830e055294bc00f0036054a7e5c213042e3e827dcc1f306413e8e7d192971f9609647dc529784aa095c8614fa39f4641ec12d9066a52b18f40f552938426085c7d152918a8617aa0f4c64103d14a3e00a80b4a51b1a3c11f528b84323e1a944c02102b14a1e8a2926901694a160218158a507175c2f75281808e49fe04c80b6a4fb027405b527b809201342be52798c22185438452778c0a1c2293ac5af0a1949ce4b58895126d49c6380874900960542937c5b70b720f4a936c5c3036949ae216919ea4d3010c023857ca33f1b8c24484d3233e209206ad25d01aa37b692e81b3036205c46f648b1916220c206bc0d701b600aa0f7c04503dd499e04c80ee8dfb20b437e882ea4cb19ac931c90f110949862e08506a4bf06640d8525d832a05b40d7525b8f4e0df292cc34506f93db67b684709917065464552578cd601d4677c86512490a266778289117d49560ca85c6a4a700ec05b525189a61442927c6c11025465611883cc8ef31de419c517982e245e249bc53b09a6122449b49518a76134c4a891948be317642f8456f8a7615ba926ce210dba362a925c5590be517c62aa85f0a4931f4434f87fa91db172c23588eca48f16c44af52458d4e1fea921c24904ae09548254251849e094483750f1824e05da85ec6c104f93fae07081208ca7172c26983b30e4e465225cc4b90b3d194632986510b3d21767f590bd10ba42d285ec34506923f1a7f5cfeb217a43c20f7c63d04f207ba920c46b0af548fe77081fea47b152c2f850bd868242f291dc23107a548e611c861c890b12144b74853917e109c0af83170f4e214c4b4415ba2ea229a0aac15b0026055291bc67b098d48d636d88229223028448852338f9e0ef2918c75f0bd548be2a586f90ed948b62da85eaa4570274120522980b63c5a913c041235d489623385c6a4471bdc8a952218f06242290fc64f100110a621491c4a43b1a1c30e49098fa22422300c6010b0611c290dc1e31edb237c44246ffa11a15ac7b646fb8dfe1bec30e52198c76120290bc13f07650396015819701ca06b290ac0c10359484e36c87cf08ae47a441080c1081a06ca908c4990b3d483e36e873c91db23b42b6520d8b9623ec8c9856ca4171f4442a48c782c2231c904c7a70b2225a2903c63f08f923161d688c512c1481604c80b4a407123c29151d58d3e47542715201859645828ffc7a90ef547f62ce8188a3f7011c23f51f9808e18fc24151f789122532073c0e301ce00aa8fac83f0faa47ce3d5882886630cc43bd51f18f4e207a8f7c0c10a254436235910ca3d7190c8d751e988ae23cc3e786d9103a163428951e7891e03b28f2c441035d478e23484e4a3c322544b58822a3bf011c24051dd8bca057c3d3838512da20728edc50d113220728ecc0990171475e27491d58b5e1fd2044c0570111474e21d91cf8fc220b28e5c96902be16428e3c56908d646cc88951c58db620828e1c043016947062d7881ca37f19c42b651b9804205428dac4890a1d242e334890b124546ce020847e82eb213c2f9416f82ea05ba8d3c84f0bd5468e42585eaa33f2264286519588d6)) (q (ReplayFast.packedGroup 6 0x59c694881907e220e419f87e9080a33b48a6533d909e4cf28a6c4e10fd2431c4278d330da21a7c8614d29881a10548a68d28a67b4a0c76a8d311a5616841de532b83722fc2986c58705414c2e38887e9108a17bc2ec8d2d0da22fc434f883d07ee43ac0dc81bf081232244a48b588f6f20043db52bf8cf219d4400447b8f3211ea920c5312679408e98692be8f6720f481143318f660cc2278c4f126d51a4e2d092408af3043499544ed832a4c2a1e4c69309d90e4e1c982c1077e0f242bc824492af281c4ab4203839e080a943c561250d194e29a8652a42720dc90951c78936471a8cfc52f233d49ae3d3926aa42f168490b48c78bca231a1bbc52f06ed04de2988136a0471744811540b8cea1f2aa04c4db0d293bd63f98ef4a1f743ec87c871321ed501e2438514a80b1bdc4a8540380de199c79554018c721e8a9ffc7cf0ff519963328858a4eb208c2c69274a7fb210c09753fb8f9e2082912c56324494e0e3ad9382a7f3136429343e98fa21a841f442f585ea0bec19053f7a1ba1fcc89153f585fe01bc77744af80de12ba78dcf1b1fa2084480b4495892a167a8f0c6d923c225329f9c8f70d7612aa9f8c6630e6d4d2e243934aa7df451405e53ed8c7646ba9f5c5a70a19457e2be915f0e914d562189354a7d310642108c3aa61b108498653cb864e4f2a494c21525751e863d08928a7cf16dc41644ab891214bc25553e585ae0b6c9f1c05f04154f8641493090bfd4f7e31d86390e014f760218152a7b720b441486f70889478e26991e2a28f12248a343e987d21fea1dac5cd07694f6602b802aa3ab17448ea53d798d6314c2358c5ca7ab4f5417582ed162d4f5656883011b194f4e27c91fa918715548b845b18b62230a9e8c1bb16654f3e63482fd17d14cee2ec85530bd9244e489933b216e2aca9e6d3450e814f2e21893c689bf451426f53c9883a106460440eb80be03aa9e3c3fd23294f1693480b6a787138c9ca87f4a47b0b945f54599a47a1bd42a585b50b6e148c2cc8828a3ef14bc8fb47b78d561eda8b4d16914be0bb453753c183762cb2311c5cd0c454efe17682eb15c14ef62a185eca77715648b853b987de311a9dbc73f22f6144a9dad3b50a7215045cb53b594ce14d453553b397362eb429b8a6ea5e70bdc97945af8ba21fec2d784e2a76324fc4ae48d397b60bec53d485f90be234a9d7c53118c94eb62ad88470be54eae0dd8b30a75318ec23e53a788b2434a9d2c93108bd4c6e114931aa48b17441fa924499cb14ec67253a384fa1a5c274539da3124e7424053a18d26137a9cfc53311f5493e49d8740a44710e4423922289d71fd42d784ea909b2134927539d8c7609f28ebc8eb0782475a9cdd26926e51ede3db843f106548f6423923ca73317fc4238828a72f211c457539588d21df47c853938a9a45c21dac13b07694e4626989dea2af15248ab538f8a62032c99e538d912a24122c5c4d311e621542c5894c92132314484538b8016082a9b4c60326d102e600780b8a71302649c3c05701d54e1622b8822a3d701348f553838e8e20a29c0c9df12cd4dfe766847ca6fb0da49bdc04903d94de604c80eaa6ef0814103806300154dd687490a304aa3f929b9c29322be4bda276c0a70489139e27385a709d94c1e983895c92a712fc4a9537182564dbe1af8338a6db145c2e3536b8c761a2c36553698c1a1b2a9b3c7f322594d9602b8086a6c709e4368536184be4d629afc7d10f9e37fa9aec2750da127d630386130d95179e2f389f4a6b71b8c0639250a6b3027405c53578c8207b224bc4970a554d5611882daa6a7038429353518d6618729a7c6a709d14d361e6838305ad4d2e33184cca69308941d74935926a06229a3c45f0e7e4d1649f88d0a61b10642098dc4a57f4afc9868cb8a687117c49885a8a6831b7499e917b0e794cfe29f86dd267a45ec8b1533d8dba49421e1c54707854cee48982f5064142de17e82f7064141461ed83e107ba34f281ccfab04a240e2820d04120a242dc1d490c2a0834cec82583a520814cee1d583a72161119623285630b3d4ce6351873ca66f02a4057802aa66b0ae415a8832a667165c0c4413182ca04c27d2d0691f4a096c8435331a0d241cc2b58f66a61b104c986532f899a1324996c635235d4cae02b803b01154ca64b388dd0759277e2af85cb0ee927764ee89df00554c9e4e589c9005501ee8bd873e80f301e4000807aa64b1b64905c823113249424fac18f241527ce4f989f5005528065008a0300554c8e5ec873ca64310dc8a6531f83624c762dc85eea6370f7417b845ea633151c2f653178d3e1a9c64b5315882a103c61d531382e610f40d953118db214c439e530f8a9a17b2920c5cb24814c362078415196949262e89248a3d320dc8f449418f4e2502985c16d035909461248250a5eb1f3c97a52918bb24a420c0c0590301479601f81e683bf05cc8f241c5838a077a8d1c5db23454c261968792a4eb1b6493a8820a60f24fc3a0449980ba12dc24c491789a6245a48cc4d30ba22462982c1990fb617842e35303833206b288cc56308ca1eac2cf502387c24922472c07111c93f763cb880e876b1e0c1da85709f23175c380446788ce185423286110a9a3f742924eb788c6119c2ec85550a0d337e75b8cdf0432087c7c84ffda22e423c38c91189fbb038438385229f1f) (q (ReplayFast.packedGroup 6 0x5260a487489443177c2e342a1854237842b08c37073e2884511928322e206e40e08cb115de059c6e987c50f7e1f247c8859f19fe4674049811d063d0a866e48de9045a379c3e78839186e17541cf8d9707de0ef43c1858703720a84658840d082a07f46e04ddb8dae20822bfc79d0afd374e0b384f5286a01f26e4cc371b9207045774dc9986e49ac0b3888d1b8206344458de70fa221142f9852d10de374c9878ddb09a6178c0b385ef2506492c2dc8de11b9206b44ef8489018223d4287526b986e06e4658521b908a1ff28ffc6350f9547be301864f0f461f2a8e2c4f9250145de28e83e2a29319049bd51338f564f9c6764d298c4a34a2876c1990fc210ec1e9507d8c9a1a1414b94488e771a7c39d432fa342461407985f9065d41ee83d8f8d04323c6a83dc1d5043e3c6a7fcd17703f534de31886ca9067110c07488330b821714295859b03690b9e17394189a6b007401180ee9a6743a4876871321c534c60b381ac9a5f1e0c4844d2d90be117a051c0a301dd34ae83c907d0e2641ea693d2931ff132260b4892e89bf137c2e34b59841606140054b15839e074416c4b1383524db255bcab7162a2d64437941c956f2c4c4278b131a5a2c545ac92831daa34c469585a30b9611ac6928175156e152c03683771a5d2c5658a886f1a4a2c4a58ac39d1a4e08b469a8ab7162a3b1c99d85d91a5634cc2f68ced0a82150c69b83e31a5e0c3c20d86d909120c0497a907d12d6111c225889523de2b7a58ac22d1a6a34b42e88b1302ea213c481854b250634ac6978d3108d616841bb806f06412c4e1168d351a664c2c6448d2c847f04bc11f928d10512c463d7859e84a309448a490d50e26435a128d0d921c21ca4873424d849a490c1289032849b3e847e0824d1f2d1d363a6945096134d9c8994b038072486c23845218a4203c257ec7ab02ce21142f785b30b6e16e42cf91f3232e06b257ac74b28a12bb630e915b0f1e0cb48ff4113830e00f40899364805b4ddc1c7802c95bf059c981461f8bb6187a566c6d90a721f3c8b18939129b23cc22b894d0b1a207254fc5d927792a2601e815894db1b6c99148c5853e4922424c317265222fa200c7cf2389077e36088490801048e09185c503bd1ed63da8a9f03722a2230fc61f23451ed64628af50f6a0ca457647b58f6a2c541168b130f9e231457a8adf1622213c43c8b03151206fc5368167264217cc76a8acd0a5a152c57e926b16112b7e1168b1315be0fdc5444adf95121ed458a841b045a2c4c41c91f112d622544b383c1118a2bd42ea94470d3e2c0c2ec81bf14da059c2f6932115be4c0a462c8c5045a2c4aa29c06504112b7e76380c10a5a150c5668afd16121b6c8a748c58f6a2c5441c88c5073a2b7a30fc7d50f564e0c30f880c8f6b21143d5822d19da2c4c2d985b70b721ed48f9882d151210ec0df8af514da23140b3883d035a167c5888ed5232d514613387dd12a123164628adf94da06fc54448c595da103c4628b1523e2259c46e8a8915da103c3e883cf073e2b7a462c7ab108a2a2446288f503722a7c0df8ced0be629b42d985b70b7214b40b3859f23e606b424385210dae03042898b08918b2bb4544840f0fa223741e78adf073e06fc53647f98fa223143fc49098fa20c5c1f28908a70b0fc422f531b8e7e4e1449c51c9a63622fa8b9c229117d42ce1e094468d7b1af430e46018f9e20dc40e446188c218027dad1c9065d20c63d588309ef70b0c32a914091b712fc23e47878ad612d446d87869ee30e3c40b4f6f8c1a19f27b0c8c90dcd205e049881704153d768b9844a9eb7026c0d64351803200440454345868a42cc7b7834f06823dc21a2c34506a23f141a58fb286a30d0c1a88fb4868b3d6c7ae83451ec13dbe8598f6f06923dea859c353069a0d1c859544f87be0fdc6a6544d819e21b444d544b91222274a24c1fb001208aa264d28124fe1322a23c83927fd511641b9162a8871a4ca20d38d0a1d145628a943f91324a9aa1ec42f2539470622b88f30db247040d39274a877122448c54398d3e0bb49a0543780ae499aa1ac115032a06b2a19c69f09a6175449b88f5264b23ac274530f8a9a4c3a7dbc53126493dce1c083349ec750cc7b98f6306863eda7b9c34d06823dcaa19cfc71efa0d1c85a54319e1e128c869542f80360084077542d8e3e1cac89b51e18a624782a15c3350dca04b40c44c83990a320c34f8c7ca8530284122542780b60832a12c03f03db18dc0f6423d814208f2a11c5670ac20562a10d421213e1c7484b54218e4a1c7c88e4935829624d29bdc37126f511ce317887d11b211cc0f0541f802203baa0ec1c3156d4e1e0868099010e00ac9c381950261506e3488242a38323cc22b91c0a83307cc155541786d64d5aa0ac055051607eaa09c05b01193f76005921090831f542ed884110210dfe3d3837e847f1a4411f440188023f72a08c12902a1503e2b085650f4548d620f9234a81b059c8b9932aa383144c288858d23814dae3d5916502ea16dc3a98828a61f037c98785b50b72149499ec59b03594cae0b381b2a29b1f844144473827611ca694c4a308e11c2e1df870a9a4b156c0ba4c899a6e08b469a8bf1037e2d64644839f1a4933b642285ee99134cac644883907e21f3c2e88ced0652349c212896707822fc43fd869f267a34ca676d32b1912) (ReplayFast.packedGroup 6 0x115c47986d90a7249d255bc40d186e35a4210841b19320ca46a449639586070460147b181821ec22e2cabf12c62d6c2e281c1037a2f044a481fd15be0ca46f38c05081a03045fa8ab705d6383c3d38ec717f607a44a086db1f6e25ac5fe893f2632458c2ed8c028b8b3b1c0f48ac103722fec53c916d249617242ed890318063004422839d0d3e30145fa87cf0806259c1e09447073e1712560cc91129207f456f83291bce10340608ab71582325417681e9158a2aec3d386db246a25ac4508fb905552b065608c959bce3b1c2ac8ce312060c32648ca931922240c64b4c91a2da176c2da85591d8e338c9258c930e22324464a8ce10619324664c8bc107ee174c0f48b69108a326a5b4c5310d3e1f3ca2386d9129a25525b1c7cf0ba21a7c29f84d30db2253447484e896bf491c9244b5b957e258c5ad8ec701752b064818ac096b72d6c707916d0bb6102476385b90372513c8cb890316bd2d6e8b685db081216e42ac8ec724961c445ad81b9289e21145afc39d16be059c5b0c1af035a03742234b5f8da232646499317204611248614b5b8e221b440f48bfb17ee300c1f092490fa221141ce8955180a3acc5fa845708062f0255fcbf9045a355c1fb85d512c606e40e08c91157e059c57e886f1a4a4c3c6ac8d511aaa354c34f8531288e484c4aa496392c62d7c0df8bf8967303a478c49639bae38d45908b390bb645b44b14b399d8e2d8459085d316ce0fdc34f9033232e2da4a23895508ae4bd45ad81b916724c3c0b98b630a62484a8cbc845249540ce4b18b209c6b38d48b68fdd837e4d9a71acdd7037e4af43888ec70bb61b445fd8e350bd2070c53c88451d673014601869f0e224c3c5fe85310db2447c1f18f1d17ee10241f090d69c6b492c9b34dd79bae383e4818c009baf240c7594dc98f4e10b48cf4d478a9a17ca69ec1c3164134a62ec8cec96cb18fc9134953a35a3f722a9c91d05263e4431a804b12a612fc2a9867c90631734418491582be24524cec099227921e60198d28906316842b846f58f5620c490f882c83d321e441a81e90dea10fc5b2822d1bae20f44ce4b658f561ff44e0d3db133f16dc676499d980206e464b443f887e44ca37ac879106a07a411fc443226507a611681e9073e08fc9a78b66847f07a41cf823f045a21e441a883d13820fdc69e8b65037e267c4ce86f496cb4d245b24d3d86422adc17293870f56474c2048d3d061a38d46a34d3d86422adc172938726d63fdc0f981bf16b527061908ab705ca4e1c3d589c117ea270c60081f30dea474c2048bf707c24dac7fb46f58f5617bc2db91f327b61bc437686a90f9619dc9f041e9906a21e411f9387156e08b419082e5081607a418686f51a9234f460181f307de3fda37ac83510f208b411f81e9061a0e842058321156e0b949c3883d0b8a38d46e441e9a2ca0e84692830b06424e1c3d585b30b6e47cc37886f50a4207a43a585f28b8b0fc41fb8bf283d31f2c0f4831e8a4306146448903242108fe43c8835073a08fc0918e0f167108fe41a8879025e08b41cd8405156e1eac9a7883d1a7208fc206841d082220c44168d4b191e16dc2de85c502e64e5c2cf9197036908fe1908ab705ca1eac11f8123277a0e2c1c493e7156e3fdc8198e71052a0a5c2cf8f3d20e2465c9258520a7cf4dac18653bd8f5620c441690670b6e0c343a991a686ef11ac1bb5387a5964ddc2de91f2a0a308747c54ff59fda3fdc1d48ff49ac30e249654d3f809611fa43cc879107220ec69f822d1aca08b469281c1158534fe43c8839045a300a43cc22d106a41446b4883d1ace21e46ae8d691ab230149418d630b4211ac0df8b69073e17cc69f852d0a961e0c9068d60a0a320d49259051106a20e441d822d1daa359245bc8b706f1060e0c1859ea6f7202c1bc536d804a00a40cf9224a0a32b140e08c049a730fc48288d3891c71e9c0b0841907b61f4c18b88e2a6cf070c53c534f837e300a9a4c1bf180142be2db85ee9c1f06e45904dd7980606e464c433787620d6c19b40f3852a015407980cd10da223a6d4c4f912a5360e31a91de845f025414e850b289a08ba68ac2b9257128fe2cf8391271524963b1811d062512d601b84b491bf01640c28086864b0494192407791be219c03b447392462494239886500ed230630987a290b715ac01b81250ee60d2c42d433598be1c441168e1b107a0cd41ce934e866b08b470d83f7261e375c9b3936d1b06375c5208a3f045a386c1fb81b919924d9c06e8f1d1be21f440df8ba902ce0e7c27a81ad1b52101c2dc8195079e0c5c2f7807d066a23043e48ef9101642bc68a821906f1360e7078e19045a360c22383e30dba43149a48406a6db4d9c9878e0f1a4a386478e8d8305da1b7422f88cb113e06fc5d48adf01820aac0f98d14a6cf105c2078d831e3a37c29a7c1bf17514d261cf8ba9037e317a994c3dd269137066e08692a62703749895323a2f2167a985c4890a6e144a949c8f511ee19c4405928d954e15c28c3c6e3230d4a06269934e96a31eac5a8526b8f56210ca2887caa39f39c43f98e789bd3015c01d93869bcf10dc0fe4de18912134ca214dc191fe23cc8fb4c37908a1eac8e7414f8bae1e747c891ff029d2e061508b81037e30da1ffc5db07fd365e3d591d299ff10dc4954cb1803202da412c6e310492bbe3d5884523a5))))) (q (q (q (ReplayFast.packedGroup 6 0x7e00f8611041a009409b80f508320a8422680cb0e1e111479c81f314151c3e22680cb0c2a18440dc870f0f5621148a687091a4a1f9a387c01f0c22009409b80f5089a1854387844b13e227ba231c3f108c504de09b89730542260c0e089ce930725cc4ee81c1131925ce150898313ba25cc0df897888cb20dc5b141378542113430a8611026e20644d38d250e0a465c1168d25103226ec78e89eb08ca288c5128995139527ae36c8f26937720645178a31132a273a232c22d1a4a20642328a13142a27144cac9f30ba227f2232c22d1a4a11944ca81bf13d6279c41c87cf0a620bb434f894d136f24e49884995932a174c40c89b7137627cc4fec3f716d1119600f8611232e083420d87a7045a349440c940d02ce030423289fd141e27cc7db49fd85ca07cc80087bf022e17ca4d3c8191a4a08b44379197147628f450e89f316be106c4b788ad13ae0fdc50089fc826f04dc4d3886f1481269e1508a271a5228aa09bc2a1089a285c88c8a27134e349442289b3145e492c4e78a2d026e28a250bc4e10542113430a86110c12007c51a8a431a4a0dd45288705045a3c74106853113e629543658a171dae1a7c1768417226e447c9a09029220a17a414a919f078e417a513cf1d144d3dc62ce8f709e9b1eac421914c99cf27e434f8a0296bf290497a8a1c949b1b5c9aa4a4b8db21e9c40e4a498cce339a3fec7ab0ff9289e3d58a1124f21dc250fc3f7288d286e22b92f494231eac42191d2941b156c2f949f18dc610b47a649dd804a007c56f8de701dd276e05886cc93a7413481d82551f3d26d6823903504aa3e624d7c83b242d26963e885e309a62d7a4c6ca1f132926260dd8994930f03746984985853e511a4bec411265124262db89508bcf1b6448c42a1854224242f3822d037227aa3f3c1bd12f1179e150890913b6179c0dc89948bcf0a8448485e725f600a600b8029004a007c0dc93268bcf0a84484844d0bce06f40dc861993ae21bc4bc45e78fa2063c2f184d3037a174430c855f13be179c4b3895503724bd43d987e70be6279c2ad89788fcf21144278a508c3306f41f087e90746185430c897d130a211442787e7130e175c9b649878ba2292c5b48a48930b005c0148025003e4a0c0dc89dc92fb20d441e9283149234943da495991d223fc27187ed0ad90a864ed844d134a25f415089ae88c71e0c1fd42a1a5f644640b380170052009400f822d054227bc4f389eb264e4cec4c3916502ea4bd44eb89d30b7214b44b584d3091206b444a89588543446411689b525f6178c1ef818d131a07044c284d30ba60a844278d25250626044c487b527024bd2150c463149a0a841fd92f50efa259c7c889df149126164c2886f1a4a28ea4c6ca511a4a07044c649b58fa61f4452a49af936e34944ca81c112e5269620a840f14861eac88c9115134925f64ed844d0bc625f44d98995136a06342af85cf141a25cc437822d135e26ec26987d113e128360e0899492fb25f42264a0185fa117a4bed119045a27cc97d80170052009400f897d144e289499383e10baa2da450e886f038226024f9c83b107a29524bec22d13e625f44f58289073e286a4bec9f3117e25bc456896707820f843d9897d13ae21bc4bc830108bd25f645f896707821ecc1f0896f115a0704144845f05fa27f41cf897c93fb21bc50649f3845a446452a89ef07c207044c6886f148228443d9899985fa4e92484c22d089a276c4cc921f13fe00a400b801f004a4bec4f9840f0bc6280441e87d1121227f42af85cd137e06340e0897b10de27e426989f1a48e1eca484c46325ee3e444df814d0efa06342ea890913e1487e692897b038226fa90bc415148d484623585a31b8247dc0be93f2943f070c4bc49878aae48da4c2c9852676261a4edc9db143d48260af9209117d291e3e986d91041287e0dd8a1f037e291611689ea9487465c5134a1f802e00a4012801f037e26fc4f79197264e4bd44b381c3078225e4692886f13ce1ecc4eb49db93b606ec0df89be81231eac421809093b721140df81c319da44cc4bc85b70886349497f49b388c6005c01492f71f221e740a8444d889a26cc0df89da9433168c1f883b493f71fcc271444d93b627ec0b38465089a1ebc50f444d82ce1194231844d14863e443dc9282889b4844523841b02ce08b4522883908ca1e9440f8967078211343c1839f143111369088a47089a276a908d2112233059c88c521193b627ee0dc89faa33f0664912436da5ee0db47c851978f5e44560b984649f1f2c6466d80c51c491bae2dc8f8e8dd31ba42fc86eaa0671afc9a84fb98bb617aa759c8c911393ac642287ca9233122423589189c6b13e405b4e0f9dce375e07f8eb09ad33034607846b18253596a178d5b0312357e0ac800f283d356e02b835101dd02e604c80b924cd12ae244846b09a612ac675850e9ab33af410a8f889aaf2fdc78e8bf09aab1b644a64d539afa10a26a8c96b112a47da6a6d3450e7935260e08bf499c71e544084c998db233a264ac1c1178132462449216980708b44b145198a320f8a5b3c5c30a0d1666423859896b7156c8b84ac388862ade06e932a92c7258c601886f1ab634946b285c5093607a40dc81bf19322d9c9878afd1abe35a436c8937156e225494e896b1a9220843e983291a992b0636d9114956f2adc20a8d4c957f) (ReplayFast.packedGroup 6 0x21ec8d081d51cc619bc05f8e5688eb06bc733864b042601a40208885121e21ec8d085611cb6505471d87630906126c26084750e6a39923b1c60b144902fe0d78e670c96084c3b18e3b00aa50540fd8e5b04fe0c4438880be8ec701a402081af1cce158402b808b0936130423a8e650e5246dc734466f80d2010402d808b098216cc2f644758c4e084c325866a83ab0c941238035035e399c313835303c6220c2c1847500d106be0348325048e15849508e63007218bc0d781d51c7e1f1c736835303c6220c2c1847588ea12d4270849b080b0d4492941d5835e01a42d98187011e13142f641b58ac2159c0c3803d02a506be03485b3023617b2076c49b011d01a671981b500d2399c4038e33036a396c2028031043628a44418865144e38ec0768111020a2aba076c1b51cb638cc10d80311452220c4328a271c7601a4202859313d6132a034ce5b080a01a40ea8e6b0cde151c2ac8031043628a443d91a103aa39ac3148e570caa220c4328a271c76017c10583890b7e165c04c81af01d919be72d81050ec5075610d80311452220c4328a271c760a3c72b8053020a01d2034ce5b080a126c0ea805100a601a471d8e570ec60a3c73541d58936396c0828e5b080a00c410d8a291106219403987631cd6193c337832503aa09f40be87888ec700c410d8a2910fa229c43d91a1064a091c3148e570caa19bc7348719060609fc14891411c7519be31887570cf918a61468928880b00c410d8a29110a243c2d98e650bd628ec10d8735094a19ba0dace33036a00c438884051cd218a43b18e67043e28a4442890f10121d443b28e6b1cca192495b48098ec6399c2028e690c521c442d985eb0ea64abc73547638b661d843b185ea836b38cc4048311036a284c01885bf0b2e28a443d88832342219440d8e3b035a014407c8a23152128a61928247227e18b43138e6d0f8e399a40dc27f057e0adc73592bb1cad06d618883250b7a16cc73781b504e209d472f8e6910261fc468f871508a239ac15e8e60836b0c942df85bd0b76164c2ca8597043e08447338e5707724cd415c82b51c7639ac2958e61036a206c7c787151cd209cc2288e5e9427087c51d4325864a284c1898455064a16cc3b285ec94270c94404c5b3023a17b2403c56114511e2671f8365142511562d985ee880b16cc3ae9230866f0f841fb8bf6864b396c51783251cda0d9c4048e6904ae07a43e28e6e864b396c51a82571cd20c9410e820f0436399c72b8e33039e195496892c7144a28b41c482da864b0c9419f8353142638fa192ca2b0c5a28bc2b281e110f6220445591a908aa1fa43c48a13080a38fc1d183251cba114c19b8e608f130d6c1b28e5d146238fa22ac561236e398c22a835b06ca397471f87730ad61e2222ac561236e398c2b28a131c7e15ac3c48db30ee6201c72e8e6f066e11547304a359cb628d41904a3b8f92399a51ac21d041e086c7338e571c664b441c484531cc128c619283a3081128be5178e67043a397c12a8320945f397c12a81e90f9239ba516c5650ac618c490e4a2b8ac200e48db8e629453126c25184a51cc64f4c7324a2780a203ec03a4a138086508a404c8091425289601d85630ace02649ec4a23837601ca50fc50b0546223c43680ce943b46248a48700942f1924018821f094a2856932913e942718e4a074a0f8c06181438348d58b42235228fc5930a3e171a505c49b243128162ec85db25490f161e383c49407280c84d87272141280e38a871b213111f623e920723fd27fe2a58174908f20dc566461f908e187a4ddc2ef1375194e2448652911b00e444646098ba2182242dc5d5143d18ae315885a93fb20ec91a49f98e6650b24fbc84526d50ffe42583fe93e71eac75849f1859e3582192c34b06490cde1c0833693df211489949eb822247124eec10d271112d631584b493b700fca09470b85921c2a233c467003d273e01f9416939709b497249c584f24a52053c0a7274111ee2ee847a92af007c4ab458b8bc6162a4e1c431269926fe29893409377031c99f46538b42194a4d3c4e1238d265641e92f2931b4ed49d949898b9a4882426c5db1099260e2eb939a92f7207444c930a92f345bc106497380764812198c7e30661230601d809d25d522363178f6d038920ce02d8d148fcf44b47f3821f1e61079e024836903cd0b460238503099a4862147c2d1051d1bfe37f90aa8f0f1e1c3f38fa7042e3f423f3c213041e423a3c3d0171ff608747c647718c561e1a30ac605118118468328fab068e3daa304c53325010dee165837a89cb2f740f98c1a880320f420f8400889b1c0c41943718e020dc42be42a18dc6107c41141378ee2167444640f5a3ee23d447585d309a611ac272401f826e0a8400f89f7089a1854308921f01ea1c1450289bf243e1f9c4ff883b0db2185430489731096280c1fb85d516d227e44ed8eb692e727fc30a8609045a21bc3658ce7226d1f9e0e0897a80530fdc1fd401f803e4bec0dc8988803f007c01440f58c2a18443d58845229a486c384401f8542007c0dc89ce803f007c07a870f887230da07ac1b901e9186636c883b104503d652289ef003e4bd44b383c10f9e20e43f4844d0c2a184430481bd0c3225e427085d1248a349436589c313ce1c1418286d916d21a7c22c90a0803f007c07a44638b9a118a07ac1b91389)) (q (ReplayFast.packedGroup 6 0x31626a7c1c118b1182630483f92489352e166914081470dc40514d49814e0f121b8d18906e110be3e787a702c210bc201896712d20f0440587f524b21fea2d6d1db0b5a477250ec6d90f9e174434f84d3129a23a44aa93c280e316940388a488a3f147c71386dd1b21147e36d92cc814749ec50e93570e91018603085930b8e147c0514d4586720d120f6c04503d9158e1f88562866f0cdc61483df1b39350e5bd83f7164921fe7878fc7043e4392130c261101d153e06f854f0a4e21fc2e1933c9a83324c107821119cd32662dc83d4992f158493493ee936b26d464c824f192d326664c8fbc9a77003c00c80bc9a73014c325925699cf3b9c1278edc996f04b40bb4c9b8caa4f8a2fbc5f50bee1b9a64cc9b504963e9a64bd047049241aa126c24d192e326412582591f3932667d582531f29325e126924304b640e263cc09d18f1090e04e82429023172c46a47918bbe1f5c3c88810992b3e147c3824b1f11324e6498fef04923fda649c255049e3fb2117c685045d323e01192e6991b178c9c84c79807602f2510c56114412e6610d909e96f30054013815896ef006c007815896c7039c6f64b5f8a7611ac2734acd8042004c05a4ac580224a2255ec03d02a12aee2ec85ec9573002c9634aaf818e4902549c021206d1de61e6877907a506de5558bdd036e31e252ad31d22851dee5ec9162865b0cb43bd48c5818e461a1f5c8bf07d62312528d42f1abd29163e792f5053e4912521c7d5107e204a520c167031128f68a2800694771eac4218f1e946b0b9422f49479f22251c1494a318d3e20f42d44a2f814203ba516c51d0ab9076603981d9257528ae1cf81589453189c10f913e8d9f180c367478b8f161dea512c10f24cd288e3e485f29427074438592ec94130e7422249298bb64c621c5c38b0b3d22c62a693528fbf09f412681e88fbb1f743ef86ab116122de7868f0f0fda3c221d5d0c7216a0eac8274423884607cc45b466f8cde3b422d8c4d30b620f3a380c011237118ce31987990f9518ce31a86330e01236e0de8a7c917b2ddc4d28b7891574efc56383011ad9220e2a6895291030154325828b1ff119be337900880fb01f40c4487197ee10445f8481b907a2e02404c8452505201e0dc8cb690070a5414e900c8f1306fc5a64763917a232a337c21f1f1119a65ea862b837a2a322b1c3db27710cde1fb83e118390c862b18321066e171460181e90cd229e44378d2517f6300434f853b216e199c3a08583127218ac22b841b23e119a62b183370b8a126c0f481b90cd2379c57e866f157a2b14144839f157119be2b183210b8a126c0f48c0307ee06e43348afd1bce21bc6928ab7081a19bc5008d671a960e7c1448d3a8cdf07a446588cd08ae0f0497a8d4f1aba49246b346698ac60c8419b85c5180607a4549886f1a4a324c64b869f0a7642dc33387410b0624e464784570e1e4bd464d4337837a171424d833715fa325219bc1bd0ac60cdc6f38c94866f300c19b82f5180607a40e08c050c7b106c6be91f08c572fdc3878c048ac7158c1ce8d488bfb484c64c45838d3e4c1c3d9456398061fa40f485630b0621bc69286d1073a32345c08d43073e379c987869f0ba2102c6a08d391a8a2fd4744818d1349160e1ce8aba8ac70e740dc8bf4896b1a7c5fd44758a9a3faa1f3c2c304790f5e20b841b1b1d0d8e31a88da864b0a441814323907231c2152ce451d5215ac74d427784ee087410d8e3684ef38c41108e5083cf1fcc75241a1842e06820e5c1b9019906d62b0859327da4ea402084cc835f3a7c3f98ea0817f0e2416692c880d301a47248277017d055e3889362817f02fc72d84591cbd02fe0348e4904da01a472491a51cda02fc03481e71c9102fe0348e49017e4b9473340bf9c7e01a472491831cc615ac05f85970312164c05f8663099638cc73184a30ac205f45cc40bf80d2392401f85bf0b7a15842d994171cda02fc71f815725ba47948c1863d06c60d747318e69102a397c72e83d50ad61fcc3158df907ce258a0abc06904da392205fc03f0ac2159c1b4818702ad01a605f8e3f036a01a20a0c75b0d9502fe0d78e670c4e01a419285bf0ac6159c2cb8035028238ec0d680bf1cb6087407f803b145221ec44291a1121e068472b81cf00b600ac99b83511522126c0d392b51cc227c473540bf80d2072c08c80be839700d40d78e670c4e1c440e58e570426192c3348a2883970c941838069028238ec41992c51cd60e2473082a5039502fe2df8597028206b405f8e6d0b7a159c2ca84751cae0c4413f82b5266a39840e583cb07ae408a0e5ce6100d220cc73580bf1cda00d40d78e670c4e0c9412385bf0b7a0dd41c18e5d07ae04941a381e310f622ac48681cb06460e942fe8e5f033a0d9c7378803080d11d60a08e3b006a06bc73382130c960154514887b234207ec13f83108343192ca0a414180d2043402b81af1cce11d40a0821d0426021c72d8e57056e0e74962414188ea01a40868057010e05e451280351452220443880bf1cda074c72e8125068e28240a083670342397a23ac03b00d1075602093ec817f02fc1928247006a06bc733862706a6078c441858300d2075423a8e63096a127c08d8e6488eb01a419285630ace11d472b81cf00b64cda0eac0bf023201a205fc325048e00d40d78e670c4e0d4c0f18885121e) (ReplayFast.packedGroup 6 0x1d2c0ba43f3967a2d0c5a386531689077e0dc81bf03be1e6c3c781c10f5634942cc801f12e24e642db916483bf06fc1cd88430f560fcc4e08091270e34940ef8599003e15a451d85f9101a023c2118699133626c44d489a31a6a26840f980c700de3aba34cc9f30d321eac2b48843267628ec23e8599003e2d44935874d06b60d74376929b25fa1f7c17a86fe8847210c5318a5f14e229944b88a5b031a1f442118b5087e7166400f88430f563d348e986ed0de217bc4cb86a90b660fca34cc7570e8624248d345f990860d7c5a88015004e054a1f9d3fd10861eac8e98599003e27cc9848267003a009c0bb895683bf0f7c1f98d6703be2d72211c3150845032606485f9038215a440088450f560e7c4cf88290dae1a644378d47249606e46508cc5199a32f4329c13f1b8117e60e080c9037208b439c87ab108a0e7c4cf8829226615a44008461080e282413f82c905a60b3c15e87030bf220f45518ca3199e21bc09f8cc72496194c65f45f9a0ea40447a5904f05ee0bf402a809501e603342fc886922ea08aa39cc1c10372211438787ab073e267c414856910021ce441e88f7045a211441848f78f5621144cf88290c0618143848d47045a2a8a39cc70f0f5621141cf899f105244cc2b4880111ee1ce41168831954620c46a388d18c1e38fa418c8450f562a8c3d191ef13e6492c33e47399002211489987ab133e20a447b870f0dae10343f483f71062117c4688739127e26ac30786130e124a446a38a9c93571b5c42287a313e6198c39f852d0be523de422812f0e1e180c302870913e220c46a38a9515320c4454881f3200920c617682fd18ed1aae381801f0d55200642287ab02ce2bf471885f30bde492c2a385b30b72167c0d684bb073e1a765288a408d3306e45504665900247ca2b8ce831d0e1ca4745446187de0cda1acc5bf03590d5e2dc81ac863308ec0d141f58f06105c22f93431196233434f869d0d3222d4459867106ae0d642b888310ae60c6401c8aa703ea1182064c0c9037e199445ec1c114dd19960df8665027b070409e4665845a199441e87f9837e1e260e08a708ccb08b40df84d722d22bbc42281c119da17cc5388a650b6e176429691f314d21b5c34f87b30c474ec439e44d7888627ba26ac845024511b61ef83f715f104f60dc8a58826b105c15440c98b9e1e24577822d108a4c3c92585f10be627bc676852d088611042db91f30dae06fc09a80c9107a2ebc5ce8ba723ee12242d0846b11ee245c35d87270951032642285f10be614b467685b723e61b5c0df813513de10340644135975a2e6c07a8ba4819321148f986d7170e0f7c0c685cf0ad2157c0648155080e3df409f88bd16f503261ef818d108a47cc36b85cf0abe39243be8e51026a04f40648b970b4211ac476920d0d3e2eba064c55f174e2db45be8ba1135a26ac5ca87d10c461fe417685e30b4212244aa895f12ba0c744798855120e24fc28984d509ae15b439f80c908da1992728c7ab0ad2211423e855f1ca2395c2358b97973a26945cb4e57908a3dfc1b290d29ca32e9c5ca86231dc220c2724c84523e627cc13d8e45a4ee19f25c3cb8f17222e2c5c38919171138fe30987089c6f199c39f40718a6a01c23c4c789037e21142f881b91689359e1ef83f7172130de1f783f719451e263c48c3723ea1b5c0df81b9234615642a68b43101a2d1c6e0813f167930de0df81b9169a20f45a54789845a1e22406c5db23ea20fc3ea879713e61ab440647899c6e38fc0dc87890f560fdc0df8b4b05da211461b914d081a1b5c22f87398d3e233446883c1127e28c46b387389c7f38dc0dc81bf0e1e2cea71dc69f0e7138de2e7855f037206fc5a08b4d169606341ef89a5108a351c5a34d4387de350a719c3c111d61a7c518856b0b5d38c62218a549bf7104420f8dfa9c3b1e9c7db4e158dba384e063930a9a9b353422f4e118b6a338267fc16719fd383621d925e9c0703a493691549bf346840e34def8b1625524dfc2ed137d374636d873c9b6749f413e4db1813204826cec22d18d532c60078cb09abf36746af8e1d0db636126d1c5470be536769268e2a9aff14c4a194d5f8dc61b646c44d4f8a7a000a1d9c7ab253e0eca687c0c12481330e38e906c8ec7103c1ed831708be1d8c1d64c59a4ba039c0d94ba3873e36c251cc99f12a11af606591468d631ac435e42298452250251bc3ef07ee36ca2a7c59b125510ae215818f0fa6368a1e7c54f108a08b47098e15079e374420d92f512de22b462c822d1c260fdc2a78835109e38445008d0e8a9f153c6ce8ba28a9f357c66185ef0b72059c0d680c10be614b42a78e11045a384c51c8a37107a353c987924b1ba6037408b8e0d1c0606246bf84890dba34fc17693b7211a128c77b482f8dee110c4174da387ca21226cec1bf18b1359e3be866313e5357617e8d7c879f35741e78d7e9abb353c9898d6699d31b648e08ce8879f0f3c6ae8ba2879f070c0dd87b5079e330a6aec54f1c220bb436d8d5d1acf330c6afc1b918b135766ae8d668a9f34946a743cf879e1b5c36d86e31c22153c70643cf90721f3c62c81bf1746357c410896711ba36746fc8d7f26263c746e88def079e0e7c6d14df985da34947084d9d98b20fdc0df8ba31acf20e43e78d5f1ac335f44104d4f9a9e1ed26afc40d082a07f46f74d5d87ee))) (q (q (ReplayFast.packedGroup 6 0x25160e08a72900f201c0fa87f8900f07d440388bd837e22f2403c1f5100e07044a281bf14c5251641e83f7037e106c97a896f115a280452d480783ea03240e081bf14e516c620a8d788adf066421b923a89a303a467f42a783722a920fac0c9054e13440fa839d0ade408c2d8880707be06e466c8c85196620ec411d173140116c60dc8cdc8adf21bc2e7855f261e0e7c2b785e5104637f46db8e171c462e040c684150fa616c2411c461107615cc0c687d3104637746ea885f135d208e3e9818d117e0a244b38da7191a36b22b9c83b1bea341c6e186d905fa106c3d392e908bd15be1cf8167261e06944378e1b1c4e348c71782ab1b7614c406e81ad0b7245b47058667192107d626882a701920e740fa81b90ade408c3a68963134515be3e783f710de173c9878573031a10543a6839f10622e046d5856f1b4915ce2b98b81073e118c6cd4573a61e21bc2b9846308360e7c41841f5873a06e40fa818d07ee21bc2e788231992336c81187b3107a258445688559402321a411c86f261e059c41188350bde16e45b048238abe147c5c0839f081e34bc6dc451f866a49244d289611bbe346c456840f140107d61fb886f0b9e28cc6ff8df119720e7c41e869f1b3e0e74684813f0f06371417e934303ea103455b8d7a89a30a9c28f81bf0372359c2688bb917222d340c689a889a321bc0dc81bf0b9e1f3c41c89ab031a10542688b4b174a4c3c4a28bad170215be646896725e913460c688390f9e21bc0dc81bf0bca173c2af8823168a2da4924856f168e25545a1845710aa10042688ce11675208e20a88390b9e4c3c39c8823080223de1768d7c8e7320e439c841510722df497a896f115a23da4d5cb8f0bf62d024d4c7d3261e2ebc43789af10be2e9a4a2d30f26262eb44378b71174a4a9c42fcc8d12cd208e987931310de21a239ccb6907d62dfa2fdc839261e2e2c4378b69171115ce41c8ca7261e36fc4378b691b79147e15380c90b9e157c0df81b91ace2e4c5de8bbb169e063441e930f176221bc4d2833489ff10f42fd42a781921ce41ce8739037221bc2b98945055609c46598cd9193a112c20d883b05da1b6c4a0896912d625bc40588a1115a32140f98a0106f20a9c1ec831504460f32138c86f261e50340fe83e301824b24206839f09fe2e0468f8d8d1c4636dc0f982e50dc60fbc806900104e2102a27fc83b0a3e13fc1f78d991b4e38746d644ff907626a427f87a71bba35c4680924110be28d227fc83b1f6e208c6c384ff1a3126a641d8d811baa344c27f8940855737ac7178cdd1c363644987940d05da105c713851f0182348c92081f311fa228c15549458ae61ce443781b91e3a32cc66e8cd9198e106c3d3883b128a32141cf8ca3186e04fc50088cb119a115c338861910461a4c66786d722ae32fa4a2c0c101c23edc66745738e7215cc4a281b912c62e0423189a3873e32824b1c7cf10720fdc43781b90b9e258c34f8b690ade511c4aa845725ea32b465489a19a8e266e04287c91e41258e41c8cab18fa4bd420d8d5c928b1f3c41c83f710de173c9878f1d281a07f4060840d073e1d344188cf51b562e046b681f30dc64a9c172894490631f3c41c88310d3e2da4a238d9514362552418cda119e6364c6ae8a4a8e9b20e41fb85cf0f064c34919457387ee1ce443781b9106215cc65a8cdb1992327c41e869f05da105c9a18783073e32922b9c3f710de173c987940d03fa0304206839f0ae62e0470c8d211b1e36e471281f3027e1e0c26992930e9a28d441a85f3249614b48da8e088e9b232c46688b50ce24a322b9d40d01824c3c1fb886f0b9e20f419a869f0e9a04fc3c185a912be258448388ad0d2615cc2348963010a156492589978f92133a4b1ca011a1920c61fb873910de06e42e78f1d19b6332441e869f190e0bf4418839f194a04fc3c185a912be2574483893f0d2615cc3a08cc108d2198c0428559099d20c666d852d0a7614c42f68cc11c2233423efcd7d08011ce60dc81bf0b9e1ce41948b4d169e2d2c43783f710721f3c5a2856f0d3e2da45a19447168e4c644aa85b508ae33842008b3a8e7306e40df846710de1ce44dc8b4d17062ef45dc8ba7261e3c7420d87a71076147c5d78b7313fa3edc29882ed12d6030449f9303267205c40b6933712c51ce643785cf07ee1f7c41c8739261e3c74418890917022d545b8895789fe4bd2484c83110720fdc434840112ce25bc1e088ad10b61a7c47bca0116a521a641c8b6d16d22dba418c41f08362daa39ccb4b167e1ce45a247df8ad22eec5a78ba9107a4c3c78e869f17620f8c5ba85310dba0bb4a1c873d1232030449d8b9f260638cc2ac816d27ba3e023a6cd6f137e36ba39cd2f50d3e261237fc2ed03e91bde244852f11e644ea364c6c920a51af6466845e889b14d435e41b388861134074859d03651bae22182da836f474c21d859d1255032606493ad036e4cec0efc015004602da0dbc0c9133e1eac0db938302e906de06489f70ad2077c40080c9073e267c42186eb073a27cc4a886f72596166436b933b275a1dbc2ab81b72332101418f41b7836e04fc0dc8c7f18fa370463d46eb8b32007c57a81748d331bac977465389de13ec2e345f983da09f21f9d19904f9077e06481b903be06fc4cf89510dae4cec2cc85f909aa0fca2fcc1df07410fce48183f28847) (ReplayFast.packedGroup 6 0x45c428c9283106a1584116930f10de4eec1cd8953080e08ec5dd8b8f17722dc45d68ba517361f44153c4150e9908ee9878d670a5a08ec1538b73172216c45d78ba7173a1f4c3a642a7a61e17543e788690bf60bb420f86db085206348388967022e23747a48803075d08ee5de8b7517622ea45c985d50dba1ecc0c687d11bdd05c62eb928309fe0e6c0ca87c524e1052611680291ace175c676814917762e045c78bb925ea1f940c685d512ce1df411d82930266068a0a4c5d719da05245328a6314e60a9c52d4149845a359c94188350bae33b443793bb02922ef45c28ba917261ecc2078961115a28045ab414990de4c3c6b3868310de4c3c2ea87390bf500a694188350bae33b41168329005205245b88bbb17020f5c5378bb9261e21bc9dd87cf175a2e943a68b9a829300a419491712506158411681490f3a0a4c7c8937708d205c452d8a7122d2298c52f916b07ee07cc75a8ff682e34a0c41a85d719da08b4987886f277605c434185d5121105c65de8b7517622ea45cf86dd2875052601483290bae33b41168d430292298c52f822914e505261168d43250620d42eb8ced261e21bc9dd814902e21a0e3d68b8282e31754434840112ce0f0442d869f04522df20a4cb8516ea2ec45d48b9f05da105c36e8d2d23ed00a619485d719da26cc1168f1d086e4c8478c897114e2298c539925d02e2038c2ea802902921df49384379845a2ecc5a48bb50f6a1a0c1fb85d5261e21bc5d583cf0d3e2da45db8aef108a33b45c685b7031a26948f9891f1d550d5622f88cb119a22d4459837906aa07c41088ecf0f923bfa4d4c8ad14010a9e20d883b054d26364279282931329744264981933e50124bfc30105da2b4a21fc845087d25162a685590aaa25124b6cccf197e1dd46634945995232b46bf8caa900f201c714883b1c59247e42287ab253e281246ac23105b122f63cc86770f9522ae29791b490bf10646f547f99bf61fe20b1c163162d206e18b8e7c900f20e441e8e2a8ff310546bb454f886e03a42a785248fcb175401441498f3a05220a5c7930d55039e0a3814b01cd125648f87e522b613cc24a44619ace0e7c230457388360dd43d6839f0ae60a244118cf68f5b2ebc5d3877517391e266e18ddd1baa372c20a9273148d173e5c085cf1bc62da46ec477588364a722d8c41f0b611d363718d51254d1bfe2b093df23211a0e5d9883d1769173e40d8de289570fbc1fb8dba87bf463c36642a787be208a09ec3570bd903d62d0852f0955035e00f80d681930d945204097812e03d409e80c9054e06e46b5839d1a4a07044d48aa2854f0e7c09e40c98192025c07a8d2503820a9a2c4c7ad0f5240ca09ec0f5012e06fc692813c81eb025c6b580f48a1f143c6e284111ae5143e20b840f1af504fe20f841b159103d607a8167012e032499d8d25109e17cc2f78ed50a5a152c1ce85b9228606b420680c1073e07042878b0515c62bfc586813f1bc1143e2e785890e9a2b6c56e8ad915aa122426992f51132143a2c4cae5160e2c04587878311aa122426994408a272bcc20b8ad281eb025c6b580970192144c0df86ff120634942c4933b038205d48b2808313fe29a45338a6b0a5a10f407a86e314bd162699d8683038227fc5318a710b1229ac97a87cf031a217a37fcd251289144e19481bf012e144c481933b1a4a1a0c3c485e51a4a157c3e781c113fe298c5338a6b25ea1e9c2d08dc9091225a452f859102ba4c82341c1c114d1144e0df80971a4a03244a243e98b3a1f2a04bc22d012d0ef627780ba8453107c41d82ed04510e164a0896f115a0bb420f845e83eb0a245c041cb88361054573409783ea025c4d5809701921bfc0fa838503960ef40e084150e9a0e7c57043bd83822c621c2c09703ea22f20e5c1c115ed025e04b86ff03ea03243fc81c102c72c6c57c846d02c60e745784163882a20ec45f828912de22b450083e8812f07041de86ff03ea072c04b8163073a10543a68097107a0fdc4c5896f115a0e7c4554163812e2b2c20f874d073e2b5a04bc589082a1d340b183f70b12105441e898b11ee025a0e5c1cb073a072c1de86ff03ea0e1420a874d107a0fdc1cf8ad510462aaa072d2f5135e25fc4c080e515d50fa61cf8aaa870b20f41fb8ae708364bd44b788ad14022ab20e5c27f077a1bfc0fa80970b1210543a68163837e0e6c53040978f9e179441e83f70b9e157c2c4818d082a06fc53188bf0f4e0fac4b3896b12da29a446e83c10eea225454f8ec7075e216c1f4809714d6263453386830db212242d0889b070a144c4368163039516260df8a64877b07040fa80c90dfe2bec0df8a730fa220f41cf8ae513120ef44aa85890b0e22d48a5839d15e51bfe0fa86ff100e26ae0e08b16900f1bfc40381f50192070458d839f135a0ca44d549ad95c60fbc41d8af10372106c5518de727aa2b44114c22908bd26ae0dc8aa2934714b48a746ff900e07d406486ff03822c641cf8ae108c606e45c0832915411bfe40381f50dfe07041cf89a3073a06e44d4ca9908c62a5a4d1c83d07ee379c0fe8329131610344b7874d115a22ae455845e93174bd42008ac88dff070437f49638b3e002ca2946ff8dfe0ca40fa80c9054d1bfe40381f50192070441e83f70b9e262c579839f15ca04fc0dc8aa51bce1bfc569480783ea201c0df83290279)) (q (ReplayFast.packedGroup 6 0x29412245d5873a30c22e9c1bd1509173e0de8a568b6317449ff45ad8b2e29d40e18b1c8b2f06f40dd8a568ae72a3c36d8a7a896b12d46008c5b0d4e31ba25ac4b518061a8c62e44b58d4212d21e4c3c92375158e2a787b487bf4f7c1ef454f8f9e07020dcc5610371147e2ac81208a3314d4287c5a50f4e143a289c5311439143e36c84890b5913d6194840689b30ba4a0c44ab8dc614cc063920a892f50fc920447380464a3a236c0bb0bba4a1a230c41b0c31109e0998a4087ef46cc69f8a4086af0d5c2f743ef85da27f420f8d7c87d7150c26c854e87af175c93480b70e02260a18bc531062d0ed60238e34851317441444037806e1dc211dc7d304750ebe3ed8698875b158c19b41f58e3a07d21bcc5971ee10d960188a28865b1f8c19643558f521e2a1a5c10d12e50cd60238da8822f0afc08b88f8863314bc47d4317907a50e2155c03508e50a2641c8b6884e3210c5a8423b884e2122079c09501e507d614e86c48397019c83d41c18b460ed20dfc5d704fa02749e241b9a28a4f120d1c36506ce0a4a03dc6d900f624da0c6c16b087a31620b8c6e31c25058e28d859e8293134c455407d82ce13d403e40978fba1bf2014c097038200a44278d25028f4a0c3da413f882e20e44ab40d990861eac45e878d0bfe28e2014c1b9038206fc04b8029029203640dc81c1027e2a840a3839d1531051e2eb8ced154a08b4551839f186e4a0c41a841b25ea25bc4568a01152104fe11681b901b245c429685d719da21bc9c9839d027e2e046668cd919b6331497a87e50baa259c3be88eb23c63e4209fc39d27764e4c437822d03720e7c06c8c37250620d48b8813f028e25b46594147928a21bc20d92f512ce25bc1e088ad10b62804641413fa7764e4c437822d03720e7c61b91710a5a4a0c41a85d719da332466e8cd11982174c34f84d3027e233449d885508a61d043338c86827f1a7c47583c109c603969ca8a3081b34a0c41a85d719da0e7c0e081bf01b2039409f8ae11632051c1ce81f515ed051e1cf8ae107de175c6768b19159e107c1168b17250620d41948b8125ea25bc4568a35156504fe07281bf01b24a0c41a85d719da0e7c8b8822d0382051c0b1839d08da111c203940d027e45dc86286db15922b2c1448ac682c707040df80d901ca051c1cf822d0652058c5788ae315a20fbc114416395be0ca40e081bf01b203940a39283106a45c41fb85d51316259c1e081ff0efa27ac7c84147a50620d42eb8ced073e45c42b0822d09562c6c2ea8147073a05c20a3c97f15a614b419481fd15be144c060845f1196233447983c1028e2c1c34f94390ff62c3c3e68b12828f2a7c7638b0f228e2c02072c1bf01b24a0c41a85d719da0e7c0e08de7073a03945c08ae116320a2457b40e5873e08b46f381c1037e036423685d719da058c1ce8167126a45c42969283106a05c40e587cf04762b9c56a818d15d228743d98aeb12aa151c074845722be06b441081470b861b5c24b80e4831b06343e785d503822a7c57589af2426259c43b895511ba07fc1d6834b034508ee11685d719da379c0b1839f250620d41ce846d02e2072c97a896f115a28045568289155505c65728af315f606343e8876305fa2ad206cc5d702ce24d4676928310de4eec23384f526e60e740a38171281a0364015860b0f8a251a0b8c167073a21bc2eb93bb014624d49b98ced08ce4a0c41a839f22e208b478e898708c2101c372818b02e22e0411d82711b6e0a246fe4271a776175c0b3893510de4dcc09985d525ea0c644b3423b949e38bc6ff8d211b72374c9af83170ec63be410d8fb282e32adc206898703160e7c9dd85d702ce24d44379373073a3c74372822d08c209fc0999393250620d4676917102e208ec2b987888477059c9dd939310de45c42969283106a1754418823b0d3e287442d895512c2115c45692f5140233f211dc23b19f6373c6e382fd0cce17f211dc7cf25ea21244b789a91a0905c6206839f080e14b419a85d302e2294c6f58d231b7638046e982fd062e0d520b8c33502e237146e68d0305fa199c2c14171866a1a7c20681710a3e1ecc73e8961062e22b45008cf882e310346848d7505fa280433393cc8293025c0df81c1037200a411687b510de0f3c0a48cd319aa20f434f817119ae216c4aa845725ea0e74657417199a621bc1e7822d19aa1a7c422924b0be6351c4cf8cbb0a5a332c8f9848909a61b5c8be86671901052604b81c10f6a06fc0dc8029045a0e74400930f073e28dc0a483e31abe05c42038447218a1fe428741718292025c11681c10f6a06fc0dc8029073a20041cf8a37100e07f42068171170238a47158d1d12ae36220b8c39d10025034060822d073e28dc403930f10de0f3c2e981710b9e09c45b482291b0905c6403886f079e0aac7108d8b0a6250e20a4c09703821ed40df81b9005220041168807073a0e7c987816710de0f3c13f8f1d130e2adc2dc818b0b7e06547b985ef0f7e167c243814917462e046fb82891c5505262068407146e201c2e981490b9e1e9c8f08df307d6387a0a4ce211bca36d4716915910362692014c22d06f2175c941917119da20d4296802914b22d2c5a68b4f118615345a28a1d168d00a694188350bae33b411680291ace05240b8823b14de29948b48a5f14e610546a9423b8f5e05cc8b385d719da) (q (ReplayFast.packedGroup 6 0xff40e18a79150a29fc56e924495c700a40e18a81150a29fc3d98add87822572483c3c30052213c4d58add166603243ee43c3908a147c3f4883507b2101c57183c3120e257c57983c115d228c2579c199005223344b38ae7166e450c2068af194022fba573c02908024bd41948ae5964e379c604495f8052317c5428329060218f4618490787b220d428f88450fd2101c57183c30b5e257c51883c1120d257e1ec88350a3e21143f4840715c60f0c2d78ae9120f2574194890692bb259c01492f5156d241e01481c314fd16be01486e4878700a45728ae715e21a7c518895f12ba241c49f85af17ae2f1453a8bd105120c0429f8783179e1d04408866307862f2a518c029153228c4615878318d92bc601485d598be2cb461083cf08c61752573cae500522b9c57489670b5e2f5c58e87cf084a2bae1ce8bc68b5f16bc5504ae980520f040728a990a7e2a3a2d7c69f0ba200a41ce81bd14fa2a3c2178a7e81cb1a7c1e080e50b5d2b9e01485d38ba62f32572c02902f216b2571c51f0fd2101c4228029109e20d41ec8c71135606f45e98add16660ca46f38b8115c31a9c31e4add909e070c4d54adb9c0a358c7108d5f05ee4ce48bd91f68b5f23ac1e085ae8197032c18b47f78db214e43fb4a998d3e16c240ec6d90a721fdc49c893b11e6115c1e0881d288e16349f54a6394c606f40e18b3e94c7298c0dd8a9895b31a7c4b383c10b61147e425851e95ab06f4547451f95aa00a4427883507b231bc4228c7315b2147c315cbd50652379c61c8229182d147e56a839f005221146398421109e31bc56a883507b2102c315886f18ba0e7461c87a70452305c182847518ca50f428f8fb695b300a41ec8407188e10541cc8c3910462fb2315c0290c552b5e20d842119652b56425802915a6213c41a83d918de21140dd8bd515aa00a44228c73106a070c546838586523c7461c8385182d2b560148c6f18e606ec5ea83d9188e1f4c20a802903862a34987886f18ca317436c89af0a62134c4a6896b1196225422f89370a220b7c28fcc530182147a569c84b16692b3e070854d15290e365678b3287170e341c54ad183762f5a567c029159706ec5e943778b960dda564c489158f17943d391cb25e92ade0e18a8e956b070c5464aad8ba20fea555c5d1079d2a8e0dd8aa2954f10845e14aa1805216b254ac52714e716d42f64a7180a208ba537c031043e129496d8364948f004c0218d44944f289c523485b871e216a239c6c708e529ae1ce805b16b129a60869436846f07446f68f5d046e111a523d0d51e0a128c86448bb813a22ea239c4730d6a02ea4b9ca4712e63fda51aca3525bd075e32d82c503ad25fe4bf8fa11dce087c8364a678736326a51ad2c100ca28d2532c0291509298615c831094bf3acc0fa488d843e223252dc00f25e1262e04e826323010dee707898b01f23cf208bc11706f5296608390d694a700a453d4a4f805230524d5c029151524be02c892e927b1f0446f893d135502d612380b4949716e45b34a4792e604947d0482d8f5647cc15e882c947f00a45994a3780522faa51ac063162128ce86f871521c128be38d872721cd28a602f8a2e944b017c5124a27944e432c2528f02944f127c2508f06943b03e408080028cdf19bc50e821304323af250ecfbf1e0e08448044a1b97da305c0f98c38824b0844773400d824a00323f6c7ed20e524862a68e4491a748f460a46a78d4e2482052c0a71a920292172c8d305d60b9453b4a09951a20e45474237846e45e2502c1bb17a927f630791ee9383098c77e49bf8946289a4dccbc3018629ea4d9c7cb0f5e0e824d8cb1910722c5a075c0a101d526b68f584bf123926ae0458c89011d26a68c2907c931704146eb47e58caa1f924c1c25721bd12ee02d803b023612ea4bfc97f1d7a08847df497f843a086c78349739ab2086c1078ed08abb126c2ae434b848e0d2a4b8c10b21ad25b6146910892af21f445380ff0605254e07f8ab285830b04970488d894622324a2c3e7255a03ac0cc91ba926b126c2404877894621da491c4a50c4e0d9493192b481d70b0c075492195160bac60a49138076046446f47ad893619f208bc2b30ea6045c3d691770cae474a238c2b30d1e11c2484c05101fa033a46cc26d230511c612f922a83f7131442a808f0f823222000c9211246468446c81fb000211c247cc2471225201e02b88069157131445548bd8936022a45ac05b10a922ce1ce92d691571d2c401487780661894434ca2719de4ad242dc3910b3d12ee46f808b097628fa42ac03b02364b62424c2810c9619ac487944a864b03ec19248318e264aca40dc213065f0cbc43d81c4900f045404548038c9e3b62400c63b23bd1fee53b8b1f00da2f8a3fcc21321c91f963e088168fbb06f45e947ad8a3a48023d4c30701751dce8d0918a806f1dcc01b478b80764d923c4c0dd08864c7a3b8d3151892106c6164313848e0c4a3b1c1c3166d1ce639c8411083e312239ccc0b082a3062380d43121c91a9e353830114f51a9e17786a68dfb14fc29d8a828dcb070c54246c59646070c53d46a785d229da351c5fb0db21b6c608435782ce0d5a348c69128511a6662f8c550a5e319a341c0c3150e032c53d40c38186031460845ff979a2f2c2358bd08bfb11ac61e45fb98e2306436e8c668bbb317c2358c54814b) (ReplayFast.packedGroup 6 0x21140dd86bd005201ec41a83d915a62cdc21087cf10de2cb41448a99165e25542a684570802208459186d701c22a5235ec07b0052165a2e7c0290b9d143658b8de714a501ee425807a844f3b1c60f40e5837a2f5203dc39f080e018403383d90a1a0214422886f005220d40728c7318ba18ac5f68c5308420bf429d866708be01ec4678c650d764e4c63593d70b4212c2072c86f00521c4457d8669044e2efc5e580e5179919a60148c5f17de3154072c69f05fa14ec33380e5249d089e43780290f9e10842d3854d272617b42da85c9044e2a644aa845725ea100441086d711620e746044227805230845f283cf05fa1e0c22f8931044d169e3e780290b4e0a2454c899917cd169e0148c5717ca1b6417e8d608a1b0e7c20383d90a1a21140148179106a19a431585a7151e2c5c5428ad915cd18ae014862b18e5169e180802912be2f5c62f81fd0b4e103435e495f82f2257c18080290c7a2baa5a2c02902f22d145eb8c5f18ce379c4dd8c18968b2bfc4afc95f15ce169c4b34aff80522f341448bce8cd300a441a81bd151a2a3c542842115322584456881d08bd169e29f80e48a1b21141cf84070052018441a83d9073a2bfc334850d0b4e2c5a57fcec7153e01846f38d5b15bd169e0148aff17ad14362ec85ed0a5a3b1c54f8029037a2c3c53e8a8f150e12243e784210db220844b3896b0782225428685a7044e1df43c187b5030e0a4a5a1cc31104630fa2bfc5d70afd2d060de8a78967f00a44ea4b3d80522f4259dc02917912c660148a80962f00a453a4b1380522f2a587c02915052c3636b88b0960f47a449c4b058bca4822478c66711e201c2153c7d3054d2c06242837e853f0a7c9ff43df8ac20f7a528d2a924bd1d8e92e8b628a3f00a417b82ed17e111d623a89aa87d70c0434f853f1d3e09cc73943c3979a49245e44061878621bc03043b78db22cba030c84500520edc5478af5108a00a41db8a8f0a3e1fa41f58407078617640cc81c3153e018459b43b78a3e0f0c014883507b21f3c3b183b714a22b9454f8a310db220844b788ad15fe280453b4aff80520c040de8af98c7a2f1a572c0290842106c5e34a51876e16b6014839d0b590ede3b1851f0fd20fac20383c30bb2213c41a83d9033213d454f8a4d00c3059c520914315be379c3df8a51076e01848b34a4d8f9e00a4526827f0a1e2b9452b83010c7913d63f484f48ec7147c3f483eb080e00a442783d913561f744d58029106a0ca45c0863d03861a9c6f38b3287d721141f58029151e1d8c57ac1bd17ad1d8e0148a8f01921d8a578c02905ee0c0453c43eb906a213c28f884507860fac56ac39f154128c60148a87037a2f3a40ec02905fa0c0453b43eb8f9e28c401483d901922bc41fe839b149a0fac40e92f512d6143c49f8a5716421fdc597481d8f9e00a453f8bf50d4220746194a4d95aa107c5264af181921f3c518802907b20e6c3b8850f164e2ca44118b1e8a1f176401481c31d8e2a7c2f68a7f15062a1c296850e95ab00a435387df149b00a43624a31805226ac3ee89ab0052032423ac1c316650f0e422851f0fd200a4427883507b20f0c132840708160c6457d8a4d18562f5c62f81bb166e0e749f48ad518320c1423a8c670a6203944668af081cb0f040728a3095ab1a7c01482ed08be4d0c465878311e631b49c7939318cd29360148a4d15ea2cb41ce8ad495eb00a40dd8bcc949b00a454c828912aa115c20092f5149a30cc57c8c08949b2a644aa845708020a243e7802915ea0e7458e8b2f164610840708305149a208257aca9912aa115c200828915e92bee014930f06523c7447b8c5f18ce17ec61d8c190d3e14c417684171a9923de0148acb186208a46074319805231c46138c5b0f9e174439c8bd303762ccc1ce8b8108c6100c1fd8c6912ce1df49c993bb11d63e446318c5108d20c6239cc7cf00524c3c1948f1d18c62e0460a84631b9231a49dd8c5084cb00a4132873911ee2f5c0dd839f166d23de01483d90f9e2bec5e6842103762cb41cc8c3111ee100a57dc7cf00520f6454c828912aa115c20092f507362f1c6198c09084215340708ddb15292be6182847495eb2bd41828029037611d45e74af5805206ec5e1473984ca1fa4014930f0e72317c34f862315ea0ff478e8c050da217ec1f182f7061a428257ac02907b2312456ec7710f6625844568af08c474c3c0148c670a621a7c1949313189230642fd87b305da188a39cc3d904ca2b2c014873915ab30c497a841b11ef25bc4568a0117c91ce6987802918ae0f641949313187e1ce460788f7135d2b2e987802915320a244aa845708024bd46089313186509960148265073e2cca132c029159600a463887cf18b61fa41ec930f18c6241c5c0815f25ea106c4b3896912d625bc1e0880b112a22b42d8837f08be12d40f882df11a60374132812105b2156436b91f718a1241e9878c6309a631c419493130f5e05cc39c8c150dc64a9c3a6896b18a222548b685590b6604f42cf80c1280d0f0e422851f005220d41e1890715ba2bd457c8ad517ad2be601483d915f2295c5428a9912aa115c97a839914fd2be601483d907362bdc54c85d295ef00a44aa845725ea06f45e34af580520f640648b37165a2a644aa845725ea2bce1cd8b2695bb21140148ab7120e0f0c422851f005220d43e7839b15c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0c9878d2524960df41ec8c5d165a315c6258c5b079e1ce43e78519119e30c419483ea81cb08b407241a38b420dda072c1a311ee068c50485630baa039459b8c7315ea174403085f30a5a152c63384d30bb903960d18839034628242b185d5166a039403085f306ae17bc2ab854b0182175c1cf8c5318ca31ac20380f51bce019c34e41a38ac617541ec84a903462a3452b8a8f13562a644aa845725ea17320d1c4a90ac617540d181ff166e31c41808af518e631c434f837d00c217cc2f785470bae315463683f708d6444c84682730da107fe0d184a90ac617541be80610bf607fc28d83d90fba2a641ce8af68a37173c58e41ff8ba20df403083d9118e17cc52a835702ce17bc206851b01d216cc2eb859f0f4a1ebc40f844712ce0f0454c81ff0b6231a43c184b507fa309a463c3d916662a644aa845715ce4bd457984068bf72cd40728c6f0be60d5c2f78547145a03a42eb93d707ee2b0460b41a38952158c2ea85fb18e62cdc6388c671376306457a8de7034517ee46380610baa158c25485fb06fa0f640de8622918f069403085d50ac612a42fd837d07b21b7c2f785d7073e101c5a28329184e1b86634846317011b7e5978289166517ee6378b3518ca17ec52a8357081a03047db87a70a1b0e7461c44a98ac617542548a57151e14344ff8a868a1b2a343e780610be6155c587850d162e051c244855f0b42231c2e6c39d14fd14365878061034a29541cf840d080e1d3428644a993fe17542e685d10ac612a459b8c670a66134c57a85dd86fa01842f983570bde155c06085d718aa0e7c8da8c6d185623d42ee85a10f0646fa254c5d50b9a158c03083d90952240c36f81bd17962f142b6928317a115b62e8856c8dbf06f497144a98b9a158c03085f30aae4a0c254840706521b7c1ab81671bce359236fcb251662118c59346bb983e313c2318c2e8953018494185d50ac617341ec85f312ba155c29687cf0ba21c441fe839f07362ca43b88993131e2cbc5958b31164e22fc26984890b4211ac3d383fb12d225bc8ed87810efe1aec45686e10dbe12a403d890a92bb0df405d45cd8ac617546398b3513fe03940308a55081a0e741cf8c39080e1e9c6f385cc8ac7158c0e18a0891ef0c8c639883b18dd158e55b806107b223dc0e1928314fa158c546494d84263b6a498c17900d61fea47bc5d506fa23dc0e18a8d163224c44d5839b15c524c603092830f6a168c2af8ed513fe2c3c1cd8a8714fe122458249078f9e1f4c62348f787fa0e6c0e18fdd151a291453f45d5845a0df403085d525060f3a2eac37d0baa1af639c8c5c8bab0df435e8c5d0ad223dc1be85d491ef0f641be86bd18ba233e62f854f184122c60de8bcc8e7320e462f46bd86fa1af4372c39f16591af61be86e48d4b122448b456d88d616843c1923f0ad91a061e78c2108c630c231ed3c11799188e57f8bd28bf706f427a45cd982e12ac63245af80523192287c02918dd13d60148bd4878726c441d883d16350e361b389f286fb176403085ee864720f4191431d8b46157c6318c5118e22b245c0431b8b9a2aaa16ac2d505b505fe02c805d22cd04ce0e18b3480c3213c030407b85f6117a030c3c3005201ec41a884518e2212c63787cf071a0184099886f0652316c5c0873925ea309c4b383fd078249146004133805211d2030c38d00f600a44228c71109631bc3e783c3166627844f2806100ce20d41ec8c4509ea4c3c4378c6318b617444838b8102be4bd41fd896712d21df41e08681288e1a9434d831b18d20a4c9dd813318a216940bf431b882a1e9c0af92f512d2202c1be831d06361a044b387cf0abe168c6468ac702fe064c245848d0272216227ac07b00520f0c23a438d80f600a41c683c380f600a41e1884b18dd0f0e1e187e9005201ec4f389e300c220d41ec884518e215fc20384f517a60e746f391711702374c57044f580f60f0c0308029037a45c408d8a8a878701ec014884518e231a41cf8c2708c60e161ce8b8083470e7c203407b909621140d186bd00f61c4441a83d9070a0f0c20384f510de2bea27ac02917ae2f1458e854f17a221bc8b8854d15fd0e16014883518e62f54987886f18ca317427a8385188d13d629886d9005210543e9894d119628045f643c38e2200a4030883507b20f0c987886f08120ff41948f1d096a1b4428f83e311ee319c62f85fb0a62428408f911e881321bc388802907d6317c624862315b90fae4378acb073600a461f841516862f921e1c0290d7a20d41ec8bd707860ff45e082f7073600a457c43c38d7a00a45eb87cf106a0f645e4841510de2bfc1e1854d12aa17b422b85b5080220845868bc28347068c422884b07b220d403d840707d610241948aa0881300a455a802915422adc0148711038629f453f854f12ba1ed45268ae90b5d0fae01486bd00f620d41ec8b35163a295c59b83010c7a13d459341a3909621140d183eb00520f6420483fd07362ad40148ab70052070c3da8a7f14f217344ae86a1216510261f58029156a20d41f58029156e0e6c3e7850f15c50fae0d1802900f62cdc59a83d9166217341f583fd07362c8459386a1130a4bd21f5c07b00522cdc59a806116521024047807b0052295c35e8b1d07b222c459387af02e63b1c5968289165e151c1f58efa916300a497a896707823b1c3d98b2c8d7b) (ReplayFast.packedGroup 6 0x1ff61908d3c8a6f14dc9b38b208a6f2ff429b8a79037a2f0229bca7903d2300c2e2849b0a6e122457e8c05083e1f3c46247fb80522ffa36fc2df0dbe1b923fbc0290a1e0fc461347dd8052315a3d0c029138d1e4e0e892388f1b1c5438d90fe8f173cac10890268ef71c7438b8fdb0eeb40841088f248e97309c1ed8c448e771c4c38b911c8e7300a45df4737a84242a4898873522491cb60148bda8def174c84790990e2e426a2e9c5d30e521c7485045d38ba64242372cffd0e4a1cbc89446df8e3e1cd488f46c58e461cb489446b783963c6c67888508d4b035c16d4005800a0932174c2e91c6d1a7629885970db224e439b43318f1a0cc206bc0e101ad030e4dc80c3018e2f3a214cc070852307234cc029164d0bbe21486db05de1dea216c42d09550f261e482448d031ca4836447788ee2a72154c42d0db60aa21f2c6b70d8e13cca0541c18fa20f940e043a9a1720ea482a4669983207cc61d465d8fe23cba31ec3690e91081610382050126197494b806322cd18ae62f8c710d3e31ca311c77726e1188610382050c1e006c19c4485922a10b424291f08bf71a1c382446f88de15ea2eec06f1491175612380ba85530aa44a045d38e26424a1acd2c906b24dda2e7c7a7085a20922d3c43b026e294487645978a6235522c1c8370fed0fbe41d83ee87b320ec1ec452f80524f2218cc52f063103f607e8a708ac7175c05142f5848e0bd228dc22110ed144e310883089d326b48c444d980c2246a254c02926290b0e1618a2888eb0adc512444d821a1e2a205c0610f411026030884c86e701841b944078a0620021aac7d706a90ff6030884087ef1a3c50943eb80c226221ecc41510450ec610c8d38871b20f42c1413f87e204fa1bec8370a250dde6498c9485c3085c44042a9926613620d8c18b0361089611287d308220b8436d842912ce25ac46e88a112fa0aa40c5921486cf00a45eb4273805231ca138ca7b01d22a1a135c2f117d506ae7b590870ad6428a064c5d113490186014822d04e206ac064899f06fa01841ec8407025e34943d5913323e61ff41d9840d0dae09ac13983670dae0ddc2f785f31a8e492c2eb852d08fa0e3441e869f222635a41768d4c871b31a46318c510f0647dc9c6881086ef316c607883d05da117c46588f31a8e492c62b844d18950d9e6108c27180e20f434f938709ca40b2139cc5d0a1e17bc6a3924b0bae0ddc629866717d909ae0d5840700c203241ec837d04e244cc1d8840d1a4a0ecc3fe8d9708162f345ea8bc517a62f0c41e869f05da4d0c85d90a5069209ac7f34271845a06ac064837d00c2101c0978d9704e22a1454687fd06ce26ac1d986a704e50d9e5298a7514fe1664078868314ee4e1c17281f313ee3cda138c06106fa03240d584071b2e09c445881bd17aa2f4c3fe83b3060209ce34f883d06224292138c06106fa03240d584071b2e174c0de80c90b32007c0d58407244601846cb899f137a2f3c5e1913323e614cc06383b10dae09c4928877d01b223d43388ed504e50d8e0de8bc486b7070c59741ab845a06aa18cc46b0b961a920d5c31900c24a0c1b3924b06c603241c686630be6153467685b723e61b5c1bb87ab06fa11f41d981ab07d60e7c8c693ab0d3e11ac1ad43eb873e4f421bbcc6b18de314c63285a1091247dc6758ce486cf06ac1cf859686c703240308ced071a17cc2db874b23e50c8e595846b166108fe628921118c506ae116806125060c6406487ab19da0e342f985b710521b5c3a581ab2496153411f8bd117aa2f4c5e58919179d08fe03085f30a9a492c064838d0f5633b42db88290e9609ec11f8e44835701841be80c90be60e343d58ced0b6e20a43a583b30dae4a0c1b185c9063206ac5ea8bd314ea1a7c19185ff06b720f488943238d3e17cc29686631b462f3c5df84d305fe1cec992893a8357018406485f3071a1eac67685b710521d2c29686630632365c11f86a703562bf4191837706b62ca42c18b3286b70d9c2c181c3163106ae03085f301920e343d58ced0b6e20a43a5823f0d4e27bc2d9827b024625e46d1839f0972458418881ab06460d6c1bbc83d08e90d9e0e18a8a86b740fc8028f41052a1b12191c13315190c66064837d00c20f644ea89d7071a198c18c8c5b06462f340dd86e4864733b42db91f30dae27bc206822d18ba17cc2968443181e20f417693468633099c1b3835b0f25099637b88e883ff24c43fd806f1655032601480c8834b20dc54c411587f213a2064c22d0191039609d8f7e81930184072837d07b20324639837718e20c8c08a924b0cd104561cf80c9166e2b441bb806101ca0324639832306fa099462f8c710d3e0f64987924b08121a6462a92831e3a0ff456d86d1134d032603080e506fa0f640ff8a0d1a8e4a0c92580c9073a2b9408a81a506461a0435d85a7184e15b463441a598ba31bc61c8bd518ca314c41d943c822b0e7c0ff40c981ca01842f785b90be628341be83d9034a29541ab8987022a0e74064844707d60c8c57d831887d718ac63742739626204459e41ff87b201841be80e503fe18f41bb85f30a9a09cc36f8b3484e709cc50243779a4a0392139c1bb0c4507fe03080e507b2492c692928303fe09cc194839b080d09ce987827318ca314c6378c39063b20ec3ba4273a61e0c8c36f8acb063a31a20ffc06101ca)) (q (ReplayFast.packedGroup 6 0x1843ca92a31d9a251a03ec07d005231c44d58a3f045a143c09c81bb17a60ca478e8b81149e12145f54139805204e44378c5a827328fc0148c4506fe45b420a822d0a1e1f3c01489e513c216cc2dc85d718d206ec5e9930f18c6134c09c8b810f5e05cc989859f035a293c24380c10dc6145209cc4d30b46157c2e883e10f9e179497a83fb158e259c3c0877f0916123433883c113be16c40c881930d36216409c846e86ff1054116850f0f9e00a462885a506fe175c634855f03762f4c9878c630e9a122460a8ac711010dfe0148c510b4a08b428783e1082a1f3c03085ef03762f4c9878c630e9a122460a93131702057c97a8ac712d225bc40588ad0f920dfc22f8a37042e3a1203ec22d0a1e00a4638839f09ca01f4941839d0dc102c605881b291034c4c5c047f780f6221a3a5c02918e1163601d80431e1205f47bc413f8836496a03ec4e500f620d442588450a1e00a4638807d073a2e042318c69037a4e4c545407d8fee31c428784e518c60e143e7842111c6058423192f5188a31a40de896712d225ac4b7917115160f044058895115a15642aa837f08be314462d81f105be05243a691f70b62030460a86d711aa12d203dc02900f62114638407b80522f4c014807b1516278c41a886f261e316c631813f182a379c9898987188a2e040c581950fa622fc03e8967191a31a40a6874b0476139209fc84b027e143a03dc029106a212c287807b182a04fe51b839f09ca04fc1c244ab8a6612ac2c688c480f700a440c8de7073a31143b88b8107c247c44b788ad00f62faa43bcf5b005521c603488710496092472748719ce2093c7254851805229da426d1a113511e4e86b8fbd04ae41aa00bc0170f250f9600b83e48f6f005c3db4763802e1d8a239c01708e508de00b82369083005c9914665802e19921f5c01707d501f600b807c831b005c0c640d9802e0362073c01701cd162600b85888d93005c3644495802e1252130c01704c11ac600b86b089e7005c27943f7802e0fda04bc017012d20fe00b90328d5f005c35746f5802e1bd2418c01722f1187e00b861e9053005c5764825802e37a2411c017257d207e00b933682df005c0b74801802e473206ac01701a91ff600b8dec8df7005c37d47fb802e2972354c0170d51099e00b82668fbf005c8ad47a1802e457235ac0170d691b1e00b86c68c3b005c30e402b802e00aa3afd3af18b91b5636a8fbf130641b236ac6d504aa096c84c46d59fb609647d446c184963ae22e2c827141d147e7e28fe504b23eba277c0291799100e03086d4875f1b040d94159a17a06ca0a8c2ed083e1f7a0a0c02913d1007600e88450f424a0c0ac401d8ff617140a08029003a26f40a881bb1321054601489bd0f42018416f81511096468c1ce8403139220ec47189e3139a1d7c1d744038f4201840e681d310963d8c42e879516f1054601489bd13d20fc441c87cf073a27246be8402803b1e840148061039a009c00a802303a600742779327073a05441a287c5005201840e68027002a074c1ce81511ec620e411689e889df00a428f82df002a008c0ac856122e24a0c3b2883513c613bc4ec8a9f016d13be0148975002a008c55f88cb08be02dc1f883db09de27a498289cc8a3f4c3c4ec815927762d6c461928313a2278c59f88352539056603081cd004e00540e981590a3e0d122e2c5c50ff700a44f645c583a2074c030840d079a00a420a89cc828308b403081cd03a209342e28b790bae05022e2c0610f42186c0e6860b03a60d143d185378f8a4a0a0a0c6170c1617b42f784fd028109f61f88aac849b09f412681b28a3f186c305822d0f4510b63d3842c8a0f180c93b44e58052309a26dc5b724c1119e0148c0681771394603401f89c202ea00bc4db002e007c2a68467108a17ca26dc9ff003d009624f8f14802f005c01280b7153e007a268c269129d106627e870c8827069c079432189b6463c28341e98faa20fc67141b380520c8459092bd03d206cc2098bf5082e103c6ab441383d206cc194931310e10c861908c0503d2106c210841517ea2f041948bf6864307a41908bc10832104c5fa8bf7108a04ba190c1e9081a06cc0fe8ac310e107a61908bfd18061fa403081b303d213442ac855b0aaa2fe460086d1096a2fec29b8c05108a1eac87583e107e22fdc5f9914d029e1b5c28f453798060df436c851e89a306cc437832117fa134460187e9036607a43fd85371802171436c884518091fee0d98d250642134460187e9036607a460085c50da212d4422911f21f20f8c15e90b72121147e48c87fa8643134460187e9036607a42a68537180217144228c050ffa2c84190886f17e2147c25a8a6d08011ff60d9930f257917162f886d1096a448a29bcd25036513460d984d10a6e2ff42e28a9f0a762fea29bc1b30b8a349429a8c0089a3349460041b3980601845a08bc109a230140d983e10b4e2fda0d9c53709a230142cc8b41178206cc1878c0115e201840f4884520e9134653c84d10ffa2fc2268c4d117ee300c1f08a7903d209fc175881f1002300240fc4d117ee300c29b8a7903d20bbc54f8bfa90030184427830b20e913465a08bc109a20ca45fa44d194f213445f882eb0a6e300c3f481e925ea25ac49f89ff0b8a2a7c6008541096a3742268cb41178214dc53c84d11a7914de29b8bf114f2) (ReplayFast.packedGroup 6 0x8b443788c6844b08b46f386f70052035460d84d7185620ec45f8301081e25bc45683ad08bd035606a839d122103561eb84e5085205cc00e802909aa30ac19486f701aa4c4c6038225015d0f5e01483d71856210c09143d78852240c99d884f01ca295407b83d703fd10a60b98029081a1104219843d109210a460f48f1873a2c92214c02918561bdc3e98c07118a10a461192a712d62254481824711e215642a88a7d155e3082478c6f70fa64a9c4b5889500523b1c09e8d0f184110a60148c2b118a10a44818246885300a437b842912ce0f047638929118f30843d98c28909300a42208c2b08661bdc21e8c07081a23144248c23261e27fc0148a7d180e30ac123822d153e30a41778c20918b20ec2018246909300a461587d3054e4a9c610896b112a05c44378a7c8c37186c4c3415190720542177c83705dd030e07b80c28bbb14d42ee4657808a195a39dd29b04990e1601983848c471c5439d45df839e257a0f4c5df03d10e1e1c386228faf018440742259076089235dc0290d751ea605088c683f7046c0fd46f9842e21220dfc061037d1a8e29a88f08caf0cfc52346098cae27f22fec6a3048d099607280f72676175413289030806213c99d830723f618242fe908c8c13240c42780292676221c9eb45fd80c24e9a132c90300524cec42780e5080607fc30483070bfa099417d8be28bfb01848fd802920ea42341f085fd1bce1abe0de85fe8bfb17f462145a588d623a447f89fb10210996072933b063600a417d8be9034714cc23581a301f6099447d41ff9206100c072884f00524cec4ff85a516622cb45958b2f0a7a08b42448b350f9e149c59181ff020a068a293c41f118907fe07b81ff011e1ea477b40e98a9603a4293435b80520d6a201c84f1daa213c94188390052100c1168c528807206499d8403045a1af22d2c1c301c9100e41c80291b3a039441c884f0052070c1168b3513fe31940de84f506ae030407a806f17d9051e48288ef08d6172c9cf40e5805234940728839027308b454640e59a4a05d42ab8b0f005225d499d8a85109e01840a38a570b4a2a3409c937f08061ed43cb846b14fa055407245a59a4a05d42ab8b0f0052051c52b85a50a962a1c24487cf131a1ed42af8a19158e29f41cd8a7e828f3494014884f073e0e7453e8a7f045a2a3423181468a4f1be4293440380c2100c4078a070fae1aba4ccc7fb1025264e2db8c98932300a4626498f99ce3aea4c4c15306e522de1098ed283ff03dc01481fe8fdf00a462945c787e22fb22ddc5bb1c96394c12c8e4e8b7716ec12a825b1ced16ee74582571ce1079e2de85bb0b8e079c743465d916e1fbc32e8f328fdf1fbc3f98f30930f1aa419646bd80521af220ec029083a2a9c60c441d883a107c1b3498580de353a4c1c983212125f64c2898712fa3aea4c3c25704b23af24c2cef11d8a0954784498384b63e9a4bec25b1dcd122e42791a326761dac3b6868d0c62122a4bcca730a45149e916852692bf026402f802a83b7014c0ed862887ab20041ea495d8052303a2e3cea30b8d253e06c8a3a87bb0fb41ee86f6928b085c8284297a14e40f414b900292673fcc1469060811b126c046462187061882498c38307020b5a48dc91b05b5249648791bc92370e2416c45838a722c1c2c1491180522c940e18a7c8def00a460e46e5a1464254394909c876300a41d846df906206b22d3c6f70dbe1cac37243e58cc218721d8c3f507ba311a1c2c62509460ec209fc969101604fa1bfc819048f064c12385d707c909f6425837e848f0e1413e401f848e007a121c247048506ce12385a6802f005c0d94005848e0012485d195036523de6d981b291c7091c8ec48dd848e31d21efc24707bd23561238c78919f091c52d48bb848e22ea0f5c24703d508de11b81b2918f091c4a243bd848e0ef2460c247238512d612384b49163091c64b446d848e11b21f5c3eb036506fe0df81b28b1316240d946c98d9206ca2b7c56f036517e62fc81b287e70fcc0d948a1848e323a440c2471a751b3e12386ce90eb091c51e4859848e2b321f3c24707cd20fe12388c0905720fc0d940b9848e02e240fc24712491fde9d181b28fb3091ca0d423d848e08f23cfd35503651e569e381b28f234f2c0d94409881206ca3bfd39d03651d2e12393588dc7207c0d946e1848e4b92101c20303651b4e1238efc8da3091c95446cd848e4812363c2471221001e12380068d87091c41541dd848e077235fc24723051ae61238ec08d671b1c0d9469b8d7206ca13cc279036509be13781b284c7098c0d9426d84da06ca13ac275036509a613481b2816702cc0d9425f84be06ca11ac235036508e611c81b2846708cc0d940ad815a06ca185c24706150c36123830c861f091c18745158d6606ca183c307036513de36181b2860b0c140d9448d848e1b42245c2470da502f612380bc8483091c12044798d7e06ca0f2c1e5036511be12386cc846308c40d940a9815206ca057c0af03650f960e183e5147d0e161c285d907cb06f403d85ee84fb064c13e850f037a1fdc1c2c1c3147d09f60c881930e9600a462d81c3147e0e7c272878304fa0e1200fc0f7003d0dfe48e85d700c221d43ca92a30f220dfc201880f00961f6427b921907ca11e21bfc0611d9a1e7c7c8419380fa1d2c11688390a1d06460148c688273))) (q (q (ReplayFast.packedGroup 6 0x1ab44018605049a0b2439d41df8186053e422899f029d052e4f980f101862114411814f0f56030c4f986790cea03c441188450dea19940fc89f10aa60ff48a883b300c20934274832326fa0e6c1ae8ced0296264c0ef41f9859245841fb80a103f1077e01482e503be311c6218c3f188a1a7c0d541df80523fd450d83e120de1fb483a414f905a0c42078c84501e2454492581de81e300740e881cd01862114030880d01e2093420c83b281e321140788123823a17ca078cd2903bd036673f8e4f068e390a061c267108a240c69280c302462bf41d040c38186260442291330b5a1112061c0d91302053c061933b0b3221143d580611422349458b80f105d6240c3da847d161e3d0c2358a6481b3099c00e894f01b10bae014868284cf3494175414f8052030c0a7826712ea224c4f442678186187c6928a8c829f21143d58061029e1f847a686f10dda0fc4048861b0bde16e497786a904ce27ca0a7c0c31a4a04ce1f08a80818703dc0a780c307e20bac04840c3829e00a43d58903108a4cec06c847d01ee16640998a110e1e030c078831b08b63d42099c14f005203dc1ff83ad073e04ca0a7c0290f56240c422933b01b211f407b859900c2053c1ff8c530b5e317463593d70b96068c21143ffa6761f542ea840886374f5c30f83ff0039053e01487ab1206211499d80d908fa03dc2cc8061029e284438780c301e21abc7a1414f9206036499d831b029e00a43d5884508fa16640308c41188630f461f81a308d6108e4fb906885d7211417590af12a10bae37886ed08464cec17589f2864746640f689f2829f240c0a742eb83be1aa20a7c3e100524cec2cc88450f56018406c831b08fa27dc4c0846105d6070c0de90690bfe2bf41918b2c81b34cec42287ab0bae18cc0a78947003a0362230cd69181e30446068c13034641a221fc4d7087e110c2338aa309ae110c23380610fa20f842308aa50786105407290c700fa2a4417e845f07361f143e488cd152e43041e08a190cce06943da84771535135e221846713de2a8c53183e103762a9407289ab07b22a42233c9ef08ce00a45468a7f151e0f840728a8b09ab0f6453b4467805201840b98a8d087e29dc1f08a8f0786105407290c715161f2440e90c108be199c4658b0f08ae380c4d78a8688c306ec221c02914ad110602b802a88770ca453f43c39032039411683c288671d5c0df44298ba225621ebc02912ed0ede1db872b0e6a3a7a1dbce730e5239da1b1c2fd11a50cde0148b3086330edc59b41e9931e09540f4431787064b3a127c373068a02420f4c6c11d7506de0a6857c83631cd438e89d320e2093c7d6418f900a14142464077894621e40198076822f3b1c24640d589fa1752064c69323262d7a05dc0f70ba9024604884e50052045c0648a7c812300a408b8a7d012220d40d8899f00c220f461483170bb647d40f4854d0aaa156440986d7184a308c6108c1f0d2e0c62048c02901222f1446d80bb01a903269d681b0817700a41eb802906c606c405d870318461fa40488bc500c2211438785f10dee0cdc610818f1d22032205dc1b700521fa438881b1108a17c461083b30d3e3ab49bb80bb205906de01481b686c706c4173c99f04cb21148f94227860a1e7a0d8c0290362306c0dbc091178a06ec47841b1844e00a41168c29036e06c42728c2b01222f1497a896712d60f0449f826518421a7c0d281bd0376116453e8b252622492c4cd8c2284cb3b1c113c02901222f1446d80290362139461582270dae1b6c36c8467159e308a113c029183e30ac1168c290f9e06dc0d884e501222f14210882112ce25ac1e0893f10de308434f853b034a116439e41b78052231461541b1805230ac072811780520d8c048c0910362035669284e4812300a453e8091036213942018c2b133e20d44178c070b32308c063933b184214cc06a8c1b082e28e436b925111fa228c1738bdc812300a453e80910052301c0d884e501aa306c99d8c21022e30ac21689ff1845045e0d884e5109e00a499d8c2101aa306c603841705d6089c0308599184614cc13283ad087643b40db91532102045c87e426583621394427806113ee41d2113c1b11ad61392048c09103621394074d33b0ba902460d884e50052024461582270dee1f4c99d884f184203a494182651845089e06a8061033210dc118925d0ef102460d8809109c908963d38460836300a411281b112224c3c61185310a6a089a18bc029107a468c61441b1805206c4611930f062d06c601481b1184221bc18bc225122106c61128911005206c441e83d6836310a4014822d062e30a417685d108ce3c7406e86f7075a1f443d9828912aa30ac2c58443036110a601486d90dba30ac233840f908a1e2218bc4d30052035460d822d18521a7c39e8939127623cc22b83c10a224bd43d980c11856383460e42258052059c1128c0705da103c53e822d261e21bc6148c23184220f418b869f0dba14c42e880c10e7a2b7c0d689390dee062c3e8858a881f00a41128c0705da035460d8417081e30ac4a4888b0dee30a41d6883d0852308c54f8c21274a4922214c9bb1a523082207c029180e0bb441d894112d6225449f840f184610b470a8227844e3082207cc070db62a7c610944507af08b461442259bce1bdc01480d51836135c615883b117e259c1e0822514fa) (ReplayFast.packedGroup 6 0x259c1e08a8d0b0e1ecc0cc8b188c9f00a4200813889ab379c58c8029151e03941e1807d045a0e745468a7f026613522c3c029151a2a3c4d58d310182193c13f8de70b0e09c458c8a850db226bc44c86568c9f34c40609143081a00a45478a8d135620ec28f86a727f625ac44a893f0cae2a1434f873d0a5a17b43278a768caf176454f8ec70bda2a1c4d18b0e8c9f00a4547883b0b7217646988a850182161c28f8a5327f60aa44b38a7f07820ca43d98b188b0f00a413f8de704e204cc144401f8052007c4d58b17103a161c54285d90bde20d432785dd81862a3a2c3c01f135608b440e8b1700522a34061883d151e195c21082f7093628c43039319091e16d429186d71c762f649fd401f805206f400f80c317ad007e01481bd17a6207439c883b003e176454f8ec70bde28c41918bcb0db21cfc49c89431096115c47384f50c02161c2ee401f805206f45e9883b103a13bc29f822d09ea1a7c3a089391276115c1e08401178600a45e9853f003e0e3497a81a517922f1c1f886598f22024232bc81d00522c5c5468a8f0842193c542869f0dfa1d0449c845723e21732327c5d9153e17b4518852d19d1190630582468287018404e809b10e2050a2cac0610aca21c40e8868d0c390f962ca83e488471b4409040018c96000433543f787ee1ed214bcf2908463f7a140c281052d110601d8099088118ce08c81d28c5f0a741dd850b1d661ba230fca5f0775186e50187330d8918463089131225a1c6484f461193f24294389872b2151182e41e883b04e5181e2a68547161d17fe8b688830bd917f68358cc320e116de30586170d9608fa2d6c7c91fb116667b58f6704b63d622c5c4f9008e1d2a2becbe517ce2fb41448bee8aa73494074451f805215ca288c85f19b913a603085db133111be346846e89cb00a42fe44458ab2155424040d3858a4ae2068c4451f9100960128f1321e6128c87b4025804a3c4425290f4804b1284012400981a2002406944d784263ffa25ac21f04423eaa125c24b1dc911f623e872f0d0111f686a872b20d511de83790df0e3e439a233c05f26f11186394873520dd095e9ba851f04b6095c83944099a56102439587192201102620490fe888b404c10790788847084481243e58b2615941f2441980522f0a171c053094600cc1c2807505c637e443044098e3e44121ffc3ff0e521c747f143ff9fa61c4c7ea43138ec20c4a140c933050e0a048174387870e47f21fec0e5151d068e01482fb17ca2fb45f18be917ce17440d142f78f9e1a7c34e426b80520bdc13543f78276110a185c7150e363f6a0e9c30b03220c4a00ac1d3002a009c4c443ed8c5a18bc88743b380ca018c588937686df3a5474c87131d2d08fe0e681d10499053e11f814e868f13f42464343805212d21a0c7931306096412a8fd286472f3c29c8bd28637011447142dd87020e0c16e43098fb61f62183ced5011d065e1cf809081c7065c07181ac85d708647c242e789f2011c9b042e587da0242132c2651fe208447714265843e084c765423f847e404c1088f14847f087c45b420d8052100c5f7414f829e3f220c8c307061203a20a7cf8b04323afa0a5c43724dd04be7f08f9304323b22078c55b0edd032e04e80bc8187030c065814f01e1036606c812f1c820d34726412f86860d0471e40f18196052c07880c3108a01840c88ced0b6616dc2ec8265041a1e3c3cd86ab0df60dac3d5824d03be1cec04e8cb122c2365c09780b70cb2004c1cf92f8841b052c8cc8191047e33b42db82650bae2114304894b0bb2032c0a580c300c209340ef809d24a644f4658870b05921cec097820d0f8e0c7c51b82e727aa0b9467b42e7812220f47b142e59ec618443938f691f520d34836427b9de23b9c3f88ef6847f018411f419199da030c2db891f04c9032e40480c3108a17c411683b30322052c03080cb15de1e249878ced0b6e099446885070f460dac133c1df0e75032e06188450be208b41d9819100c2032c133824d19da16dc4a582c904c9099e0a58641019603c4191878f0d560b9a065c0cb108a351a065c9ef01862114116814b0f56032c1ce8445229a2344283839f0f45032e014822d108a17c406180cb19da492c2db82650dae06ec13340cb947e2cb458e8b351646032c5974267979e13bc5e58bd317aa246459e4191908a17c40618191045a0eca0c8c061032208fe2ed8a42832321140c885f283f328dc41e8bec8323153467685b704ca211441692830ab2047c29682df0296030c46885070f460dac1cf87c70dae21142f8877d005207e451f8191047e316a0fcc02903f22cb45f28c5d189609ec62b41f98052099c0fc8c6b166231845f4827b907a1a8a133c0290fde2f8c41e869f0fcd07e6235881111fe24141b788f311de256c8fb85af107a47520a5c0c3108a27cc0a581f919da16dc132827b105a17cc925892083f30b9c030884513e6052c06183fd0be20ecc0fc824d2496200a0fcc9ef13e62114061814b0d1e193c1648d470e11077e34786870499052e0ef814b13e6030c422806104ce0e7c1ce899f04ca09ec0fc91ab0d5a200c38786050c0e093438486d3252223dc32b809084cf077c0a589f301862114030899f1296099413d81f923561ab4401870f025e18141268709074202741df9291227a0dca0fcc0c3108a01844a582652356)) (q (ReplayFast.packedGroup 6 0x11dc10e8952806701847a38fc11d1601d4784809704be412c1dd889710ae00cc86b80f301fb12ec80540f380c23a2c15180cd842607ec86f403380c2025c7a3825f20960eec44e88c9053a1a1403a8f090a1607d486f80330e22064437392c30c9a402a019c061012e097c8258f470776227446481f521be00cc0308f4704be412c1bf862e812f00240e9407580c23d1c7e0800903a601d203cc029150d01d6030825f2096025414e83bb112e226c8bf886d06ca437c03a81c5219a0cd486b850b121101d6030825f20960eec44b917f06ca437c018807503c601ce316807280eb0184108900b1d161f941c190b1069201ce3e390e880671c8404b400980c200cc2308f471a4a03dc08c811d1e12435c0288009139609b486f807300ea0864186900b06ba0ab436182b92096410411790e680eb018401981191e1200240398075005e0da47bc407580c200cc08e90d702323c2400489cb21be129413684611e8e014469280f700ea21848d088d9061a133c13f8d0b038e094415c900a80e7466c136400980c200cc08c8f091f8200c408e90d708c23d1c07b807904fe03cc07e900b00e6412c23882af21ce430c28582a3034e223c436800880e7018401981191e1200c407980fd201609fc2308f4700a2047486b80f7012a01cc86182bd143e439a039c0950062014420981a70bea0334435917f10ae218c0f081f700e60cfc1ba91b081fb0184019830504fe11847a381191e12014408e90d71a4a03dc0e782ad0d860ae482590c321ce02540d3850b01fa0334820886b05ba218c04980730a5216343b18c7e81e701840198305023a435c08c8f0908c23d1c6928e8b0422087c80590df055a1b0c15c904b21ce03f482082dd0fc901e60308fc10066046478484611e8e3494186825f209601e409180f30e59048e030829d052a0a64873900b13e2430a079c061043e1a8a03cc1230067018403c84611e8e41bc01990e7052234940798477149d03ce030807908c23d1c837803321ce0a4469281a1149d01e6030803300f211dc87380f320dd01e603080791f8200cc873906f08c23d1c69281eb21be08740bd90d70a162a5468b417b80c23f04313906f043a00cc87384611e8e349407b8e891d1a3a2c296811b1e120144018851b219a011c27c8d1109ce23a4434849b094e127424093d30c0608ac039817d02f63de445c85750f4a0b8480583790bfd08ae313821d124a219a0f5c0611a4a1f243e390eb101e033e061864080f30184230906f006601e480582d9019e085c0ad90de83430184079c723012d033e030906f0066439c06780f282b71b8413140f380c241bc2308f470066439c07b864d11ae349413540cf8e4611dc04bc7c921d501e6030803321ce41bc2308f471a4a01e486f8477012e0884784811b21ae117428580cf13b6455c0148c62819f018402d84611e8e3494745807b030a069c340938a812f0184019807908ee437c2308f4720de439c04b80cf01e63c2428d868c81e70184692811b21ae342c35f849f2199033e030803300f211dc04b90df21ce41bc2308f471a4a455c35f8d17219a142c28d90d702363c2204bc0610066439c83784611e8e03dc131815b209501e60308033047e349431b86550f9201848758665019d00ce030823f1a4a3a2c03c900b0cb603cc0198a350c6e0b3c3e4806121d6025c067c4e90c8100ce03090df00c201e4805865b20de00cc32b92c68067018403c900b20de195c030906f01e6349403c900b0342412c78484610242033c022850700661114866403380c2349483780f300f2402c0d0904b1e12118409080cf0cb61c2433f850704423d1c0288095050a03dc01984a300ea21848c281eb0455033e030822108c23d1c0288095050a03dc28485490a8a033c8c4886b219a218c01989be83430b144e040f380c201e4805865b20de349412681df058a02740eb824501e6114ca138435218503ce030807920160934692913508c2153409040798d3a01842308f4720de0a2c02a90df0342223c43680f70482412c04a80cf0a12085c32580f3049a01148d088a510ca22248ba8d250826430c121811b1e120c0c39990eb104e0b8c058822b037619fc03c87050c061202171c06102363c2483790df042e03dc171868c8607018483790df042e0c0c1c2868c848701848378d2501ee435c22e8735106a209c03e424180c241bc2308f4721be06848d088a5042e0a2c69280f70d1e0904784811b21ae117439a883508a60c0c03e90c30da610e4121424180c21a3c83784611e8e0684444887d013a114c86182c9048227041b28fc083b30854029828d03b1118608884608327030c0c9469d8f921172230c061021e117486b869d08c21a8e3e490de8d3b043c22e88351a4a03dc061807c88bb0184837845d21d51a3635f90cc8d070184110821b21be1b847e046818712430a32bc2cf0c9f114c861448180c2126c251848121991736805828d0ee618a22cbd00b1ef6437a0d9c0610365147e014822d151a030c54780e5078601f426a8b170a3e2a141cf85d10d3e0f0c0148091085e17322c3c597136d147e014822d151a10841e18a9f150e1b649fd896f115a0e7c048881d270913560148a8f01ca0f0c03e84d50a3e294c327896b112a161c542865701820e74a064587845a00a454780e5078601f426a8a530c9e) (q (ReplayFast.packedGroup 6 0x184002906f006a0184017800520de000487380390a3a003201cc061007600bc002823f0002439c00480391e8e015c220927f14d2163c0ca855105a6450c044403980c2001407f906e806b0414784402f80c200144b8906e801b03fc7a340058012074c0308005201600048738009001a3c2401790d702023d1c02b82bf24ce00d43a88da30af100d6030800520160004873800d1e1200bc86b81011e8e0afc0048310805f01841368fc10002439c238904b00123a2c0178f47006a0d441da90cd019a0cba01ac061098a130486f881b219900be02b82bf0a3a499a006c0610002439c08380f921ae3d1c3a982bf018645da002c0610002439c00480050ea62982002c0610002439c4198a591e11000601a802f00c241bc4b8806100023c24017906f001a0024082885080030184039900b00aa015c017906f0072412c1438685000a00fc00686d70012201c42a849b0982437c23b90cd0c4a000437c84e1063501ce0308e8b09750156030802f00723a2c07e80611e8e41bc82582870d0a003436b800903e2193416c80551f6900e6002803904c5015617a8aa880730184017906f006a03fc1a58f46806b0034019c00910a100be01780048063147c550400d800a0034017c0090069003603080311e8e0014004906f00663c2402880fb04421a0c1eb90df04c617e431b937d20960d747bc81c9012a0eec858802f001900ce0028009131601840048005008a237c83780310dae3a2c01990df042e402c02d8ab912364e2a019c061001200140228e8b127900c60308005006200cc784400d801a225a019c061001200cc837803583a609b2019c0610442085486f900b14ce07b2018c061000a07340048057007e022c04c8441006241bc01a90df098a0184002803120de02640e68441006a437c0ad8032806b0184004803f26ca059402b808b1d16085c80580bf2716497442d848f053500ce0308005001200fc9b281cd0882059402b808b0dae3a2c31b81ed097a130c32881450b3e132452584db026250243bb861c806318cc136400580c23f040028031006a00cc784805700c23a2c42a90df042603f2019c061043e086c1088032806b018401a824d20de08fc018800500123a2c03980392016119c02a84410bbe3c24021858d020a290422140558586145c233925d072601d464584fb133900e603080730072001402a8f0900f2277202ac061006a41bc0188fc10c520ccc02a407980c200d4039800520de114c8618099049a00c40048e8b14d2145c03a84fb24a501ce0308035049a41bc03c8004807301840028035049a41bc03c80611f820024002803100e6433401c8099049a41bc745823d0d72233c9bc81990652194c36388e31176402c2c68f09020a076203ac0a103520f141e4403580c201d401a8f09006200147e0809700aa097c43d904b109a402c23a80090a960c4204bc009061e4cec2a580b880eb01847e0827f006a3c2400282b720164aec444887d001200c4158805500e62244464890f20961a1432682bb218601d4875819d103e437a03ac061219a002418990df0c4e128c336407389f2011c471403580c200c40028fc100123a2c08981d31ef200d4039871106220adc158900b209621340fd887b1d86437a039c0611f8200140898f79006a00240e980310af2126c26290df0c4e192450a403180c200147e086d70012435c0188f0900ae01d404b811300e6074c7bc90df04a200d431386491d862214487866b0936127c04580412199025e03086d7000a00c4784807521ae41bc1268725012e1da4004810b1565025e03090d700123dec805828d02162aa403cc2c70c9d01d60308fc100ea41bc126821d041e165a03ac0611f82044c03990df0426402c0e782b725920e0c412407380c20024745803b127900ce83790df0772402a018c0611f8200cc018806121ae1b5c86f82510c4e285a018c061006600c483780051f820ee4805807304be412a039c0610422213443d8073255500ce0308031012e41ba018c0610066001416f824d001200c480580eb07ce0ca4363403180c200cc0028fc10436435c08480310012076c25090cd008e1b32019c06105be09347e0821b21ae1c94084803321be173416f80748067086c491400580c23f047a3803320de0a440028f09043601e486b850b0e4a03cc19288a9114a45fc48685f7255503ce030906f21ae3d1c28580fb0dae002455893f90ba901e60308f47006600147848fc1049a01e4030803320de3d1c0028f09001203ec7e0821b01e603a455940f380121c4447c407980c241bc10d80510dae015443d887d2342229c4b68325201611dc03ac06120de114c16090c280ab01841b281c521be0cd4866400580c23f04019906f00aa016c805820f009e25b4444887d00f200ec126809d0012001202ac06100f20154388803b0066093404e8f4720de0a4411f8fc1001200ac42a90df043a0ed4866885900e901e60308033049a41bc7a386d70012435c081850b01e64fe403c40f3813a0024929405580c200cc126809d20de3d1c36b800900aa435c081850b0e4a2c2c9fc925280eb255c0e24005800a0184004812280ab018401d8033049a02748378f471f82002403a900b00aa083c4b6888910fa03cc091c1c5076a4332079c06100660024002407580c200cc8378f471f821b5c00488b521be) (ReplayFast.packedGroup 6 0x30c5f7816925ea25bc456824d084220e406481bb270a065c58f424d81862fbc5f68bbf065205a497a896b112a0934165930f05c109365df933b0072240c5f28be303862c7c56f89ff018205245f341f98e220b2c17081f913422c7a0fcc71105960b8498781bb0e71032616582e1146e0bb439680e1019245542da916c8193032451b8bed05960b8413580b117ca1a7c2e8930f0e722fbc0fc829f0376093458f839d02d1032613582cb015e28dc17082ed0e5a02c45f28be30a762fb434f80e105be15341d1823106d20c1c064939317d1032629d869f08d623b40648f4f0546415c7e6834f0f020cea183cbe317ca158c4e2910d17d10b86165886f146e0b8422c857c85c32f9c5f68bef0f9e07e451b82e117ca1a7c2c342e190de0b2e1658a77073a070c58f40f197da24e449d8457078210043d981a50e5a2f84078865885972fbc0b4841b17da29dc0e18b1f25ea25bc4568a37103a07e45f69385032d0a7e03b802907c22fb2130c1a102f61284157424f9dea05ea126c29f25e9083601981a9043a0c32075c7c5049d028e4278049a67600a40518049032203ac0618bef17ca19ec5f186730cee024400e855307d6083401c80f117da03dc29e856d020610cc5f440eb814619cc02481910186024400e855301d60b2c12686bd18ba317c1f882608597024433d80c30a361fbc62a883904c3033417d80e4849b007402480a30ce6154c075867b1b0634942028191001a01bc4c282fb0eae3bac13d81bf27ad05663e3847481d706441d78159046a0982051c553003a028c1d7858909ee03ac1d682310f9609346928a93079611848b2424d832210c41b2832f0e8e469a078c0290b8d03ae6928191245e028c27b83af0d2e0124061800d01d6093406680fd005208745f28bef17da2f9c13485330b62174426983f9072503ae0518479075e00742c487cb281e06449178049018603ac94194010c1e148416540eb8092030c0c8820d060e0ff2051c0490322030c11e80eb0466028c99d80f124a60b2e1fe820c81d701240c8801d047a1d9c37986ef04c20b9405bc2310759028e07e824d0c4e06440668711047a1d9c16282cb01f60b840754049a67601242eb88af0145012699d81ef03220124a12876f01e2155c2024049a6760f5c56280491a4a02da1ebc1ef233606442a2854907ae0f9c8fe89b28a93466c131454583de466c0c8826307ae0f9c3e5451d9a4a003228dc3f10fdd145e162823c82d300a45ef416582d6059419c405582d246b2029c05300a9142683c8ee9094641da25ec6051edd0a161428000812f025c084428581fa1c4c14244a7894e12f2274c6e522361cac890406180c217f2273c061144d11f6030847c89b701842cc44c980c216da25ec0611465129e0308a2e84af018412b423f80c208fa0d8c0610361036603080d8893b0184337426780c2099a240c061131d07a603081e888ef01842dd414b80c2052a13dc06104f5093e030824e83bf01840ef41e780c2079a23ac0610cb9119e030897c88c301844c943d580c20f5222ec0610e010d060308340888301842b7415980c2056221ac0610da9104e030890a87fb01844bf437b80c20dea1f9c06126610f9e03085f887af01841f943d380c215c21e8c06110fd0986030826086ef01841bb43cd80c235021d5c06107550f2603089b48773018469943b580c2473a1c9c0610fed0e1603090ec868b01841a2425180c209421bfc0611ec50dd603093f686d301843bf436580c2270a1a8c0611f490cd60309006866701847d1432f80c249ba192c06110b90c6e0308900862701847af430f80c21e82186c0611f110c0e0308e8685eb018480442e380c23efa16ec061201d0b4e03090da858f018474742c380c24302160c06121a10afe03090be8577018486942b180c24112157c06120d10a8e03090c8853b018440a429b80c2204a14cc061219d0a5603090d8851b0184838428b80c23c2a143c06121c10a1603090ee84a701847a4424d80c23f1a125c0611f8509160308f96848701847dd424180c23af211ec061049908be0308f6684570184856421b80c239c210bc06120cd083e0308f7c83f701847ba41f780c23a020fac0611d2507c603083d283db01841e841eb80c2418a0f1c0611e01078603090d483b7018478341d980c241b20e6c06121c507260309072838f018478641c580c23f120d4c0611fed069e0308fa083430184835419d80c23ef20cac0611e0905ee0308ee682b701847a2414580c23cd2098c06107990496030904682470184824411380c23b7a084c0611e79040e03090dc81fb018487240fb80c24042079c0611e1d03ae0308f4a819b018483a40bf817e092c77840bf84a6096476e40b98d420002050c61b0c21025e79f82531e7502560308199086e0f4a044c06109fa093203cd25d039e177c3fe4075909601d200ac015003901de0148be080eb17842f7407399be1dec35b4055843201da01fc0610f8e1f244074039805203945f7400d8186003201ac0610ff23f1a019c0611f9641b41078fbe805f1f84348400980c225ca002c061000a3e8410a8ebc800b01841078124800300040028032800301840178009000a26ac00090e700520bf48378311057a0afc86180c3151e108420a841b162e2c6453f81991e4500be06180050012003601483fc800b))))) (q (q (q (ReplayFast.packedGroup 6 0x91c43785ed01ce16cc2ed866726d21e140198a6b05e9017e09189c5021a043c01c805f010715e4763927e80bf0ff400481b300be4b5c32a92c11a962a843d7878509fe020c0b985ed0b7e12e20d9c3fd0012017c45941958342041c0bd410f83a609d2085c10b020a0652086c123138a043408781110366039c20384e70f0a19540e041b3836606fa0e0c009007106fe0868111132d06ce9dd91b6828b27140c64123938a1d543ae8145024604340c6c3fd0071048e0a280990eba1d544e2800d0246042c083821b03b205ec01d844d00ae15e401c820d039e06149c58ab9031a479c42d41238eba1d6c09181a0828b1d6c3ae81450247048c01c414583420424080851c82471d6c3aa8745138a0b7c1fe8145043a078408581230019051616f8755138a0ff43ad8745033a092c171810b001a04340a282f104d2187c1224123938a046401c80330e22043408d821d050e07840ad82f50a16016c14882f108a609a4161812307120eec342820b113a191c7b0418b8342076424f82ae82bf1c6438981d882bb0a2c14c84a3050d04ee26784e701cd04e62768876815b1f1488d4031891e039a006c00d048e00a409d8b1901862a3c09c818b006204e401480c3151e0f0c09d8b19015a13543da8443073602440aa81c107ee06ca09cc13b163200a41f08138827700a409d80f10bb904ee014815f027629fc3d385dc82770574014851f01862a3c09d8aa082bb294c01480c3151e0574006824702a204e20afc15d0052003412381bf00521774014815f14fe04ec58b81bb073a110a09dc15d005202b46f3839b0f6a110c04881550276153c0d9c20f10962a320afc15d0052003412381bf0a3e110c01485dd04fe057c0dd8b17015a10dc3da85a3083605740fb85e500520034123925f018209c47db8225150a25a40d98590837f294c1f785dc82bb00a42ee815d14a600c4014832914fe116c00682471032250426a89690476110a0d9cec701ce122454f8a8682bb00c405687b50abe00a41948a7f089e116c00682471bce4c8459c8f190886057454380c10b46178c0c98a8f0f4e18647db8969150a1644763848901cd064e3f081b3088104ce1f88090815b00a40568b19037e2a3409981930a3e110a0dfc00d005225d413e40ad801a00a44ba827d00522a340618029015a2a1400682470bae2a3c0df837d26322a1a056c199005202b421b8de70886030c54783690fb62a341b18413062a032421d4369815a11b42204363801a091c2eb8029151a0f7c165c6a1059502b6061829f09aa110c5298029151e0034123857312ea09f4546840112d6225449f80ad0a5a2aea056c029001a25d413e8a8d0f9e0f0c1238995015a2a1c28c914f0f6229fa056c47b0332175c2b0849524d202b441841bf801a00a44ba827d001a091c0148a850dfa06642eb8a8f07862a3437f837d0d3e2a1c00083f507e202441b881bf05be0d8c53f92f512d624fc59c85730e790d8e3c8831083270d8c048802901862a3c00681930736062e0c58a7e86c706ec58b83db005225d40bc800d032609f40618a8d0c162a3c429815114fe294c21e843e867714b429d829a861b00a45e742478186091a120c029165907a60148c66822712040f482410492044a183c31f00710c061ba9126847f140c11f42e1810a039a165c3f500010a9e26780e6854700a462040eb825a049c075429f9d8e039a14dd20301cd0a263ed829a84d701bc01c422787e2065a0fcc3630071068e34f800081cf039c01480c318a9039e11680e683170f6401c4169855200e2073c1f9005231443f781a301ce062c617841b25ea259c4b783c1115a089c5958169073e06940488c4b270a21bc1808b0e844f1fbc01480e703f2089c628418b81ce07e40148c510fde0e741138b2a81cf00a4073818b1655039e0148c4f03f231443f787cf0346039c50c809103762c4c1948c2f01920c541358c0d167210dc78e8f1913221e5458780c10b0509ae97a824d92d208ee4058915007107e6427928303fe062e0c587ee834720e441d84031c0d039e0d1802918a630f462881f91656039c0c5c39d073e1aea073c02918a630f40d18c5103f22cac1cf809104d609341f0802913a210ac11d83fb04522c4c0c5877d181a34c4073829284d700a41cf809107c216ac11d824d873a30ba113d1710052070c5418607118626441be8c4a83f30f8401481c303762a0c589886f261e312c1448990834700a40d1809118a630f40fc8b2b073a263435d41f9805207040fc41a380520e7c0d181f9931a313a0d1c56903fd05a601489d104fa15fc28d8090827f0bf401c40f190322312024c39f0091032697a815f027d01f63338541095d00e6014822d018600e203bc2ed241d00e6064829f00ee2fb45f7883900fa2f9c170933b0072213c4818be517c60a9c3968191019a4a0c0d1407d97da2fbc41c80c9053e01f453b82cb2676213c481854b17ca040c29e8be280fb2fb45f7883901920a7c07b930f0a9a00e403e873903762c7c2f9917110de2fa45f2899b0d3e2f8c000846b0a764ea415140c98186093451b81f90186093416582e1019205a45f78be301e221bc5f240f1946e2fb4270869f0a7603c41fa848d000103c65f6869f107203c439e86d70db61cb40708226849b030c135824c82d30934061816904d706f401c416997da) (ReplayFast.packedGroup 6 0x6c0b680b0821b159c004823d0d121a2c08692550891043604a81df05b604442f640d78c2e032c16d86df089102ae30b823d0c1a02ac061801b00861a2409583d5024e025400481df016211249f240b181ba04e2055c043012a077c30b860d0c0a08f406b86a5021a10e437581530162140c0448505015616540cf832082a7183430b861303be0024021809501ae0b64086818f03721b8c032806300861eac8b38153073e4a120dcc23d0d125014246418f847a1acc35a8142821b08f434486130c2e1834302810d0d661ad42ca85db10e9043604a886f021a077c0218617012a035c16c8009047a184c3068605031e1234371806500c64dc418784610b7e249c2f7418f847a1a2402186170012184c28a888126de0f52086c09503be010c30b86a500120434224415f8a2a050e440820a821b077c30b809501ae0b6411e8d2510de123437180a900ca1b7c2dc85bf021a17ba04ac009047a1a2430986170c1a11cc0a18a93196206e404a833d02be0774021818f02a624b469841dd847a07741b9839f0f8e082c78b830683bb50041a28090838314fc29c8c56837308f4004814315aa2a4c30b86130c1a11cc344833901222a4c0af9401250a0d120afc5d70371050e11e800d0d121a6c04481430792237408381128013077c11e80091236032e93f834b0d3500260e081df123624c41b286130c1a181430b87b7047a0e6c01c815f01020024065882b0d660b3432083ab064a1bda0e0c1df06ca08f41cd87c70072057c1fe41959e562e647f0418f8086184c30b860d0132035c46086c92279057e30986170c1a0f7435983ac81d300a45e3407b80522c72003c00708ce08f4035c09d11ba21bc46a4007800e08f404e8047017a13e41a0933b048e00e401f84350e5212d201fc7c90e19001e003807b1f22095c0338081031e08f404e800d118203a447c84db073e15ac19b806b0071001e01f807b00ce02041d8823d013a21bc0038373077e113c199407b80ce02040c7807b0f8e133c2a881dc80f7039c25187c7086900fe0338081047a0274184840b032a039c03d818f094600fc21a407b80f647e40af4195847a027418481c1008e065405e41c180ce07040ee803f099d07762ac85d4838308f404e8309032b1e5c0af418f86a209641a882551f9d009601282a683170b94040417ba136128c844413f827e0002092d0830946423a085c029185904262538284810302040e985530102047401185f2820b00a4608409f8ab2039a040c1050102011c281863b236e175445080bd0136027c08581091b61042e24686cf0ff62882084c1050102155c20340d58996039a040c0d501020414092810b027618c40bd848d08de1414084916d01cd05ee8d1810b81aa042c082412581aa04140c7810b845a0d1a06ac0812676156c06a80451b6202f206ac0810ab6041409d874301aa039c245810984c2044c1e481250942092412140d58102156c082813b0eaa3b52040c00d01020354082c10b001a0dec082804502161b32082c10b001a119c082823d03820774146817b0216162c15781a7013a119c23b80010baa0ef446084fb0f5208bc08480510316043c21a83fd0556144a0c5c10b119e0704233847702f6003432a803900de0de496b80e7072212e20bdc10b01020032085c00102f60654123847d0216108c0c5419582f60654045876a832b065411e817b084506560bd86bf031f1b8409d417b8ab605ea03dc047231201ea0c5c6e1047905ee000808b0be217bc2ed8342824b0ac4250812482bf178414e415ba676091a0a2c49d007104fe0af828d0e560a1a087c17b021e0762091c36b0c7904363df88408217042c39787170519042e0d087190529032e4e287c907f9023e1cf80a28117213c01140818216065203dc0cb0479008e3e4801f821a003402f8001007201ec091801f1e2e023c7638cb0803f0434006807b0072017c00081bd0046007c333822d01ce13d4763869f09dd008e086800d00be000401c807b024600ec0b3802301ce022c333805d0606249a011c16700763b1c040925324fe008c09c407b838628fc0de807a8247003417f812306f60764389818b051e0a32091c00d03a60c44136849d056e0ae40918713051603e4129412383b603e40ad410d80be000412387c9024600e409f81450316076c08681d883171cac0bd82190351051602f8001031e00e409187bf08fa0ff40a2818a831f0c0c395821a831700e423e818b071e17a42ff418b8126132c40b80e70cb6199c143871903b105160228643088904fe0008123023a09441e9813b11b212743df865b05720de44b141238236046423e410d842a0bd202fc7c9021a017c0a2410f89460aba086c05f024609d4087818f023a1f2409d91b70a064d743ff88b080bf017c319827480bf017c4e2810d027e3c5c047805900b600e401984c5027a2a8209fc05f0246271408d813f0162140c01c824705e61f2403080330cb64b1c162818a827f046c01d805f02462714268822d26d204fc8b891b70f92062e123803900c2062c01981df01ce4b1c8b684c7059e247c24782d4827f048c09f8246806700cc10682f4837f1efc49741b38152046c01d88310279043602f8123138a00e4086800d05f604240d98101034213f46588854836700cc10d81090352040425d81a0821b00e44e2811b010a)) (q (ReplayFast.packedGroup 6 0x27e08580e5018605841168025013e0a442eb828f0bd9027e01c822d004a057c089809f0b46157c06180e50c1617b455d85b5032a0a34072869f0186058404f82fd03762cec2428ac725ea06b4243896b01ba149449f93110545063e020822482bf039406181610272092c12481950bce0a8a089c0e50186058404f86f7004a182c1d6854e81cb042c12380c301ca0582085c1c3013f027c0618160813f063c04f824713fe0a8c99d819502be0e740858113011e06b204fc09f12ce08b401292f50532042a04fc18f045a009404f82a3153e06541e08277034903fe02d80f6813f063c04f87a70509027e36c818f02be0a842a0822d004a20dc3e7860112f625ac07f893f013e1cfa150c18f045a00940af82a10546119414f81948543063c1168025106e057c0108a9f006217b40ca85b30b6a0a8434f85230dae0aac300896b127e1cf417f80388557063c3d287a70b3e05ac08542a1831e057c29f8533048e27fc151429d906a3ee43054299873a063a149c92f0b3e03dc10642918052310a147c24904960a8c1be8194851b0e6c085427f8a5a0ba409c4273894603520d6c0291815057e01c815f027217b42ed80250be620d42e485b905160654061839d02ea058408581ad048e2cec34f842f04e5057e145819504fe030c1ce815f0bda17cc0ba85b9048e06b429d902308921f2487b428b84962aea0afc2450492091c15180c3045a057c0b04285873a042a13fc66704fb14741234277873e0eb2139c39f0ded06b60b39143035a0374223427183620862130c0310a51096601880e684af24bc04340f781ee22f212ac0f70ab902d607b80b4810f03dc04340ef81ee03ba076c0f701d9074e07b8310824303dc0e9400d8242003203fc07f0019094e170800c849b0c14006424b8aaa0032124c54d00190446088800c823b047400642458ab6003208fc11f0019046608c800c8237046c00640e181c2003206ec0dd0019037e06f800c815302a400640af815e00320e5c5d123ad02c605881ca83cf17442d240bf8b66079a040c0bf0101090e31383ec847704741734235845a1232114c49b0905089624d847e81cf13340734219898e039a10ac4bf01cd083e26080e6841b12dc07341f78966039a0eec67501cd070633c80e68373130c073407f80fe039a0d9c49301cd06c624880e6833f00a46184195805230fa0c7c029165105ee0148b2e82e700a461941718052317a0b6c029166d05a60148c3a82c300a4624415f8c160bdc012412f825e1e2c10f894c82a70cac23041438b82170c05381f08283039c8b6800c8273039c2ac800c824f0ecc1044113822e044c44c85ce824b155c07341178f9e0432089c53326b50436116802481b7154407340d787fe084c80c87132035032e26780e70196035c0928eec81af127c2528eea8197133c06580e681a305ec77940cba11e3bbc2509084816316b410887c9203d02ae227814e813f199c01c409580520702042c39d089500960148141004a2cd40dd81c309ea003498785af010a305c989840f1e3a037461c8273188e1dc448388c501ca143c8e48519060a039c2ac81b3024102160128b35038600340dd84f5018609cc46280e50a1e021461c832902e60252042c24d1281009601280c304e500960428c170156311c2088025001a206448388c5016216bc95384ab013d02c61cf80ab010a305c1d689ff0a1e08a428640ab810a305c012800d037a13d44a4832915be02ac1398c39018216bc46289ff02d2143a055c025001a06f427a83291872252413987a7118a021460b82a1085a027e4b58c5d112a3b1c0b880e6810b0e7c012800d037a13d40618273118a379c6238415120e00e417d83ad08be232c1ce8457084a30e2012c039013e305c01284f5018609cc07b80e50a1e2314210886f18ba0bf41ce8c390f4e02ac073924b0ab202144cd85af0ebe33a49a591e081571e9c07b80e50a1e0bf4210853b287a199c2d7854d01c22a5436b931a813f009427a80c304e603dc072850f118a0e7413f84211872286c0b08b01128100964378c5d01ee059c98785af004a030c139809501ca305c287931301ba30e409e831d013d02566238411261e16bc4378c5d01ee09cc48388c501ca1d3428780e7092e1564060813c804b4c3c2d7886f18ba03dc4a4832903fa2b7c1398c39081a030446280e50f4e3edc28740218a8e039a002c2350009006e06889451a4d004e84b84590205002610e8038800b030c00282470036077c0048013079206c419a4013812a006c00981df0c2e1b8c06d92d302410026002801b002602ac04a81df0c26185c3068605047a19f48d180090d921b8c05792d309264cbc14987c31239002600281170479001600481df0c26185c306823d0a2a1ac4440803904160b641bb80cb000a044c18383cd042a1d5422d8fb08037025400481df0c1a08f427e811105b2057c0ef809502220b6411e84fd0012184c30b860d0036050c359401b812a091c0ef811105b2046c11e80130c2e19041a386e300ca018c01c855901ce12f433381950f7e167c13b8e748027006c30680950012077c009811125a9004e00d860d0012077c96a823d0d12008400d80130c2e20040f880cb059a288c1834021847a185c04a8013004200240ef810d0b72035c058844920460b6c08885d7236e288c01240b18026) (q (ReplayFast.packedGroup 6 0x12a02dc541053e0252025c2470a720d6a01fc1bd0641002e00682ad056a073c0238191048e093400f8275007e016c07f81b9041a018c04f8131100207c42de800b259e057c12e400b9226002a01fc00d04ea0ab415a8191048e007c01f809f00c618d4025406384a243ec1d3905b20b21c4c82e404b803e011c050403f803e2aec00682b7003e000c01f8261055a0ad41978275039e011c1268143009646bc2b0809b0fbe1a54122404b801a0adc00f82750322091c1268635143a0bc201fc00d04d60932013c3f100490036023801f007e044c025804d000a018c00681b5047e0f92006c01f009a001401f814d045a009c497800c804f012c27987bf047e1db4264400d801a00e401f804d00c600cc00f814d045a012c070859f036224d40468285073e02da006c04d007e018c0a6801f000a166c2ce8059030a19840b08087001a02ac0c28059074206040bb8027025a1aa41b9400d81ba2c540064063803e00fc089814d045a012c0268005039e016c031860f040204949c58269050a1b2c3b680eb005602a419180a280c7007c025814d009a00140e784f302ca016c30e820b0aca167c031806902dd05962cd85930cbe03820a6c01f009600fc0898039009a00141fe831f039e46dc168865f01261874198839b07060d541d64125809a159c2b082030359038e39b876d048d03862cf8293041a126449a80e127f102ae026803f00720c7c00f81130096140c134893505ae08341c54063803e012c49a804d000a073c30e8565007e166c2ce8063102e057c073403f808e007c025803f22e246ba01fc01f007d02862f685010bae46ba04dc655052101a61198284809718ec31a8112803f007c01c4023857a0b2411e401f8136059400f8215041e0134011804b013e01e418f82bd00d101e615c851680d30c7c24e814f05660e9c0a6404b8046007c04d8165042a083c0268231047a0ae415e80ab0939008e026801f042a083c0118125048e012c09c80210186068a011c09b003e04e407180a10136059400f8125048e085415a82ad00f216f42df836f00d207c404f83a7004501e60508165056a013402380790096007c0fb885b07421f143df859f00c6062487883728143026c0b2801f024a091c010821503ee083c0268455007202841258255056e0ad41568255021209943f381950216216c06181830fae1f2c1f48f77072e24ac3f98ad70a2109960848265050e1c9c796821f1fc50a1e228910084cb11443c64255825e337c38d87150eea0c2a125c0a1048e0ae415e82b3093a04bc0a7814d074e027c1978289014d028612380a1047a44d418f409b845a007c092813901b6026a0d1ccdf03860c620c4c063072a32da0c1c361260105ae1f081a282cb007c09282470096059409c802101b608b4123802503860bdc12089bb02f5059641a8887014d04de09b809e8137011c8db92b10136175c37f404b845a007c0928247014e083c02681830312012c1b082e9032d012e00f820f030606240b5821501b6012c09c8021009a065c1cf83e9068a17a4a1581650fc6184c1224183803e049412380a7041e036c02581f7009a47440c18387032e1efc192404b8ace1584999804b1455091602392b10136137a11dc52f01d2105c20c41ada36e08f20cad10322161c4c883414d84ca3ae41758f9a81e7216c9bb40e3809a13e4071401f845a013400f82472676091407980e308f204fa079c01f048e4cec3b2804725060892071c23d008e065200fc4f9008e007a053c0c30c15007e49a863f044a029c00f8711047604744f582552562175c3a4802507e202440a6802507c2027c1f8809106be04c426e87110bde06b429581d30b36038c0e181bd00f5029e00f8711004a013427c813f0c7618d411e8047013a089495885610bae092408d80a7060e44d41f0844f013e0f14204401f804a007c125824901e604fe023893481e71c44026863b0c6a000434f87dd01e6093401c850712ba199c36e828681e71c4411e813f023644d4183401f804a13e441e80390cce01bc00f80f30f92076a00fc0390cce1c44945801f01f9018614a80610e6a1c94143432981fa1cac066404d809a4672091c461013d003606e80a909da003403f802a809b01348f585d702450136026864306510cf6256858509610cd684c833383b21fcc84e4329853e08a4a0b937d0eb10c8e1cf8086849f093c77842bf8322091a0fcc125048d078e0f184a3057d00a601481f8863300a418c432180520c8a18ec029279d0c460148668861f00a4315430980523022182c02918690c0e0148c6085ef00a459142f5805231b2179c02918310b960148c1282170b94085429580c2078438f829485cb0ea41d383a520850aae155809e8173009417280b885e33d5c7a987131ea90ba63e2837e85cf0244a1180d885c71ee42cf42e1862607347c1834d1fbd0b566b58246859b00842f642b18a62134c271891711d6121c49d93f101cd0abe04f8231047904f64ff824681bf17b42da80df0a4a166c09e42ab886e104a08ac1150fe90a8e118809e85430ca404f42998f22027a148c1b101cd0a3e0508767048d0a362cd8218850b140c11e4271836624bc07341ad857a17120cac09d25610586497808c82bf00ec0b5816f010e02a2095c12b030e0d7c55e41138b4e1da4123410b8262027a072c1dd04e1) (ReplayFast.packedGroup 6 0x63a0ccc199002106560ca8010833f00640cf420386760042100c01912b90426084801080ef01dc00841ff89d200420c2c01100320612014c029002107f61db801083f30c640084181830200420fbc01909dd05be00c816f002105460a8801082cb059400841f18ba600420f6c2ef0021079e154801082bf00640af8010834b0694008414d829a0042052c0190149078e1ec801080e301c400841b5803206d20edc38d002104b600880190259075e200801083ab280400841d387720042090c019024200420e7c847002103fe008801901fd03f607e801081f3006407c801082af004400c815681ef006407b8010837f26ec00841b9a62200420dbc011003241fa0d9d249002106c649b8010835b00648e840cf819e00420c8c71f0021061e17e801082ff1cc400841758db600420adc7130021056634f8010829700648f68010817b006405e414980320f3a0a3c019048104f638b8010822f14c400840f58a760042076c73500210386394801081b71c7400840d78a7e004206ac0190fb902b605680108147028c00840c78cce0042062c535002102ee2a0801081671b74008409385da0042047c7410021021e00c801102de0b2a036c01916c9019e2c98e391d3a09cc753401180ce05d4941817f0be607e409e8011022e14b4036830305aa00941ce817308c6065a036c08704fa1224293406784fa06f409e8011018607a41b380c701c2061c0fc82f5003205c42e580f50b4211ac033806d028e15ec213816c80230064047895d04fa04f4082853309a605d404381c3037a4a0c17b841905ca17cc443835703f200940608011029211ac11288f303ce0aea047c2d5004a023c05982a30176024c062814b01ad03161f8827d037a070c0cb807a817702ac13e40b3804a09f41f0809301570bec01c4093857e021c0ba80cc811f006405d827c810f064409e883504fa030c0f4808702da023c06080c506ae0d9a047c019011e030c0c8817104fa04f40f4853309a620d40a4809325060bd2049c8f308d61684214810c811f20d40fc85f2810f070c13e40818032282a03ec221007101d604992cf01a90046007801080af0e7404740198bb200642f64049a15603343f990a480670acc067401980ea0064012828b007201f427e82fb016600cca0b8057010d00ce01c807d009200cc040808789f617bc145803900fa012406d81bf010d01f614580db035a13ec01980750156150c0ad81950bde00e4045802507c204c40de844f07e20c340488489036e2cf42d0807d11c2030c55f836680df04bc06a82b501260e0c0854033851600cc037819502b501be14580db01da012401c403381b600e40198075004a02ac15f84fd051603b401c806f0cce06c40378159280506c63e481db1e4a1fcc3e28f28835b006400f41a38e2217ea04fce0d013d018e388806283371c443d6415382a6027a0ccc71109c9065638881d2832720a404f41918806091a0c4c193013d061e4c68246830b1c4426440298e2200a20c1c3a304cd052e0a5809e83031c44283417f83fe091a0bbc3d5013d05d6427824682df1c4411a41658e220c7200bc017013d057e388830e829b1c440eb4143865a027a098cde7013d04b63889190824b0e1404f41218e2234da081cadf013d03fe388936881fb1c4427840f98e2227d207bc71126b903be400809e81d70cbc04f40e182ea091a06ec31b013d03660fe809e81af459412340cf8e220f8a05bc19b013d02d61e3809e8163066404f40ad8e221c12051c7110e0d02860f8809e813707b404f4097864e027a047c3a3088d022621c809e80b30cac04f40338066012627e828b2676036c123806f0cce0bfc9fa8075004a093c3e1827a806700cc03a80248067036c00c8049011208c404f87e9015613f4059828b01da03fc07b805900ba00cc047824705fe025c3e187bd0b3e015e1da8e7680671fa413b803280931fa402b8019015613f4059828b04c6036c07680ff01ee0b6402c805d1156026c3a780488137091c17f86671cea426484f82e30665015e00c80b30516015c0514099961203f204bc3e10199021e01d80f6810315942b38187073e065c1ce833901b1004600880ee808b1efc043401981420a2c27e8019013a20fc05a818b008a001a00cc4fd01420a2c0448045003202d40408099013603e404b40aba676033a00cc28b007602d400c80a381ee036a050c1210515026e14582f902b501a64138068812b423477b84a3213d01a60f182c280c747cc27290a8806b00d407d405b87020e8201fc0e70522337c0d98208801b08e404f400b819a03f439a8102800700341268191008e002c001803f053e091c00f804d0a82012c114863500721adc02b80f68097007c8b8403f808e007c01f9171044900fe00680030016011c0c8824d003e013401f824700720254025927f0d6d012e8b8932c807f007c0188978800700e400f800d0096007c8d18025001a0934023803f009a002c05880030322091c02d806904ea018a043c92f032e021a031c0d700c501a60dc92a10f7a05fc07b406384a2445c3f980ac80b724747ec901f224a1c3495082130c46075488b404b8322091c061829c807f00340c88247049a150400f826100b5002e0068191048e093400f82b7056a002c2a0826100964cac01f404b801a0adc00f8191048e0934005854104c2)))) (q (q (ReplayFast.packedGroup 6 0x5bc01080a9015e0a9c03f802b0be6050402f83e102a500ee183811b0f0d00a607f816f014e048431886870d121a2c07b8157000a00840144035840204142e8821480531f2401480630336181c14d400f82de09bc12682070412049c1cd800f05cd00c60c380388047055c07b816f0012008c01080af006a012c01881c9038a073416080ed111a0b4c08d81c680630084053803a8047029c011893b11ea03dc0128009006203d402791270f920112027c69701ea23b42e8816f04d2007c7c880210492044418191f709a606c403b86d7022a0bd417282db0fa20222022c009008a446a018c031009d014609c82d28063012c0ab816f04d203dc07f8005029618ec0188021027100c600282a7051a086404185930062017406180ad12364e2c16c404f8096055c07b80ff001200e40148e791f5e427409382132005012e053815701ee05bc0048121000a1f2401490aa804703dc0c2815702de09a41e088eb0d2e009400485a900420f8405780a9007617440e5811700461fd429680f508d21f3402182a70242077c002868b0406041414092e10505010e03f8253005603bc0bb80a100b2016a01dc16f015e055c07b802500120fc401a8039030e42ac7d7908b0f92090c58180c7213900d60ab80f702de007c04080f10c7603540a581b7000a080404980b3214d008e2e884ea800f001c05c401d80960db2004c0a700120dac1cd87c50f8e1eec00e8023007204bc1e8881726ee03fc32d87e7051e00d412d804280470074004879b0f3a1e3c1b587c50f8e1eec1cf806d0076058412b81190236061407180e503be187200ec00906d61f143e3839f1caa007401c8ea71caa08741098e7b2452396200ecea71c72087c01c40098122009401180090f8e1f1400e8615009e01441f8810880a3062c30480430186028a00ec023003a1f140c592f7003e247201acfe11fd2056c7f340238f8a029c004801d0046273c3e38025012200e41bf803501fe0c5c02840358072024401280b900420fc4126802d006901461f880348047273c72a81f51c8e0d34048401d814e1f1c3e281ad003a159c2b08a8900cd00763e287c7014e00248a4801d0f3206b401280910072015494c8051025e0f44156806e803b02443e280092292029c3e3801d036e00e402a82b3004601e401a812f0256042a02ac039005a4a0c94c812e803b1f143e3801d0296009c08440438042093200ec5370c290026053801d0f761f1c3e2800902de18e407c81b7281e052ca0080e30d12007c0f792f70aee010c0969145013e04a4a08811b005601541834009814e1f1c3e2806b004a024402b90a51fce0024896406b814e1f1c3e289cf004a024402b90a51e6201f4896405787e20882028c3f108b9013e31c814a808f034c3c3402f80ae03b407080ab00f63bc408380ed01c202ac03d8ef100d6421c042804d008e02747d5852d03e205fc852866303a229bc183804f00a20b140a6896500563cfc0c1802f104e0e0c05b809a80f703b403580e10156421c296807b22e2063a03dc0ab01da01ac0709087009a14b40f88047017601ec7d540bb813a082a055c25f010b038403580db010a11c404e9111008e02f2042c06b01da03848438047013a02f2035c52d0cc611a424f82a700d6097c24f80570cc611a429682a701da0384042810101063cfa042c05701c203b424f82631f5614b40f8866308d20a9c03dc07f0072034c26b405782de09a2020c16902ea0c22010c07b0042080401c8041018608b40b880a7010a015c1508103033e03040f340578156010403d8195045a00940108201018605c420f808500ae085c1f080d8810b00840de81f6804301ec0ca8041015608b401280c30042021420e8227042d008611680a7004a01ec01c8041015602ec0e780210542040c06080cd02e6079c08240cd808202ec010810302ce08b4053802501ae01ec0ca80ab073e02441f881a1019a086c3df8162804302ac1168025039e035c03d8195007207b41f081db0042041205dc0c3045a029c01280d700f6065401c804101560bcc0df81e901760f840ed80218342031c01040bb82ce030c01c82a106220d641cf81330351027e8a2820a80f700e402080ab045a0094053809f0176031c0de80c3006601ec09881f706ce05643e7808f127224ec22b83c1084a069407e813280f70f840ed80eb00f503f614c813101d1027e11680390082065c053802500820fc40de807b013e07dc09880eb873a078c0cf409f814e009402080330156073c0d28961115a117c2068415054604c407582cd061901ee061817106ce04c41ce81b30952258445681d48083043403d8041008b031c01c4041845201ec0e1809f018605b43f4814702b202ac0e7817b0cc6008401880e7043201040788e9f0002448c1f8804481e318ec07e81b70535027e06180f102d901ee11482250156070c0de814700f60a8434c822d004a029c0ac808f1272227c22b92f502da06240928137013e0bdc11186d7018204d2114c0d70386051a112c0ab0386051c0ed810c806708b40438024802300cc00841a383460042031c0630021002e005801082d72394008413f82d60042053c0a70021006600c813e84430ca40084215856200420cdc19b002101ce039801080c30184008420f84fe0042105c019256102e605c801082e300640b8418f8032) (ReplayFast.packedGroup 5 0x92406380bf0149004606f801100e5007608f803d011a039200dc23d015e0c1c0418236803309341574013818600e40108205089608ec00d80dd029e047c2f6400f807215a4048929907e21e0c24e81d3058e01e4016400b8012000c0028025001e16040a48159027e00041f8809106e60c5404b8305073e0cdc064800a801f002401280a70072003c1f883e101220d7c7c88087073e0e6c19b830501860bd40dd8485167a0aac172400f804a000c004800102b2004a002c025010e000c004800503ca02441f8800102b2003c009cf910291003e0128003010e00140f2809107e200040ac8039030e00242b4800f0f064a640aa8b7703a60b040e381c9039a05e468a805305b90016002937d001f00840018025001200e40c3800f066a06ac1f980c701c21fcc09c81fe801f021c1364005804a000c053800926fa021c01085810292056400083f10122065c1ae839b066e00e40b28305000a093417284850015001684c90a320ca421c0028f6a800705bc13c80028017030c17a4005818e00da001c16f000a1b5c00580030c76007c00c80f101860662005c0390042003c014802301fe00940048f91030e004c1f8833f0626076494c800a802700a40108009004a004c29680911f2205bc0cb8015003a09a4015401d8a5a03d40628147008a0352009c005001e00840048f91030e1a5c05380130272092400e8197018607e200ec08f1286239c00e807106050076047894311ce24ec33885a102d60354235869302fa0cf2009c00f005203dc847400f801e024400280db0dae00a407f816f073600e4009801f036a000c09380f70f0d004e01c80c701fe01d401080db01ee00ea007c00501b60644014802301f203fc0128027002600840074013833a0d4c1a481fb002608aa007c00f067e00740d3400f80420cfc1a783530692003c009822f003b047c005400f83d6047c0078ecf0071004e095937107060512002c0f70009002e0b78039049a02441f8849d0c42003a002c16f04d20094002802107e200a4053800b0052046c0c6400b8116002a002c02902de024401080af003a001401a8043002604ec22c80ca8027029c009839f0f7e17b42d9816080870084014811b060e029c0148043004203fc124804b021e057422980690345012e0148459089e034428481b7059e0602021c45d08b2025201ac005012200840c28029004a04e40154005803a05bc01080a9015e06140148697014e0094234801f0c760204078814b036e1a24002806121260f840498043006900760b78091030a00a4012804b003a46da025c52d0042024401580f5018a03540cb8147008b037c0dd81f68057)) (q (ReplayFast.packedGroup 4 0x13401c80091fb644ac751834f012204647928211001a4082007c00b004a0564070813d0402003c008c1510186057a007c009004a00140268003014e026401080390fe60fc489780910f7e046414b92cb1a2a0e3c26c839900ca459c94b400b800a013400180250012003c008800b033a1fcc7eb401183c21fcc88d400b804a00240018005009a003c0ac82010072031c10980c30016057c1068151035e1fcc079901c801f00e40008fd32242445c74f8213069e4064048800d87364dda005c2910d6e514c0734007814e009411e8007005e007c18040058072002c002802100060094004800d0122003c1f882e10f06000406380e100a1003606180390016001401280870042000c0538009073e0e6c00883e1003200341b98315003a004c00d8159054a4dda00ec1870042067c34c804102d20c240ac81d712d606ec49f80e9041e06e406f81728037004c0ac8015062240ac7b2856b2029005606492f508360bdc4b481f326f5004e0a380c902e1003600180050072030c1cd8011001615a4004839f002a0d7c94b800c802300940438021000205640af819f02a2078c00c8200801b030c01c8025010e00841f08019040a004c00d800d024604742f6400d87c202c404380190186191400684f303261f2c00e844f029e02d400881390bd2) (q (ReplayFast.packedGroup 3 0x940048021049a002c1cd92df001e00041f0800c801f056400780fb0fe640c2006c021049a0e6c96f8039205a003c061800c801f08040f9819e801b0e6c010824d25be40b401c8311000244e43f587c102860e7c16f8663001a07740e08017004204e400e85eb002a0c54091400d862203d4047801d10e624e2005c7c90009001e0048025014e000c00287c900620122002c0330072000c0128009001600140c38334800b000c002801f0016044c026823d00720024063800703fa00bc3df8271008d002e002801f0042013401c824d0016003406380db0186046412c80cf007d00360018005003e0084126800f0002) (ReplayFast.packedGroup 1 0x10d0fd2001404880070066000c012802107e20934000815900220802002c005000e00e40198003014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32361 : (runProg 6 (evenMask 217) (s32361,get4 s32361 0) p32361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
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
  intro h16 h32 h70 h78 h84 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3193,Z7509,(R u1 Z3 1)⟩,⟨Z980,Z4246,Z980,Z980⟩,⟨Z1563,(R Z5098 u78 78),Z1563,Z1563⟩,⟨(R u49 Z2505 49),Z5752,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3493,Z7666,Z176⟩,⟨Z1149,(R Z4757 u78 78),Z1149,Z1149⟩,⟨Z1780,(R Z5202 u84 84),Z1780,Z1780⟩,⟨(R u49 Z2682 49),Z6569,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3708,Z7809,(R u16 Z362 16)⟩,⟨(R u32 Z1221 32),Z4875,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u70 Z1987 70),(R Z5361 u84 84),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2831,Z6848,Z2831,Z2831⟩⟩,⟨⟨Z593,Z4004,Z593,Z593⟩,⟨(R u92 Z1387 92),Z4998,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2205 u108 108),Z5564,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2963,Z7280,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3235,Z7557,(R u65 Z28 65)⟩,⟨Z1008,Z4498,Z1008,Z1008⟩,⟨(R u32 Z1582 32),(R Z5119 u78 78),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2523 49),Z5842,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,Z7682,(R u65 Z232 65)⟩,⟨Z1166,Z4780,Z1166,Z1166⟩,⟨Z1850,Z5243,Z1850,Z1850⟩,⟨Z2749,Z6666,Z2749,Z2749⟩⟩,⟨⟨(R Z404 u80 80),Z3793,Z7838,(R Z404 u80 80)⟩,⟨Z1276,(R Z4906 u78 78),Z1276,Z1276⟩,⟨Z2041,(R Z5414 u84 84),Z2041,Z2041⟩,⟨Z2848,Z6872,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z683 16),Z4066,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z5029,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u43 Z2244 43),Z5625,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2991,Z7425,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u112 Z3293 112),Z7584,(R u65 Z65 65)⟩,⟨Z1091,Z4648,Z1091,Z1091⟩,⟨Z1617,(R Z5141 u78 78),Z1617,Z1617⟩,⟨(R u113 Z2557 113),Z6190,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3593,Z7771,Z300⟩,⟨Z1185,Z4809,Z1185,Z1185⟩,⟨Z1876,Z5284,Z1876,Z1876⟩,⟨Z2775,Z6787,Z2775,Z2775⟩⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,⟨Z1312,Z4926,Z1312,Z1312⟩,⟨Z2068,Z5443,Z2068,Z2068⟩,⟨Z2866,Z7117,Z2866,Z2866⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z4130 u78 78),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1504,(R Z5058 u78 78),Z1504,Z1504⟩,⟨(R u109 Z2325 109),Z5659,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7457,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3351,Z7630,(R u65 Z127 65)⟩,⟨Z1125,Z4738,Z1125,Z1125⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5172 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,Z6418,Z2626,Z2626⟩⟩,⟨⟨Z336,Z3652,Z7788,Z336⟩,⟨(R u32 Z1203 32),Z4834,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1943,(R Z5314 u84 84),Z1943,Z1943⟩,⟨Z2804,Z6812,Z2804,Z2804⟩⟩,⟨⟨(R u43 Z531 43),Z3879,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1337 92),Z4958,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5493,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2884,Z7200,Z2884,Z2884⟩⟩,⟨⟨Z907,(R Z4173 u78 78),Z907,Z907⟩,⟨(R u32 Z1523 32),(R (R Z5077 u78 78) u84 84),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 Z2363 109),Z5694,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3147 109),Z7482,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3202,Z7534,(R u1 Z8 1)⟩,⟨(R Z985 u84 84),(R Z4262 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5103 u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2509 113),Z5813,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3500,Z7670,Z189⟩,⟨Z1153,(R Z4762 u78 78),Z1153,Z1153⟩,⟨(R u43 Z1789 43),Z5208,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),Z6585,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z372,Z3716,Z7815,Z372⟩,⟨Z1237,Z4883,Z1237,Z1237⟩,⟨Z1996,(R Z5372 u84 84),Z1996,Z1996⟩,⟨Z2836,Z6852,Z2836,Z2836⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4044,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u92 Z1391 92),Z5004,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2214 43),Z5573,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2971,Z7402,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3258 u111 111),Z7561,(R u65 Z32 65)⟩,⟨Z1064,Z4520,Z1064,Z1064⟩,⟨Z1587,(R Z5125 u78 78),Z1587,Z1587⟩,⟨(R u49 Z2529 49),Z5858,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z276 70),Z3547,Z7686,(R u70 Z276 70)⟩,⟨Z1172,(R Z4785 u84 84),Z1172,Z1172⟩,⟨Z1858,Z5249,Z1858,Z1858⟩,⟨Z2756,Z6694,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z437 65),Z3810,Z7843,(R u65 Z437 65)⟩,⟨Z1283,(R Z4910 u78 78),Z1283,Z1283⟩,⟨(R Z2047 u111 111),Z5420,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2852,Z6876,Z2852,Z2852⟩⟩,⟨⟨Z764,Z4086,Z764,Z764⟩,⟨Z1471,Z5035,Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z5631,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7429,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3301 124),Z7600,(R u65 Z69 65)⟩,⟨Z1096,Z4680,Z1096,Z1096⟩,⟨(R Z1621 u96 96),(R Z5147 u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2576 49),Z6298,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z319,Z3613,Z7776,Z319⟩,⟨Z1189,Z4814,Z1189,Z1189⟩,⟨(R Z1885 u108 108),Z5291,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2779,Z6792,Z2779,Z2779⟩⟩,⟨⟨Z495,Z3847,Z495,Z495⟩,⟨Z1316,Z4931,Z1316,Z1316⟩,⟨Z2082,Z5452,Z2082,Z2082⟩,⟨Z2870,Z7142,Z2870,Z2870⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4142 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1509,(R Z5062 u78 78),Z1509,Z1509⟩,⟨Z2329,Z5676,Z2329,Z2329⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7463,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨Z148,Z3384,Z7653,Z148⟩,⟨(R u70 Z1131 70),Z4743,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1731,(R Z5179 u78 78),Z1731,Z1731⟩,⟨(R Z2650 u60 60),Z6434,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z346,Z3671,Z7792,Z346⟩,⟨Z1208,Z4841,Z1208,Z1208⟩,⟨(R Z1967 u6 6),(R Z5323 u84 84),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2811,Z6821,Z2811,Z2811⟩⟩,⟨⟨(R u107 Z547 107),Z3883,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1347 92),Z4965,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2155,Z5508,Z2155,Z2155⟩,⟨Z2889,Z7233,Z2889,Z2889⟩⟩,⟨⟨(R Z931 u84 84),(R Z4182 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1528,(R (R Z5082 u78 78) u84 84),Z1528,Z1528⟩,⟨(R u112 Z2475 112),Z5704,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3158,Z7487,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3207,Z7538,(R u65 Z20 65)⟩,⟨Z992,(R Z4312 u84 84),Z992,Z992⟩,⟨(R u32 Z1574 32),(R Z5108 u78 78),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2513 113),Z5824,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3506,Z7674,(R Z193 u84 84)⟩,⟨Z1158,(R Z4768 u84 84),Z1158,Z1158⟩,⟨(R u107 Z1818 107),Z5213,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2725 113),Z6597,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3735,Z7827,(R u70 Z383 70)⟩,⟨(R (R Z1252 u84 84) u96 96),Z4890,(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2020,(R Z5393 u84 84),Z2020,Z2020⟩,⟨Z2840,Z6856,Z2840,Z2840⟩⟩,⟨⟨(R u45 Z637 45),(R Z4050 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u92 Z1395 92),Z5010,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2225 43),Z5586,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2978,Z7408,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3262 u111 111),Z7566,(R u1 Z38 1)⟩,⟨Z1070,Z4548,Z1070,Z1070⟩,⟨Z1609,(R Z5130 u78 78),Z1609,Z1609⟩,⟨(R u113 Z2549 113),Z5970,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3559,Z7701,(R u70 Z289 70)⟩,⟨Z1177,(R Z4792 u84 84),Z1177,Z1177⟩,⟨Z1863,Z5254,Z1863,Z1863⟩,⟨Z2763,Z6739,Z2763,Z2763⟩⟩,⟨⟨Z455,Z3820,Z7847,Z455⟩,⟨Z1293,(R Z4915 u78 78),Z1293,Z1293⟩,⟨Z2052,Z5425,Z2052,Z2052⟩,⟨Z2857,Z6880,Z2857,Z2857⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4094,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1493,Z5041,Z1493,Z1493⟩,⟨(R u45 Z2312 45),Z5639,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),Z7433,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,Z7608,(R u1 Z89 1)⟩,⟨Z1102,Z4720,Z1102,Z1102⟩,⟨(R u32 Z1629 32),(R Z5161 u78 78),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2603 113),Z6330,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z324,Z3617,Z7780,Z324⟩,⟨Z1193,Z4824,Z1193,Z1193⟩,⟨Z1890,Z5297,Z1890,Z1890⟩,⟨Z2784,Z6797,Z2784,Z2784⟩⟩,⟨⟨(R Z506 u78 78),Z3866,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1326,(R Z4937 u84 84),Z1326,Z1326⟩,⟨(R u112 Z2086 112),Z5473,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2875,Z7157,Z2875,Z2875⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4154 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1515,(R Z5067 u78 78),Z1515,Z1515⟩,⟨(R u45 Z2337 45),Z5681,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3115 45),Z7474,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z161,Z3417,Z7657,Z161⟩,⟨(R u70 Z1135 70),Z4749,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1754,(R Z5189 u78 78),Z1754,Z1754⟩,⟨(R Z2654 u60 60),Z6458,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z350,Z3677,Z7796,Z350⟩,⟨(R u32 Z1212 32),Z4847,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1975,(R Z5341 u84 84),Z1975,Z1975⟩,⟨Z2818,Z6825,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z556 107),Z3974,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,Z4975,Z1353,Z1353⟩,⟨Z2178,Z5530,Z2178,Z2178⟩,⟨Z2893,Z7246,Z2893,Z2893⟩⟩,⟨⟨Z936,Z4204,Z936,Z936⟩,⟨(R u32 Z1532 32),(R Z5088 u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z5731,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨Z3173,Z7496,Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,Z7553,(R u65 Z24 65)⟩,⟨Z999,Z4444,Z999,Z999⟩,⟨(R u32 Z1578 32),(R Z5114 u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2518 113),Z5834,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3522,Z7678,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1162,Z4772,Z1162,Z1162⟩,⟨Z1833,Z5220,Z1833,Z1833⟩,⟨Z2736,Z6618,Z2736,Z2736⟩⟩,⟨⟨(R u70 Z391 70),Z3767,Z7834,(R u70 Z391 70)⟩,⟨Z1258,Z4900,Z1258,Z1258⟩,⟨Z2028,(R Z5401 u84 84),Z2028,Z2028⟩,⟨Z2844,Z6867,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z660 109),Z4056,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1442 92),Z5023,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2238 107),Z5596,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2986 124),Z7417,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z3268 32),Z7574,(R u1 Z45 1)⟩,⟨Z1077,Z4628,Z1077,Z1077⟩,⟨Z1613,(R Z5136 u78 78),Z1613,Z1613⟩,⟨(R u113 Z2553 113),Z6026,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3575,Z7711,(R u70 Z296 70)⟩,⟨Z1181,Z4800,Z1181,Z1181⟩,⟨Z1869,Z5267,Z1869,Z1869⟩,⟨Z2770,Z6780,Z2770,Z2770⟩⟩,⟨⟨Z474,Z3826,Z7851,Z474⟩,⟨Z1304,Z4922,Z1304,Z1304⟩,⟨Z2059,Z5432,Z2059,Z2059⟩,⟨Z2862,Z7087,Z2862,Z2862⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4114,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1497,Z5052,Z1497,Z1497⟩,⟨(R u109 Z2317 109),Z5649,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3079 124),Z7453,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,Z7618,(R u65 Z116 65)⟩,⟨Z1110,Z4734,Z1110,Z1110⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5166 u78 78),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2613 113),Z6398,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z3633,Z7784,Z331⟩,⟨Z1197,Z4829,Z1197,Z1197⟩,⟨(R u109 Z1918 109),Z5308,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2795,Z6803,Z2795,Z2795⟩⟩,⟨⟨(R Z510 u78 78),Z3875,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1333 u28 28),Z4952,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u112 Z2093 112),Z5480,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2879,Z7190,Z2879,Z2879⟩⟩,⟨⟨Z896,(R Z4162 u78 78),Z896,Z896⟩,⟨Z1519,(R (R Z5073 u78 78) u84 84),Z1519,Z1519⟩,⟨(R u112 (R u109 Z2357 109) 112),Z5687,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨(R u109 Z3139 109),Z7478,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z166,Z3452,Z7662,Z166⟩,⟨(R u70 Z1140 70),(R Z4753 u78 78),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1771,(R Z5195 u84 84),Z1771,Z1771⟩,⟨(R u124 Z2668 124),Z6486,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3684,Z7804,(R u16 Z358 16)⟩,⟨Z1217,Z4857,Z1217,Z1217⟩,⟨(R u70 Z1982 70),(R Z5351 u84 84),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2823,Z6830,Z2823,Z2823⟩⟩,⟨⟨Z565,(R Z3980 u78 78),Z565,Z565⟩,⟨(R Z1381 u28 28),Z4984,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,Z5540,Z2201,Z2201⟩,⟨(R u113 Z2937 113),Z7261,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z958,Z4224,Z958,Z958⟩,⟨Z1538,(R Z5093 u78 78),Z1538,Z1538⟩,⟨(R u49 Z2495 49),Z5741,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3181,Z7504,Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3197,Z7510,(R u1 Z4 1)⟩,⟨Z981,Z4248,Z981,Z981⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5100 u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2506 113),Z5790,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z178,Z3495,Z7667,Z178⟩,⟨Z1150,(R Z4759 u78 78),Z1150,Z1150⟩,⟨Z1781,(R Z5204 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2688 49),Z6578,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z363,Z3710,Z7811,Z363⟩,⟨Z1224,Z4877,Z1224,Z1224⟩,⟨(R u70 Z1988 70),(R Z5362 u84 84),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2833,Z6849,Z2833,Z2833⟩⟩,⟨⟨(R u92 Z594 92),Z4008,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1388 92),Z5000,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2206,Z5565,Z2206,Z2206⟩,⟨Z2965,Z7285,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3236,Z7558,(R u65 Z29 65)⟩,⟨Z1042,Z4500,Z1042,Z1042⟩,⟨Z1583,(R Z5120 u78 78),Z1583,Z1583⟩,⟨(R u49 Z2524 49),Z5848,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3543,Z7683,(R u65 Z233 65)⟩,⟨Z1167,Z4782,Z1167,Z1167⟩,⟨Z1853,Z5245,Z1853,Z1853⟩,⟨Z2750,Z6674,Z2750,Z2750⟩⟩,⟨⟨Z406,Z3794,Z7839,Z406⟩,⟨Z1278,(R Z4907 u78 78),Z1278,Z1278⟩,⟨(R Z2043 u111 111),(R Z5417 u84 84),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2849,Z6873,Z2849,Z2849⟩⟩,⟨⟨(R Z696 u6 6),Z4074,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1466,Z5030,Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z5626,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2997,Z7426,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u124 Z3295 124),Z7587,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1093,Z4652,Z1093,Z1093⟩,⟨Z1618,(R Z5142 u78 78),Z1618,Z1618⟩,⟨(R u113 Z2558 113),Z6198,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,Z3595,Z7772,Z308⟩,⟨Z1186,Z4811,Z1186,Z1186⟩,⟨Z1879,Z5286,Z1879,Z1879⟩,⟨Z2776,Z6788,Z2776,Z2776⟩⟩,⟨⟨Z484,Z3831,Z484,Z484⟩,⟨Z1313,Z4928,Z1313,Z1313⟩,⟨(R u112 Z2077 112),Z5446,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2867,Z7138,Z2867,Z2867⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z4132 u78 78),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1505,(R Z5059 u78 78),Z1505,Z1505⟩,⟨(R u109 Z2326 109),Z5661,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3089 124),Z7458,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,Z7634,(R u65 Z128 65)⟩,⟨(R u70 Z1127 70),Z4739,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5174 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z6422,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3653,Z7789,Z340⟩,⟨Z1205,Z4836,Z1205,Z1205⟩,⟨Z1964,(R Z5315 u84 84),Z1964,Z1964⟩,⟨Z2807,Z6813,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z532 43),Z3880,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1344 92),Z4959,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5498,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,Z7201,Z2885,Z2885⟩⟩,⟨⟨Z908,(R Z4174 u78 78),Z908,Z908⟩,⟨Z1525,(R (R Z5079 u78 78) u84 84),Z1525,Z1525⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5696,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3150 109),Z7483,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3204,Z7535,(R u1 Z16 1)⟩,⟨(R Z986 u84 84),(R Z4272 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5104 u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2510 113),Z5816,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3501,Z7671,(R Z190 u84 84)⟩,⟨Z1154,(R Z4764 u78 78),Z1154,Z1154⟩,⟨(R u43 Z1801 43),Z5209,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2713 113),Z6586,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3719,Z7816,(R u16 Z373 16)⟩,⟨(R (R Z1248 u84 84) u96 96),Z4885,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2006,(R Z5386 u84 84),Z2006,Z2006⟩,⟨Z2837,Z6853,Z2837,Z2837⟩⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,⟨(R u92 Z1392 92),Z5005,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2216 43),Z5576,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2973 124),Z7403,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3259,Z7562,(R u65 Z34 65)⟩,⟨Z1065,Z4524,Z1065,Z1065⟩,⟨Z1588,(R Z5126 u78 78),Z1588,Z1588⟩,⟨(R u49 Z2530 49),Z5859,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 Z277 70),Z3553,Z7687,(R u70 Z277 70)⟩,⟨Z1173,(R Z4786 u84 84),Z1173,Z1173⟩,⟨Z1859,Z5250,Z1859,Z1859⟩,⟨Z2757,Z6697,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z3813,Z7844,(R u65 Z440 65)⟩,⟨Z1286,(R Z4912 u78 78),Z1286,Z1286⟩,⟨(R Z2048 u111 111),Z5422,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2853,Z6877,Z2853,Z2853⟩⟩,⟨⟨Z767,Z4089,Z767,Z767⟩,⟨Z1477,Z5036,Z1477,Z1477⟩,⟨(R u45 Z2301 45),Z5634,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7430,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 (R u112 Z3302 112) 124),Z7601,(R u65 Z70 65)⟩,⟨Z1097,Z4692,Z1097,Z1097⟩,⟨(R Z1623 u96 96),(R Z5157 u78 78),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2579 49),Z6302,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3614,Z7777,Z320⟩,⟨Z1190,Z4815,Z1190,Z1190⟩,⟨(R Z1887 u108 108),Z5292,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2781,Z6793,Z2781,Z2781⟩⟩,⟨⟨Z500,Z3848,Z500,Z500⟩,⟨Z1317,Z4933,Z1317,Z1317⟩,⟨(R u112 Z2083 112),Z5460,(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2872,Z7144,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4144 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1510,(R Z5064 u78 78),Z1510,Z1510⟩,⟨(R u45 Z2334 45),Z5678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7464,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z158,Z3385,Z7654,Z158⟩,⟨Z1132,Z4744,Z1132,Z1132⟩,⟨Z1742,(R Z5181 u78 78),Z1742,Z1742⟩,⟨Z2651,Z6438,Z2651,Z2651⟩⟩,⟨⟨Z347,Z3672,Z7793,Z347⟩,⟨(R u32 Z1209 32),Z4842,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1968 u6 6),(R Z5325 u84 84),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2812,Z6822,Z2812,Z2812⟩⟩,⟨⟨(R u107 Z548 107),Z3884,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1348 92),Z4967,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2175,Z5515,Z2175,Z2175⟩,⟨Z2890,Z7234,Z2890,Z2890⟩⟩,⟨⟨(R Z932 u84 84),(R Z4184 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1529,(R (R Z5084 u78 78) u84 84),Z1529,Z1529⟩,⟨(R u112 (R (R Z2482 u108 108) u111 111) 112),Z5707,(R u112 (R (R Z2482 u108 108) u111 111) 112),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩,⟨Z3165,Z7488,Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3208,Z7541,(R u65 Z21 65)⟩,⟨Z993,Z4408,Z993,Z993⟩,⟨(R u32 Z1575 32),(R Z5109 u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2515 113),Z5826,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3517,Z7675,Z194⟩,⟨Z1159,Z4769,Z1159,Z1159⟩,⟨(R u107 Z1819 107),Z5214,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2726 113),Z6598,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z3739,Z7829,Z385⟩,⟨(R (R Z1253 u84 84) u96 96),Z4892,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2021,(R Z5395 u84 84),Z2021,Z2021⟩,⟨Z2841,Z6857,Z2841,Z2841⟩⟩,⟨⟨(R u45 Z638 45),(R Z4051 u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1397,Z5011,Z1397,Z1397⟩,⟨(R u107 Z2232 107),Z5590,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2983 124),Z7410,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3263 u111 111),Z7569,(R u1 Z39 1)⟩,⟨Z1071,Z4549,Z1071,Z1071⟩,⟨Z1610,(R Z5131 u78 78),Z1610,Z1610⟩,⟨(R u113 Z2550 113),Z5978,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z292 70),Z3564,Z7703,(R u70 Z292 70)⟩,⟨Z1178,(R Z4795 u84 84),Z1178,Z1178⟩,⟨Z1864,Z5256,Z1864,Z1864⟩,⟨Z2764,Z6742,Z2764,Z2764⟩⟩,⟨⟨Z459,Z3821,Z7848,Z459⟩,⟨Z1299,(R Z4917 u78 78),Z1299,Z1299⟩,⟨Z2053,Z5427,Z2053,Z2053⟩,⟨Z2858,Z6883,Z2858,Z2858⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4096,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1494,Z5043,Z1494,Z1494⟩,⟨(R u109 Z2314 109),Z5641,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3041 107),Z7435,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,Z7610,(R u1 Z91 1)⟩,⟨Z1104,Z4730,Z1104,Z1104⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5163 u78 78),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2604 113),Z6334,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z325,Z3618,Z7781,Z325⟩,⟨Z1194,Z4825,Z1194,Z1194⟩,⟨(R u45 Z1892 45),Z5299,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2785,Z6798,Z2785,Z2785⟩⟩,⟨⟨(R Z507 u78 78),Z3868,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,(R Z4944 u84 84),Z1327,Z1327⟩,⟨(R u112 Z2089 112),Z5474,(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2876,Z7158,Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4156 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1516,(R Z5069 u78 78),Z1516,Z1516⟩,⟨(R u45 Z2338 45),Z5683,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3121 45),Z7475,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z162,Z3418,Z7658,Z162⟩,⟨Z1136,Z4750,Z1136,Z1136⟩,⟨Z1755,(R Z5192 u78 78),Z1755,Z1755⟩,⟨(R u124 Z2659 124),Z6470,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z351,Z3680,Z7797,Z351⟩,⟨Z1214,Z4848,Z1214,Z1214⟩,⟨(R u70 Z1976 70),(R Z5344 u84 84),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2820,Z6826,Z2820,Z2820⟩⟩,⟨⟨(R u107 Z557 107),Z3976,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1358,Z4977,Z1358,Z1358⟩,⟨Z2180,Z5531,Z2180,Z2180⟩,⟨(R u49 Z2902 49),Z7247,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z941,Z4206,Z941,Z941⟩,⟨(R u32 Z1533 32),(R Z5089 u78 78),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),Z5732,(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112)⟩,⟨Z3176,Z7499,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3220,Z7554,(R u65 Z25 65)⟩,⟨Z1001,Z4464,Z1001,Z1001⟩,⟨(R u32 Z1579 32),(R Z5115 u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2519 113),Z5837,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3524,Z7679,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1163,Z4775,Z1163,Z1163⟩,⟨Z1837,Z5221,Z1837,Z1837⟩,⟨Z2742,Z6638,Z2742,Z2742⟩⟩,⟨⟨(R u70 Z392 70),Z3769,Z7835,(R u70 Z392 70)⟩,⟨Z1266,Z4903,Z1266,Z1266⟩,⟨Z2029,(R Z5402 u84 84),Z2029,Z2029⟩,⟨Z2845,Z6869,Z2845,Z2845⟩⟩,⟨⟨(R u109 Z663 109),(R Z4058 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5025,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2239 107),Z5604,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2987 124),Z7418,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z3273 32),Z7575,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1083,Z4636,Z1083,Z1083⟩,⟨Z1614,(R Z5137 u78 78),Z1614,Z1614⟩,⟨(R u113 Z2554 113),Z6118,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3579,Z7729,(R (R u70 Z297 70) u78 78)⟩,⟨Z1182,Z4801,Z1182,Z1182⟩,⟨Z1870,Z5279,Z1870,Z1870⟩,⟨Z2771,Z6781,Z2771,Z2771⟩⟩,⟨⟨Z475,Z3827,Z7852,Z475⟩,⟨Z1305,Z4923,Z1305,Z1305⟩,⟨Z2061,Z5439,Z2061,Z2061⟩,⟨Z2863,Z7095,Z2863,Z2863⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4116,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1498,Z5053,Z1498,Z1498⟩,⟨(R u109 Z2322 109),Z5652,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7454,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,Z7619,(R u65 Z117 65)⟩,⟨Z1113,(R Z4735 u84 84),Z1113,Z1113⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5168 u78 78),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2614 113),Z6402,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z3637,Z7785,Z332⟩,⟨Z1198,Z4830,Z1198,Z1198⟩,⟨(R u109 Z1924 109),Z5309,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2796,Z6805,Z2796,Z2796⟩⟩,⟨⟨(R Z511 u78 78),Z3876,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1334 92),Z4954,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u112 Z2095 112),Z5486,(R u112 Z2095 112),(R u112 Z2095 112)⟩,⟨Z2880,Z7191,Z2880,Z2880⟩⟩,⟨⟨Z904,(R Z4164 u78 78),Z904,Z904⟩,⟨(R u32 Z1520 32),(R (R Z5074 u78 78) u84 84),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z5689,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨(R u109 Z3141 109),Z7479,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z167,Z3488,Z7663,Z167⟩,⟨(R u70 Z1141 70),(R Z4754 u78 78),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1774,(R Z5199 u84 84),Z1774,Z1774⟩,⟨(R u124 Z2671 124),Z6490,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z359,Z3686,Z7805,Z359⟩,⟨(R u32 Z1218 32),Z4858,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u70 Z1984 70),(R Z5355 u84 84),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2827,Z6833,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z570 16),Z3984,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1382 u28 28),Z4989,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2202 u108 108),Z5541,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2942,Z7263,Z2942,Z2942⟩⟩,⟨⟨Z959,Z4228,Z959,Z959⟩,⟨Z1544,(R Z5094 u78 78),Z1544,Z1544⟩,⟨(R u49 Z2496 49),Z5742,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3182,Z7506,Z3182,Z3182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3198,Z7511,(R u1 Z5 1)⟩,⟨(R Z983 u84 84),Z4252,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1567 u96 96),(R Z5101 u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u113 Z2507 113),Z5806,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3496,Z7668,Z185⟩,⟨Z1151,(R Z4760 u78 78),Z1151,Z1151⟩,⟨Z1782,(R Z5206 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2694 49),Z6581,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3712,Z7812,(R u16 Z370 16)⟩,⟨Z1230,Z4881,Z1230,Z1230⟩,⟨(R u70 Z1989 70),(R Z5365 u84 84),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2834,Z6850,Z2834,Z2834⟩⟩,⟨⟨(R u92 Z599 92),Z4020,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1389 92),Z5001,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2212 43),Z5566,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2968 u60 60),Z7398,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,Z7559,(R u65 Z30 65)⟩,⟨Z1044,Z4508,Z1044,Z1044⟩,⟨Z1584,(R Z5121 u78 78),Z1584,Z1584⟩,⟨(R u49 Z2525 49),Z5849,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3545,Z7684,(R u65 Z237 65)⟩,⟨Z1168,Z4783,Z1168,Z1168⟩,⟨Z1856,Z5246,Z1856,Z1856⟩,⟨Z2751,Z6682,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z414 1),Z3799,Z7841,(R u1 Z414 1)⟩,⟨Z1279,(R Z4908 u78 78),Z1279,Z1279⟩,⟨(R Z2044 u111 111),Z5418,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2850,Z6874,Z2850,Z2850⟩⟩,⟨⟨Z724,Z4076,Z724,Z724⟩,⟨Z1467,Z5032,Z1467,Z1467⟩,⟨(R u43 Z2251 43),Z5628,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,Z7427,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u124 (R u112 Z3296 112) 124),Z7598,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1094,Z4668,Z1094,Z1094⟩,⟨(R Z1619 u96 96),(R Z5144 u78 78),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2574,Z6218,Z2574,Z2574⟩⟩,⟨⟨Z309,Z3596,Z7773,Z309⟩,⟨Z1187,Z4812,Z1187,Z1187⟩,⟨Z1882,Z5288,Z1882,Z1882⟩,⟨Z2777,Z6789,Z2777,Z2777⟩⟩,⟨⟨Z488,Z3842,Z488,Z488⟩,⟨Z1314,Z4929,Z1314,Z1314⟩,⟨Z2079,Z5447,Z2079,Z2079⟩,⟨Z2868,Z7140,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4136 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1506,(R Z5060 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2327 109),Z5662,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7459,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,Z7639,(R u65 Z130 65)⟩,⟨(R u70 Z1129 70),Z4740,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2634,Z6426,Z2634,Z2634⟩⟩,⟨⟨Z341,Z3654,Z7790,Z341⟩,⟨(R u32 Z1206 32),Z4837,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1965 u6 6),(R Z5316 u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2809,Z6814,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z542 107),Z3881,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1345 92),Z4962,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5504,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2886,Z7211,Z2886,Z2886⟩⟩,⟨⟨Z927,(R Z4175 u78 78),Z927,Z927⟩,⟨Z1526,(R (R Z5080 u78 78) u84 84),Z1526,Z1526⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5697,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3151 109),Z7484,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3205,Z7536,(R u1 Z18 1)⟩,⟨Z988,(R Z4284 u84 84),Z988,Z988⟩,⟨Z1572,(R Z5106 u78 78),Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z5817,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3503,Z7672,(R Z191 u84 84)⟩,⟨Z1155,(R Z4766 u78 78),Z1155,Z1155⟩,⟨(R u43 Z1802 43),Z5210,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2714 113),Z6587,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3722,Z7819,(R u70 Z380 70)⟩,⟨(R (R Z1249 u84 84) u96 96),Z4887,(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2017,(R Z5389 u84 84),Z2017,Z2017⟩,⟨Z2838,Z6854,Z2838,Z2838⟩⟩,⟨⟨(R u45 Z628 45),Z4048,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1393 92),Z5006,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2222 43),Z5582,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),Z7405,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z35,(R Z3260 u111 111),Z7563,Z35⟩,⟨Z1067,Z4532,Z1067,Z1067⟩,⟨Z1590,(R Z5127 u78 78),Z1590,Z1590⟩,⟨(R u49 Z2531 49),Z5862,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 Z283 70),Z3555,Z7699,(R u70 Z283 70)⟩,⟨Z1175,(R Z4788 u84 84),Z1175,Z1175⟩,⟨Z1860,Z5251,Z1860,Z1860⟩,⟨Z2759,Z6698,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z446 65),Z3817,Z7845,(R u65 Z446 65)⟩,⟨Z1287,(R Z4913 u78 78),Z1287,Z1287⟩,⟨Z2049,Z5423,Z2049,Z2049⟩,⟨Z2855,Z6878,Z2855,Z2855⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4091,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1489,Z5038,Z1489,Z1489⟩,⟨(R u45 Z2306 45),Z5636,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7431,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u112 Z3304 112),Z7602,(R u65 Z71 65)⟩,⟨Z1099,Z4716,Z1099,Z1099⟩,⟨(R u32 Z1627 32),(R Z5158 u78 78),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2588 49),Z6306,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z321,Z3615,Z7778,Z321⟩,⟨Z1191,Z4820,Z1191,Z1191⟩,⟨(R Z1888 u108 108),Z5294,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2782,Z6794,Z2782,Z2782⟩⟩,⟨⟨Z501,Z3854,Z501,Z501⟩,⟨Z1324,Z4935,Z1324,Z1324⟩,⟨(R u112 Z2084 112),Z5462,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2873,Z7149,Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4146 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1513,(R Z5065 u78 78),Z1513,Z1513⟩,⟨(R u45 Z2335 45),Z5679,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,Z7468,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z159,Z3388,Z7655,Z159⟩,⟨(R u70 Z1133 70),Z4745,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1745,(R Z5182 u78 78),Z1745,Z1745⟩,⟨(R Z2652 u60 60),Z6442,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z348,Z3674,Z7794,Z348⟩,⟨(R u32 Z1210 32),Z4843,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1969 u6 6),(R Z5326 u84 84),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2815,Z6823,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z551 107),Z3885,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1349 92),Z4971,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2176,Z5517,Z2176,Z2176⟩,⟨Z2891,Z7237,Z2891,Z2891⟩⟩,⟨⟨(R Z933 u84 84),(R Z4186 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u32 Z1530 32),(R (R Z5086 u78 78) u84 84),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),Z5724,(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩,⟨Z3169,Z7489,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3209,Z7548,(R u65 Z22 65)⟩,⟨Z995,Z4416,Z995,Z995⟩,⟨(R u32 Z1576 32),(R Z5111 u78 78),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2516 113),Z5827,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,Z7676,(R u1 Z206 1)⟩,⟨Z1160,Z4770,Z1160,Z1160⟩,⟨(R u107 Z1827 107),Z5215,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2731,Z6610,Z2731,Z2731⟩⟩,⟨⟨Z386,Z3756,Z7831,Z386⟩,⟨Z1254,Z4893,Z1254,Z1254⟩,⟨Z2022,(R Z5396 u84 84),Z2022,Z2022⟩,⟨Z2842,Z6858,Z2842,Z2842⟩⟩,⟨⟨(R u109 Z657 109),(R Z4052 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1400,Z5021,Z1400,Z1400⟩,⟨(R u107 Z2233 107),Z5591,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2984 124),Z7411,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3264,Z7572,(R u1 Z43 1)⟩,⟨Z1072,Z4552,Z1072,Z1072⟩,⟨Z1611,(R Z5132 u78 78),Z1611,Z1611⟩,⟨(R u113 Z2551 113),Z6006,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3572,Z7704,(R (R u70 Z294 70) u78 78)⟩,⟨Z1179,(R Z4798 u84 84),Z1179,Z1179⟩,⟨Z1866,Z5257,Z1866,Z1866⟩,⟨Z2768,Z6758,Z2768,Z2768⟩⟩,⟨⟨Z466,Z3823,Z7849,Z466⟩,⟨Z1301,(R Z4919 u78 78),Z1301,Z1301⟩,⟨Z2055,Z5429,Z2055,Z2055⟩,⟨Z2859,Z7073,Z2859,Z2859⟩⟩,⟨⟨(R Z776 u111 111),Z4100,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1495,Z5045,Z1495,Z1495⟩,⟨(R u109 Z2315 109),Z5642,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),Z7442,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,Z7611,(R u1 Z100 1)⟩,⟨Z1106,Z4732,Z1106,Z1106⟩,⟨(R u32 Z1634 32),(R Z5164 u78 78),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2605 113),Z6346,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3619,Z7782,Z328⟩,⟨Z1195,Z4826,Z1195,Z1195⟩,⟨(R u45 Z1904 45),Z5301,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2786,Z6800,Z2786,Z2786⟩⟩,⟨⟨(R Z508 u78 78),Z3873,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1328 u28 28),(R Z4948 u84 84),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u112 Z2090 112),Z5477,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2877,Z7159,Z2877,Z2877⟩⟩,⟨⟨Z883,(R Z4158 u78 78),Z883,Z883⟩,⟨Z1517,(R Z5071 u78 78),Z1517,Z1517⟩,⟨(R u45 Z2339 45),Z5685,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3134 109),Z7476,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z164,Z3434,Z7659,Z164⟩,⟨(R u70 Z1137 70),(R Z4751 u78 78),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1756,(R Z5193 u84 84),Z1756,Z1756⟩,⟨(R u124 Z2662 124),Z6474,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z352,Z3682,Z7798,Z352⟩,⟨(R u32 Z1215 32),Z4853,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u70 Z1979 70),(R Z5348 u84 84),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2821,Z6827,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z558 107),(R Z3978 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,Z4978,Z1360,Z1360⟩,⟨Z2199,Z5533,Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z7259,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z954,Z4208,Z954,Z954⟩,⟨(R u32 Z1534 32),(R Z5090 u78 78),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2490 49),Z5736,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3179,Z7501,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3232,Z7555,(R u65 Z26 65)⟩,⟨Z1002,Z4484,Z1002,Z1002⟩,⟨(R u32 Z1580 32),(R Z5116 u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2521 113),Z5839,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3525,Z7680,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1164,Z4776,Z1164,Z1164⟩,⟨Z1847,Z5233,Z1847,Z1847⟩,⟨Z2745,Z6650,Z2745,Z2745⟩⟩,⟨⟨(R u70 Z395 70),Z3773,Z7836,(R u70 Z395 70)⟩,⟨Z1267,(R Z4904 u78 78),Z1267,Z1267⟩,⟨Z2032,(R Z5404 u84 84),Z2032,Z2032⟩,⟨Z2846,Z6870,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z664 109),Z4062,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5027,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2240 107),Z5606,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2988 124),Z7419,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z3279 32),Z7576,(R u65 Z63 65)⟩,⟨Z1089,Z4644,Z1089,Z1089⟩,⟨Z1615,(R Z5139 u78 78),Z1615,Z1615⟩,⟨(R u113 Z2555 113),Z6174,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3589,Z7732,(R (R u70 Z298 70) u78 78)⟩,⟨Z1183,Z4802,Z1183,Z1183⟩,⟨Z1873,Z5281,Z1873,Z1873⟩,⟨Z2772,Z6784,Z2772,Z2772⟩⟩,⟨⟨Z477,Z3828,Z477,Z477⟩,⟨Z1306,Z4924,Z1306,Z1306⟩,⟨Z2062,Z5441,Z2062,Z2062⟩,⟨Z2864,Z7109,Z2864,Z2864⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4122 u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1499,Z5056,Z1499,Z1499⟩,⟨(R u109 Z2323 109),Z5655,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3083 124),Z7455,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,Z7620,(R u65 Z118 65)⟩,⟨Z1123,Z4736,Z1123,Z1123⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z5170 u78 78),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u113 Z2616 113),Z6406,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z3639,Z7786,Z334⟩,⟨Z1200,Z4831,Z1200,Z1200⟩,⟨(R u109 Z1931 109),Z5312,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2797,Z6806,Z2797,Z2797⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨(R u92 Z1335 92),Z4955,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2098,Z5487,Z2098,Z2098⟩,⟨Z2881,Z7193,Z2881,Z2881⟩⟩,⟨⟨Z905,(R Z4166 u78 78),Z905,Z905⟩,⟨(R u32 Z1521 32),(R (R Z5075 u78 78) u84 84),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u109 Z2360 109),Z5691,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3143 109),Z7480,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z172,Z3489,Z7664,Z172⟩,⟨Z1143,(R Z4755 u78 78),Z1143,Z1143⟩,⟨Z1778,(R Z5200 u84 84),Z1778,Z1778⟩,⟨(R Z2677 u84 84),Z6497,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z360,Z3688,Z7807,Z360⟩,⟨(R u32 Z1219 32),Z4870,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u70 Z1985 70),(R Z5356 u84 84),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2828,Z6834,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z576 16),Z4000,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1383 u28 28),Z4994,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2203 u108 108),Z5558,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2946,Z7264,Z2946,Z2946⟩⟩,⟨⟨Z960,Z4232,Z960,Z960⟩,⟨Z1550,(R Z5095 u78 78),Z1550,Z1550⟩,⟨(R u49 Z2499 49),Z5748,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3184,Z7507,Z3184,Z3184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3199,Z7517,(R u1 Z7 1)⟩,⟨(R Z984 u84 84),(R Z4256 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5102 u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2508 113),Z5812,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3498,Z7669,(R Z188 u84 84)⟩,⟨Z1152,(R Z4761 u78 78),Z1152,Z1152⟩,⟨Z1784,(R Z5207 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2708 113),Z6582,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3713,Z7814,(R u16 Z371 16)⟩,⟨Z1231,Z4882,Z1231,Z1231⟩,⟨Z1990,(R Z5371 u84 84),Z1990,Z1990⟩,⟨Z2835,Z6851,Z2835,Z2835⟩⟩,⟨⟨(R u92 Z605 92),Z4036,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1390 92),Z5003,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2213 43),Z5570,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2970 u60 60),Z7399,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,Z7560,(R u65 Z31 65)⟩,⟨Z1063,Z4512,Z1063,Z1063⟩,⟨Z1585,(R Z5123 u78 78),Z1585,Z1585⟩,⟨(R u49 Z2526 49),Z5852,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3546,Z7685,(R u65 Z239 65)⟩,⟨Z1170,(R Z4784 u84 84),Z1170,Z1170⟩,⟨Z1857,Z5247,Z1857,Z1857⟩,⟨Z2754,Z6686,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),Z3800,Z7842,(R u65 Z434 65)⟩,⟨Z1281,(R Z4909 u78 78),Z1281,Z1281⟩,⟨(R Z2046 u111 111),Z5419,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2851,Z6875,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z732 16),Z4080,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1468,Z5034,Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z5630,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),Z7428,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u112 Z3298 112),Z7599,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R Z1620 u96 96),(R Z5146 u78 78),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2575,Z6230,Z2575,Z2575⟩⟩,⟨⟨Z310,Z3601,Z7775,Z310⟩,⟨Z1188,Z4813,Z1188,Z1188⟩,⟨(R Z1884 u108 108),Z5290,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2778,Z6790,Z2778,Z2778⟩⟩,⟨⟨Z489,Z3845,Z489,Z489⟩,⟨Z1315,Z4930,Z1315,Z1315⟩,⟨(R u112 Z2080 112),Z5450,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2869,Z7141,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4138 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1507,(R Z5061 u78 78),Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u111 111),Z5672,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7460,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z7652,Z141⟩,⟨Z1130,Z4742,Z1130,Z1130⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5177 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,Z6430,Z2647,Z2647⟩⟩,⟨⟨Z343,Z3658,Z7791,Z343⟩,⟨Z1207,Z4838,Z1207,Z1207⟩,⟨(R Z1966 u6 6),(R Z5321 u84 84),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2810,Z6820,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z545 107),Z3882,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1346 92),Z4964,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5505,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2888,Z7229,Z2888,Z2888⟩⟩,⟨⟨(R Z930 u84 84),(R Z4176 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1527,(R (R Z5081 u78 78) u84 84),Z1527,Z1527⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5703,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3153,Z7485,Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3206,Z7537,(R u65 Z19 65)⟩,⟨Z990,(R Z4300 u84 84),Z990,Z990⟩,⟨(R u32 Z1573 32),(R Z5107 u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2512 113),Z5822,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3505,Z7673,(R Z192 u84 84)⟩,⟨Z1157,(R Z4767 u78 78),Z1157,Z1157⟩,⟨(R u107 Z1815 107),Z5211,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2720 113),Z6594,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3733,Z7825,(R u70 Z382 70)⟩,⟨(R Z1251 u96 96),Z4888,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2018,(R Z5391 u84 84),Z2018,Z2018⟩,⟨Z2839,Z6855,Z2839,Z2839⟩⟩,⟨⟨(R u45 Z634 45),(R Z4049 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1394 92),Z5008,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2224 43),Z5583,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2976 124),Z7406,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3261 u111 111),Z7564,(R u1 Z37 1)⟩,⟨Z1068,Z4540,Z1068,Z1068⟩,⟨Z1591,(R Z5129 u78 78),Z1591,Z1591⟩,⟨(R u49 Z2532 49),Z5871,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3557,Z7700,(R u70 Z285 70)⟩,⟨Z1176,(R Z4790 u84 84),Z1176,Z1176⟩,⟨Z1862,Z5252,Z1862,Z1862⟩,⟨Z2762,Z6734,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z449 65),Z3818,Z7846,(R u65 Z449 65)⟩,⟨Z1292,(R Z4914 u78 78),Z1292,Z1292⟩,⟨Z2050,Z5424,Z2050,Z2050⟩,⟨Z2856,Z6879,Z2856,Z2856⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4092,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1490,Z5040,Z1490,Z1490⟩,⟨(R u45 Z2309 45),Z5637,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7432,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨Z88,(R u124 (R u112 Z3307 112) 124),Z7604,Z88⟩,⟨Z1100,Z4718,Z1100,Z1100⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5159 u78 78),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2602 113),Z6314,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z323,Z3616,Z7779,Z323⟩,⟨Z1192,Z4822,Z1192,Z1192⟩,⟨(R Z1889 u108 108),Z5296,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2783,Z6795,Z2783,Z2783⟩⟩,⟨⟨Z505,Z3861,Z505,Z505⟩,⟨Z1325,Z4936,Z1325,Z1325⟩,⟨Z2085,Z5463,Z2085,Z2085⟩,⟨Z2874,Z7152,Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4148 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1514,(R Z5066 u78 78),Z1514,Z1514⟩,⟨(R u45 Z2336 45),Z5680,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3108 45),Z7470,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z160,Z3415,Z7656,Z160⟩,⟨Z1134,Z4747,Z1134,Z1134⟩,⟨Z1749,(R Z5188 u78 78),Z1749,Z1749⟩,⟨(R Z2653 u60 60),Z6446,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z349,Z3675,Z7795,Z349⟩,⟨Z1211,Z4845,Z1211,Z1211⟩,⟨(R u70 Z1973 70),(R Z5327 u84 84),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2817,Z6824,Z2817,Z2817⟩⟩,⟨⟨(R u107 Z554 107),Z3886,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1352,Z4972,Z1352,Z1352⟩,⟨Z2177,Z5520,Z2177,Z2177⟩,⟨Z2892,Z7239,Z2892,Z2892⟩⟩,⟨⟨Z934,(R Z4188 u78 78),Z934,Z934⟩,⟨(R u32 Z1531 32),(R (R Z5087 u78 78) u84 84),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),Z5726,(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112)⟩,⟨Z3171,Z7492,Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3210,Z7552,(R u65 Z23 65)⟩,⟨Z996,Z4420,Z996,Z996⟩,⟨(R u32 Z1577 32),(R Z5113 u78 78),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2517 113),Z5833,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3521,Z7677,(R u1 Z213 1)⟩,⟨Z1161,Z4771,Z1161,Z1161⟩,⟨(R u107 Z1828 107),Z5218,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2734,Z6614,Z2734,Z2734⟩⟩,⟨⟨Z389,Z3763,Z7833,Z389⟩,⟨Z1255,Z4899,Z1255,Z1255⟩,⟨Z2026,(R Z5399 u84 84),Z2026,Z2026⟩,⟨Z2843,Z6863,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z659 109),Z4054,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1401,Z5022,Z1401,Z1401⟩,⟨(R u107 Z2234 107),Z5594,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2985 124),Z7414,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3266,Z7573,(R u1 Z44 1)⟩,⟨Z1076,Z4626,Z1076,Z1076⟩,⟨Z1612,(R Z5134 u78 78),Z1612,Z1612⟩,⟨(R u113 Z2552 113),Z6010,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3574,Z7708,(R (R u70 Z295 70) u78 78)⟩,⟨Z1180,Z4799,Z1180,Z1180⟩,⟨Z1867,Z5266,Z1867,Z1867⟩,⟨Z2769,Z6779,Z2769,Z2769⟩⟩,⟨⟨Z472,Z3825,Z7850,Z472⟩,⟨Z1302,(R Z4920 u78 78),Z1302,Z1302⟩,⟨Z2056,Z5430,Z2056,Z2056⟩,⟨Z2861,Z7083,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z779 16),Z4108,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1496,Z5046,Z1496,Z1496⟩,⟨(R u109 Z2316 109),Z5648,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3044 107),Z7443,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,Z7612,(R u65 Z115 65)⟩,⟨Z1108,(R Z4733 u78 78),Z1108,Z1108⟩,⟨(R u32 (R u16 Z1635 16) 32),(R Z5165 u78 78),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2612 113),Z6350,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,Z3620,Z7783,Z329⟩,⟨Z1196,Z4827,Z1196,Z1196⟩,⟨(R u45 Z1905 45),Z5302,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2787,Z6801,Z2787,Z2787⟩⟩,⟨⟨Z509,Z3874,Z509,Z509⟩,⟨(R Z1330 u28 28),(R Z4951 u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u112 Z2092 112),Z5479,(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2878,Z7160,Z2878,Z2878⟩⟩,⟨⟨Z895,(R Z4160 u78 78),Z895,Z895⟩,⟨Z1518,(R Z5072 u78 78),Z1518,Z1518⟩,⟨(R u112 (R u109 Z2356 109) 112),Z5686,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨(R u109 Z3137 109),Z7477,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z165,Z3451,Z7660,Z165⟩,⟨(R u70 Z1138 70),(R (R Z4752 u78 78) u84 84),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1768,(R Z5194 u84 84),Z1768,Z1768⟩,⟨(R u124 Z2665 124),Z6478,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z353,Z3683,Z7803,Z353⟩,⟨(R u32 Z1216 32),Z4855,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1981,(R Z5350 u84 84),Z1981,Z1981⟩,⟨Z2822,Z6828,Z2822,Z2822⟩⟩,⟨⟨Z559,(R Z3979 u78 78),Z559,Z559⟩,⟨Z1371,Z4983,Z1371,Z1371⟩,⟨Z2200,Z5536,Z2200,Z2200⟩,⟨(R u113 Z2934 113),Z7260,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z957,Z4212,Z957,Z957⟩,⟨(R u32 Z1535 32),(R Z5091 u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u49 Z2491 49),Z5739,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3180,Z7503,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3234,Z7556,(R u65 Z27 65)⟩,⟨Z1005,Z4488,Z1005,Z1005⟩,⟨(R u32 Z1581 32),(R Z5118 u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2522,Z5841,Z2522,Z2522⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3536,Z7681,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1165,Z4778,Z1165,Z1165⟩,⟨Z1849,Z5234,Z1849,Z1849⟩,⟨Z2748,Z6658,Z2748,Z2748⟩⟩,⟨⟨Z398,Z3774,Z7837,Z398⟩,⟨Z1275,(R (R Z4905 u78 78) u84 84),Z1275,Z1275⟩,⟨Z2035,(R Z5413 u84 84),Z2035,Z2035⟩,⟨Z2847,Z6871,Z2847,Z2847⟩⟩,⟨⟨(R Z665 u78 78),Z4064,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5028,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z5607,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨Z2989,Z7420,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3291 124),Z7577,(R u65 Z64 65)⟩,⟨Z1090,Z4646,Z1090,Z1090⟩,⟨Z1616,(R Z5140 u78 78),Z1616,Z1616⟩,⟨(R u113 Z2556 113),Z6182,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3591,Z7769,(R (R u70 Z299 70) u78 78)⟩,⟨Z1184,Z4804,Z1184,Z1184⟩,⟨Z1875,Z5283,Z1875,Z1875⟩,⟨Z2773,Z6785,Z2773,Z2773⟩⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,⟨Z1307,Z4925,Z1307,Z1307⟩,⟨Z2065,Z5442,Z2065,Z2065⟩,⟨Z2865,Z7114,Z2865,Z2865⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4124 u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1503,(R (R Z5057 u78 78) u84 84),Z1503,Z1503⟩,⟨(R u109 Z2324 109),Z5656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7456,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,Z7627,(R u65 Z126 65)⟩,⟨(R u70 Z1124 70),Z4737,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u32 (R Z1647 u28 28) 32),(R Z5171 u78 78),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z335,Z3641,Z7787,Z335⟩,⟨Z1201,Z4832,Z1201,Z1201⟩,⟨Z1939,(R Z5313 u84 84),Z1939,Z1939⟩,⟨Z2801,Z6809,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z522 43),Z3878,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1336 92),Z4957,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5492,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,Z7197,Z2882,Z2882⟩⟩,⟨⟨Z906,(R Z4168 u78 78),Z906,Z906⟩,⟨(R u32 Z1522 32),(R (R Z5076 u78 78) u84 84),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u109 Z2361 109),Z5692,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3145 109),Z7481,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z174,Z3491,Z7665,Z174⟩,⟨Z1148,(R Z4756 u78 78),Z1148,Z1148⟩,⟨Z1779,(R Z5201 u84 84),Z1779,Z1779⟩,⟨Z2681,Z6498,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z361 16),Z3707,Z7808,(R u16 Z361 16)⟩,⟨Z1220,Z4874,Z1220,Z1220⟩,⟨Z1986,(R Z5359 u84 84),Z1986,Z1986⟩,⟨Z2830,Z6838,Z2830,Z2830⟩⟩,⟨⟨(R Z589 u28 28),Z4002,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1385 u28 28),Z4995,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2204 u108 108),Z5560,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z2952,Z7277,Z2952,Z2952⟩⟩,⟨⟨Z962,Z4240,Z962,Z962⟩,⟨Z1552,(R Z5096 u78 78),Z1552,Z1552⟩,⟨(R u49 Z2500 49),Z5749,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3186,Z7508,Z3186,Z3186⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32361 ok32361)
