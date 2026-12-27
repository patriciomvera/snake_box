import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s24640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 26941189349391) (lf 7600923336363444011038) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769540) (lf 765686707470549000) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980484331)) (node (node (lf 5167751181) (lf 136352529055768) (lf 5167751181) (lf 5167751181)) (node (lf 12282388627) (lf 7822203208151649861676) (lf 12282388627) (lf 12282388627)) (node (lf 14027448521) (lf 1062942977795899404) (lf 14027448521) (lf 14027448521)) (lf 16980582645)) (node (node (lf 3825410057) (lf 756691601501437976) (lf 3825410057) (lf 3825410057)) (node (lf 138001528610987) (lf 9298276001523035996206) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007691) (lf 1098956382994857998) (lf 1007691) (lf 1007691)) (lf 114852675792889672658419804)) (node (node (lf 1035923583082487942) (lf 927847081589604376) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35738356260921) (lf 9150593979034708475980) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852630117) (lf 1071953475719888944) (lf 7852630117) (lf 7852630117)) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122137102) (lf 9150512888952648220702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 7231952413996934955016) (lf 44535388872717) (lf 44535388872717)) (lf 17114718443)) (node (node (lf 927837191354310794) (lf 1008913530189774888) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 101163660148748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130743)) (node (node (lf 1802394) (lf 837761893560287256) (lf 1802394) (lf 1802394)) (node (lf 35738356244535) (lf 9298276005921082507318) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 8707691956389057855526) (lf 6510321741) (lf 6510321741)) (lf 115457138711704186097745982)) (node (node (lf 15637749927) (lf 1144026463994478616) (lf 15637749927) (lf 15637749927)) (node (lf 106115624272048) (lf 9372081019704308629600) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040927463) (lf 882806686598266936) (lf 16040927463) (lf 16040927463)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 9371729708147047514152) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472298815684) (lf 882780302345797640) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16040927441)) (node (node (lf 401421) (lf 1008911876090257472) (lf 401421) (lf 401421)) (node (lf 1515577) (lf 9150503889449974857772) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 1062963868517138444) (lf 1777863) (lf 1777863)) (lf 113643749955258445145505848)) (node (node (lf 6509813785) (lf 927836086473162776) (lf 6509813785) (lf 6509813785)) (node (lf 34638307647519) (lf 9371846814931498893376) (lf 34638307647519) (lf 34638307647519)) (node (lf 1040479) (lf 7231916403891613597738) (lf 1040479) (lf 1040479)) (lf 70926889590881)) (node (node (lf 102816082665643) (lf 7379454321087469649950) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412670172896167502018) (lf 8590712892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 1044942872669356092) (lf 15638257865) (lf 15638257865)) (lf 3227973))) (node (node (node (lf 900812293645844612) (lf 3473791) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477613) (lf 9371846801737359360040) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125265038) (lf 765693303332175884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9224480056519836713138)) (node (node (lf 14295408787) (lf 1144026468625399884) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719529) (lf 9150404811357684154414) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967257) (lf 7674674275065304383502) (lf 8120967257) (lf 8120967257)) (lf 16980599027)) (node (node (lf 1876141) (lf 1144009971319816216) (lf 1876141) (lf 1876141)) (node (lf 105015911309471) (lf 9372062987713613070400) (lf 105015911309471) (lf 105015911309471)) (node (lf 106994141370981130044981282) (lf 93467078787114) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765)) (node (node (lf 33538124898317) (lf 7527055295275178770462) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259986953) (lf 7674485120582419595272) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 130850474541116) (lf 16846266603) (lf 16846266603)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 61026184060967) (lf 9298023791147809767454) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769480) (lf 6789194527430081380360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906676941)) (node (node (lf 5301854223) (lf 878297595452440606) (lf 5301854223) (lf 5301854223)) (node (lf 1089973376620322962) (lf 7379517379178834346028) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15101206733) (lf 828759092217905164) (lf 15101206733) (lf 15101206733)) (lf 16980549861)) (node (node (lf 1302683) (lf 837756396002066456) (lf 1302683) (lf 1302683)) (node (lf 1126004372998013082) (lf 8264979114614571089974) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810635) (lf 792714902304587796) (lf 1810635) (lf 1810635)) (lf 114852675792886373586534460)) (node (node (lf 31339370061863) (lf 1135012667535654936) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592305) (lf 9372081008709192351820) (lf 4362592305) (lf 4362592305)) (node (lf 15638241477) (lf 8707746005082144538672) (lf 15638241477) (lf 15638241477)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221931) (lf 9371900839435329765406) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344237589254090412032012) (lf 9002839845076273135624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040911055)) (node (node (lf 122893) (lf 927848737299611694) (lf 122893) (lf 122893)) (node (lf 93694038668630720082395158) (lf 8265006130714777223212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 127550328635404) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114783927)) (node (node (lf 2080563215) (lf 927833887449874456) (lf 2080563215) (lf 2080563215)) (node (lf 35738356211759) (lf 9371810782835944980538) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 936839987327369254) (lf 8389369933) (lf 8389369933)) (lf 140204578824383)) (node (node (lf 12416589993) (lf 1008922871206674456) (lf 12416589993) (lf 12416589993)) (node (lf 12953518256) (lf 950373879711924232) (lf 12953518256) (lf 12953518256)) (node (lf 16040911047) (lf 1098979471933276216) (lf 16040911047) (lf 16040911047)) (lf 3277113))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 8264979106917989695528) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 9002947931467330224136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906709681)) (node (node (lf 663561) (lf 1144021520621748288) (lf 663561) (lf 663561)) (node (lf 31339772715033) (lf 9150512896649229615148) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 1099008059235991564) (lf 1827015) (lf 1827015)) (lf 136904835801273)) (node (node (lf 532505) (lf 1135001672419213336) (lf 532505) (lf 532505)) (node (lf 96114251527134608856891438) (lf 9298077853035035983936) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 2089183) (lf 792727001495896106) (lf 2089183) (lf 2089183)) (lf 3162371)) (node (node (lf 129205167038635) (lf 6862963501421172195358) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172895966150788) (lf 639585914816921608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241449) (lf 107760730013756) (lf 15638241449) (lf 15638241449)) (lf 3375433))) (node (node (node (lf 1138699) (lf 107213658325016) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 9371864816135868874792) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412365) (lf 792724797103849484) (lf 53331750412365) (lf 53331750412365)) (lf 68727597867093)) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 9150449847353957941294) (lf 16711688377) (lf 16711688377)) (node (lf 8120901657) (lf 882783596854083598) (lf 8120901657) (lf 8120901657)) (lf 17114816747)) (node (node (lf 56628540203047) (lf 1116992771199516696) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866527) (lf 9298077857433082495048) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 9003074050948594499626) (lf 1876163) (lf 1876163)) (lf 3195157)) (node (node (lf 59927477755949) (lf 7527091324072197799966) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874249) (lf 7674512142180183867400) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1062957272789778500) (lf 16040943819) (lf 16040943819)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 9371846796239801221150) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 7674638242969750470664) (lf 13893214411) (lf 13893214411)) (lf 15906480301)) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466517) (lf 8264961094718503436332) (lf 1466517) (lf 1466517)) (node (lf 1745107) (lf 1062946276330831884) (lf 1745107) (lf 1745107)) (lf 2023543)) (node (node (lf 10671579283) (lf 927828389891653656) (lf 10671579283) (lf 10671579283)) (node (lf 68723570860077) (lf 9298023804341949300790) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826971) (lf 81372450881556) (lf 1826971) (lf 1826971)) (lf 139105000128732)) (node (node (lf 57728185999399) (lf 954873077803057176) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362575921) (lf 9150593983432754987092) (lf 4362575921) (lf 4362575921)) (node (lf 1941733) (lf 1062946277673500720) (lf 1941733) (lf 1941733)) (lf 3309867))) (node (node (node (lf 1220741) (lf 3195253) (lf 1220741) (lf 1220741)) (node (lf 105015240155279) (lf 9298275992726942973982) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 1044909887320457224) (lf 114912724082885) (lf 114912724082885)) (lf 16040714415)) (node (node (lf 3288457225) (lf 927848738104918074) (lf 3288457225) (lf 3288457225)) (node (lf 105015777091751) (lf 7822320301741961707564) (lf 105015777091751) (lf 105015777091751)) (node (lf 778329) (lf 8590426124) (lf 778329) (lf 778329)) (lf 70926621122665)) (node (node (lf 105014031999119) (lf 1134999473395925016) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956079) (lf 9298167921729048674362) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843421) (lf 1098969576328626214) (lf 1843421) (lf 1843421)) (lf 1148553160883421374)) (node (node (lf 15637881001) (lf 1117015860944044056) (lf 15637881001) (lf 15637881001)) (node (lf 1663171) (lf 78073916186638) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1062950675720011832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277117))) (node (node (node (lf 2751668233) (lf 3416479) (lf 2751668233) (lf 2751668233)) (node (lf 1450033) (lf 9150449844055423057960) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 9003074032256896827400) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 130857723297968)) (node (node (lf 10134659219) (lf 954873085252239432) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 9371900847131911159852) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 8781397854696597929998) (lf 2023575) (lf 2023575)) (lf 9187586568371679461560)) (node (node (lf 319523) (lf 864786790262095896) (lf 319523) (lf 319523)) (node (lf 140200686117051) (lf 8265096213702441074752) (lf 140200686117051) (lf 140200686117051)) (node (lf 1013431976714764496) (lf 828755798514925610) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3252619)) (node (node (lf 1053944579064430763) (lf 7600833264370896437278) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13490512007) (lf 74770817318920) (lf 13490512007) (lf 13490512007)) (node (lf 15638012073) (lf 1098992666072973372) (lf 15638012073) (lf 15638012073)) (lf 3490121))) (node (node (node (lf 10403045515) (lf 105557411520536) (lf 10403045515) (lf 10403045515)) (node (lf 12953460905) (lf 9298167911833444024360) (lf 12953460905) (lf 12953460905)) (node (lf 6510223439) (lf 792726996127137804) (lf 6510223439) (lf 6510223439)) (lf 13724936103172250566740)) (node (node (lf 3691241495) (lf 1135023667417153620) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 8265060175009817395246) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 1071934784022216718) (lf 15101272265) (lf 15101272265)) (lf 9372081034555501134010)) (node (node (lf 88859811120685952352403462) (lf 900822184887795736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551768223) (lf 9298167929425630068808) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990891) (lf 7010591507102250238000) (lf 1990891) (lf 1990891)) (lf 3408153)) (node (node (lf 11879686315) (lf 7379535385880762466334) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485861384) (lf 6789149491433807593480) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9224444023324234301610) (lf 1098992666878574672) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 9150503881753393463326) (lf 34637770711055) (lf 34637770711055)) (node (lf 8634004080183119200394) (lf 792708309798223880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826438094895)) (node (node (lf 113811198828687) (lf 1116999920575774750) (lf 113811198828687) (lf 113811198828687)) (node (lf 2007225) (lf 7527109346167288709164) (lf 2007225) (lf 2007225)) (node (lf 1744981) (lf 101159096745996) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 12550627467) (lf 1134993975837704216) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656265465914) (lf 9371900852629469298742) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1663131) (lf 792724797909237798) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 57727649128457) (lf 1144024264971190296) (lf 57727649128457) (lf 57727649128457)) (node (lf 8657575993) (lf 9372062998708729348180) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 855781794325708850) (lf 1892455) (lf 1892455)) (lf 3162419))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 105015105904783) (lf 7084333443002902364200) (lf 105015105904783) (lf 105015105904783)) (node (lf 990906280989769924) (lf 74775381114888) (lf 990906280989769924) (lf 990906280989769924)) (lf 9372022478413690945710)) (node (node (lf 5436219407) (lf 918841539252813888) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651925142) (lf 9371846803936382615596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 1062957271447273484) (lf 974871) (lf 974871)) (lf 113643749955258445950943320)) (node (node (lf 999903581552427150) (lf 837764092583575576) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705591) (lf 7600959383852160712768) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810637) (lf 1062940780115361830) (lf 1810637) (lf 1810637)) (lf 70927023841345)) (node (node (lf 32438747504683) (lf 1144050653250650136) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115941660810297348) (lf 122607358705712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004648) (lf 1062953972912341052) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522881))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719401) (lf 7600959370658021179432) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 792711602964119564) (lf 131405532717199) (lf 131405532717199)) (lf 1990771)) (node (node (lf 10182981044251920580612) (lf 1144024269602144328) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289750265880) (lf 9298276000423524368428) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 5973385289) (lf 7010555459613533536270) (lf 5973385289) (lf 5973385289)) (lf 8523849851)) (node (node (lf 15369347241) (lf 954858784151683096) (lf 15369347241) (lf 15369347241)) (node (lf 106115691307167) (lf 9150593972437638709312) (lf 106115691307167) (lf 106115691307167)) (node (lf 123709958062288) (lf 1044928579018129450) (lf 123709958062288) (lf 123709958062288)) (lf 3547567)) (node (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 6272532570977943535624) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1099005860212703292) (lf 7449976939) (lf 7449976939)) (lf 3490125))) (node (node (node (lf 13624500363) (lf 112163272884248) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 9372080988917983051816) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510223433) (lf 855777391849848844) (lf 6510223433) (lf 6510223433)) (lf 139104664576213)) (node (node (lf 12282224791) (lf 1144037463741677664) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487963) (lf 8265096203806836424750) (lf 33539064487963) (lf 33539064487963)) (node (lf 778333) (lf 7674728318260832927758) (lf 778333) (lf 778333)) (lf 70926889558077)) (node (node (lf 127005875364007) (lf 1116994970222805016) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588751483038) (lf 8265069198701746569292) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1876069) (lf 882802288551755824) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 129754184655018) (lf 9297996769550045495326) (lf 129754184655018) (lf 129754184655018)) (node (lf 119310502109321) (lf 8560036922513145774088) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944845590604) (lf 1099008060041363564) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440987))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 61026184060971) (lf 7822284265248361283614) (lf 61026184060971) (lf 61026184060971)) (node (lf 7969930299079227113608) (lf 7010528434717234380808) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726093)) (node (node (lf 9887797121270128132100) (lf 138551552344088) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 8264925065921484406828) (lf 16308953267) (lf 16308953267)) (node (lf 15101206735) (lf 1098971775351734284) (lf 15101206735) (lf 15101206735)) (lf 16712114405)) (node (node (lf 84628054252196339615170568) (lf 774706000279355416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855786745484361882) (lf 9372062977818008420398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608356753915930) (lf 747678906030800916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 114852675792889672658419772)) (node (node (lf 1035927981128999046) (lf 954868679756480536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362592317) (lf 9298167931624653324364) (lf 4362592317) (lf 4362592317)) (node (lf 7315693637) (lf 1098975073886765104) (lf 7315693637) (lf 7315693637)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510375) (lf 9298086841542593069086) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 7674674271766769500168) (lf 59928820162573) (lf 59928820162573)) (lf 16040943823)) (node (node (lf 927837191354310790) (lf 1008913530458210348) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34638441930803) (lf 7527136367765052981292) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974708232082422267924) (lf 104457765879820) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114783987)) (node (node (lf 14765211796) (lf 864783491727163416) (lf 14765211796) (lf 14765211796)) (node (lf 35738356244527) (lf 9372080996614564446262) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389402717) (lf 9002839861568947552294) (lf 8389402717) (lf 8389402717)) (lf 115457138711701987074490430)) (node (node (lf 97318121824393) (lf 954876376337989656) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624272048) (lf 9372081032898448162936) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577798375) (lf 936849882932019256) (lf 16577798375) (lf 16577798375)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 7084369471799921393704) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 8560226073697495678984) (lf 1695823) (lf 1695823)) (lf 16040927409)) (node (node (lf 663565) (lf 1008913531800387648) (lf 663565) (lf 663565)) (node (lf 35737953558569) (lf 9298077842039919706156) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023641) (lf 114357799878668) (lf 2023641) (lf 2023641)) (lf 113643749955257345633878072)) (node (node (lf 532511) (lf 954857684640038936) (lf 532511) (lf 532511)) (node (lf 69823216672815) (lf 7600977398250670227520) (lf 69823216672815) (lf 69823216672815)) (node (lf 778271) (lf 7674638261661448142890) (lf 778271) (lf 778271)) (lf 70926889590849)) (node (node (lf 96218878664843) (lf 8264898036627138740254) (lf 96218878664843) (lf 96218878664843)) (node (lf 7822338331541218279556) (lf 14966325308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257833) (lf 1062957271447273532) (lf 15638257833) (lf 15638257833)) (lf 3260741))) (node (node (node (lf 900812293645844612) (lf 3506559) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477609) (lf 8265060171711282511912) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 792714901499052044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007157)) (node (node (lf 1220741) (lf 954876383787122766) (lf 1220741) (lf 1220741)) (node (lf 136902151184567) (lf 8264979110216524578862) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288921) (lf 8707691943194918322190) (lf 6510288921) (lf 6510288921)) (lf 16980599019)) (node (node (lf 1876101) (lf 864791188308672536) (lf 1876101) (lf 1876101)) (node (lf 140200551866551) (lf 9372081002112122585152) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892581) (lf 8707718980185845383210) (lf 1892581) (lf 1892581)) (lf 3244301)) (node (node (lf 59927477723179) (lf 8264925058224903012382) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874309) (lf 8781289765007005958152) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 134149009473596) (lf 15906726091) (lf 15906726091)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 61027123601455) (lf 9371810767442782191646) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443753096) (lf 792708305234821128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906676909)) (node (node (lf 5301985295) (lf 878301993499017246) (lf 5301985295) (lf 5301985295)) (node (lf 1515699) (lf 7527091331768779194412) (lf 1515699) (lf 1515699)) (node (lf 15101206729) (lf 96761050169356) (lf 15101206729) (lf 15101206729)) (lf 16980549845)) (node (node (lf 1269907) (lf 864777994168942616) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 9371783759039157452854) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 8707655917696434176020) (lf 2056413) (lf 2056413)) (lf 139104664527069)) (node (node (lf 26940786663433) (lf 1144019866924613656) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862583857) (lf 9150593980134220103758) (lf 70922862583857) (lf 70922862583857)) (node (lf 1908965) (lf 882802292578353200) (lf 1908965) (lf 1908965)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 105015240155303) (lf 9150593953745941037086) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827885064449117683724) (lf 828737106817253384) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040911023)) (node (node (lf 3288457229) (lf 1008913530592428078) (lf 3288457229) (lf 3288457229)) (node (lf 93696104730989123407855654) (lf 9150449846254446313516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 129749620326412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577781943)) (node (node (lf 4228112399) (lf 954855485616750616) (lf 4228112399) (lf 4228112399)) (node (lf 35738356211743) (lf 8265060181606887161914) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 1044926379994873894) (lf 15101305045) (lf 15101305045)) (lf 1148555360443678942)) (node (node (lf 11879653513) (lf 1117009263874179096) (lf 11879653513) (lf 11879653513)) (node (lf 565315) (lf 1004417075240370184) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 101163660181560) (lf 16040911015) (lf 16040911015)) (lf 3178813))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 8781442908838841073806) (lf 7379562412976084877352) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100948774286038799349235726) (lf 936823497874341896) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906513073)) (node (node (lf 5436219401) (lf 918844280247222307) (lf 5436219401) (lf 5436219401)) (node (lf 66524279136297) (lf 9371873825534146887724) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023647) (lf 129750962896908) (lf 2023647) (lf 2023647)) (lf 1121531563521933528)) (node (node (lf 794649) (lf 1144008871808172056) (lf 794649) (lf 794649)) (node (lf 106115691405495) (lf 9371864829330008408128) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826975) (lf 801734200750653482) (lf 1826975) (lf 1826975)) (lf 3187075)) (node (node (lf 102816082649227) (lf 7084324430306089467934) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302198343) (lf 747672307484426248) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899561) (lf 1044949469739221052) (lf 136904835899561) (lf 136904835899561)) (lf 3408201))) (node (node (node (lf 1006739467) (lf 107213926793240) (lf 1006739467) (lf 1006739467)) (node (lf 12953460911) (lf 9150539916047970631720) (lf 12953460911) (lf 12953460911)) (node (lf 5436465229) (lf 828753594659684364) (lf 5436465229) (lf 5436465229)) (lf 13724936103172250681444)) (node (node (lf 3691192343) (lf 1144027568137027662) (lf 3691192343) (lf 3691192343)) (node (lf 16711622825) (lf 9298023799943902789678) (lf 16711622825) (lf 16711622825)) (node (lf 15101272277) (lf 936826793187835918) (lf 15101272277) (lf 15101272277)) (lf 17114816699)) (node (node (lf 88859811120685952419553314) (lf 1135007169977434136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015642808479) (lf 9371864833728054919240) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925351) (lf 1062942979138617386) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 59926672416781) (lf 8264961087021922041886) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 8707529810309797806088) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 1098986069808808004) (lf 16040943787) (lf 16040943787)) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 7600977379558972555294) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 8560081958509419560968) (lf 15772262603) (lf 15772262603)) (lf 130307497500845)) (node (node (lf 96217938911367) (lf 927848736225869854) (lf 96217938911367) (lf 96217938911367)) (node (lf 2007219) (lf 9150404810258172526636) (lf 2007219) (lf 2007219)) (node (lf 1728707) (lf 1098975073886666764) (lf 1728707) (lf 1728707)) (lf 8523817079)) (node (node (lf 10671579275) (lf 954849988058529816) (lf 10671579275) (lf 10671579275)) (node (lf 68723839311917) (lf 9371810780636921724982) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056403) (lf 1062930884510711828) (lf 2056403) (lf 2056403)) (lf 139105000063196)) (node (node (lf 57727112241161) (lf 1008916274136809496) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575997) (lf 9298167936022699835476) (lf 8657575997) (lf 8657575997)) (node (lf 16443547845) (lf 1098975074692530224) (lf 16443547845) (lf 16443547845)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3228021) (lf 13221666949) (lf 13221666949)) (node (lf 105015105904807) (lf 9372080983420424912926) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510062301381) (lf 1062924286098374664) (lf 121510062301381) (lf 121510062301381)) (lf 140203773485231)) (node (node (lf 5435940873) (lf 1008913531397734458) (lf 5435940873) (lf 5435940873)) (node (lf 105015642841255) (lf 8265042159511796252716) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 1062953972912341004) (lf 974937) (lf 974937)) (lf 70926621122617)) (node (node (lf 999886538786652302) (lf 1144006672784883736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956063) (lf 9371954898024021098554) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 91268055531558) (lf 16980353237) (lf 16980353237)) (lf 9408965512754617893054)) (node (node (lf 15637749897) (lf 1135030259721961496) (lf 15637749897) (lf 15637749897)) (node (lf 1613893) (lf 116008409890836) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1098979472739041336) (lf 1908841) (lf 1908841)) (lf 3244351))) (node (node (node (lf 4899151881) (lf 3441021) (lf 4899151881) (lf 4899151881)) (node (lf 35737416622125) (lf 9298023796645367906344) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858300559) (lf 1062924287440945160) (lf 114912858300559) (lf 114912858300559)) (lf 130857723101360)) (node (node (lf 7748434236364146507923) (lf 1008916280780783688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 9150593961442522431532) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002143725928598) (lf 765690006005432334) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1121531562716496056)) (node (node (lf 352291) (lf 900815587817930776) (lf 352291) (lf 352291)) (node (lf 106115691372719) (lf 9150539929242110165056) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976714764496) (lf 855777391849996330) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260675)) (node (node (lf 1053937981860438154) (lf 7822194193255813709854) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15503843527) (lf 936823494652559368) (lf 15503843527) (lf 15503843527)) (node (lf 136904835670185) (lf 114357799878716) (lf 136904835670185) (lf 136904835670185)) (lf 3375437))) (node (node (node (lf 11476787339) (lf 105557613084696) (lf 11476787339) (lf 11476787339)) (node (lf 864788446912544936) (lf 9371954888128416448552) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53331750395977) (lf 801734195516096524) (lf 53331750395977) (lf 53331750395977)) (lf 139104933028083)) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399027) (lf 9150503890549486485550) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711950553) (lf 78073915998222) (lf 16711950553) (lf 16711950553)) (lf 2072701)) (node (node (lf 100617059377319) (lf 918836583665713176) (lf 100617059377319) (lf 100617059377319)) (node (lf 7084410014100092207262) (lf 9371954905720602493000) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1925315) (lf 8560118009296671146032) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 130304007577771) (lf 7527109338470707314718) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013061) (lf 747672308961034248) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941613) (lf 9003074085033454960744) (lf 1941613) (lf 1941613)) (lf 3490135)))) (node (node (node (node (lf 873778601320824964) (lf 3342697) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 61027123585063) (lf 9298077834343338311710) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 6789203534629336137736) (lf 1679437) (lf 1679437)) (lf 13503584176538450182222)) (node (node (lf 783713206178758790) (lf 1135014319085289502) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16443187349) (lf 8264979109117012951084) (lf 16443187349) (lf 16443187349)) (node (lf 64327135043605) (lf 882806686598234124) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803)) (node (node (lf 1261716) (lf 1144001175226662936) (lf 1261716) (lf 1261716)) (node (lf 1423205656064114732) (lf 9150593966940080570422) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056347) (lf 8560081975002093977638) (lf 2056347) (lf 2056347)) (lf 70927023726655)) (node (node (lf 57728185999369) (lf 954875276826345496) (lf 57728185999369) (lf 57728185999369)) (node (lf 8657575985) (lf 9372081013107238862932) (lf 8657575985) (lf 8657575985)) (node (lf 7449944167) (lf 8707800049377184710706) (lf 7449944167) (lf 7449944167)) (lf 3195187))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746027) (lf 8264925063722461151272) (lf 131404458746027) (lf 131404458746027)) (node (lf 1062963875027697860) (lf 7674701293364533772296) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16040960233)) (node (node (lf 106505) (lf 927848738507571264) (lf 106505) (lf 106505)) (node (lf 9076626847213796245654) (lf 7600977387255553949740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 1098986069003108364) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 113643749955258445950943288)) (node (node (lf 8191210140077751713934) (lf 864785690750451736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576082975) (lf 8265042170506912530496) (lf 34638576082975) (lf 34638576082975)) (node (lf 2072797) (lf 1098969577134391334) (lf 2072797) (lf 2072797)) (lf 70927023808609)) (node (node (lf 90067113590792198824411146) (lf 1144052852273938456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115943859833552900) (lf 116010825809976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282128667113555558440) (lf 1071961172301299772) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477615) (lf 7822320299542938452008) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125297862) (lf 828740400519954444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852679219)) (node (node (lf 1243039678052057092) (lf 1008918479804039244) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 9372062976718496792620) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 792711608333107214) (lf 8120901717) (lf 8120901717)) (lf 8389615675)) (node (node (lf 1384581) (lf 1008901980485435416) (lf 1384581) (lf 1384581)) (node (lf 140200686117039) (lf 9298167925027583557696) (lf 140200686117039) (lf 140200686117039)) (node (lf 942183) (lf 1062942977796046890) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 33538393350187) (lf 9371720695450234617886) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259987013) (lf 6493893499862860808200) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 127551939608636) (lf 7315742763) (lf 7315742763)) (lf 3359055))) (node (node (node (lf 909820593553129611) (lf 113262784528408) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11289920813158002606098) (lf 7379481350381815316524) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858317001) (lf 882798990016725004) (lf 114912858317001) (lf 114912858317001)) (lf 16980549875)) (node (node (lf 12282159239) (lf 1135043458626453624) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 9150593962542034059310) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 8781532962685419290638) (lf 761931) (lf 761931)) (lf 70926889492541)) (node (node (lf 127005338427527) (lf 1135009369000722456) (lf 127005338427527) (lf 127005338427527)) (node (lf 9371810785588483047582) (lf 9150512914241415659596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 936845484885508144) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 747672313524437000) (lf 128106595131529) (lf 128106595131529)) (lf 13429788191944845590572) (lf 3490139))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 34637904994343) (lf 8265006123018195828766) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560226109437932765320) (lf 7674611221371986198536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726061)) (node (node (lf 1171471) (lf 139651063988248) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 9150368781461153497132) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 93467078639628) (lf 123709085556937) (lf 123709085556937)) (lf 16712114389)) (node (node (lf 1269787) (lf 783713199668314136) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 9372080992216517935150) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827037) (lf 6494019607249497178132) (lf 1827037) (lf 1827037)) (lf 114852675792889672658288700)) (node (node (lf 1035927981531652230) (lf 1008911876090232856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 70922862583869) (lf 9371954907919625748556) (lf 70922862583869) (lf 70922862583869)) (node (lf 7852564549) (lf 96765613670448) (lf 7852564549) (lf 7852564549)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 105015240155307) (lf 8265096195010743402526) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928551661581) (lf 8560117987306438590472) (lf 59928551661581) (lf 59928551661581)) (lf 16040943791)) (node (node (lf 7600842271574514024582) (lf 1116999921515298860) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339772796967) (lf 7600923344060025405484) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 107756703416332) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 1802388) (lf 900812289282998296) (lf 1802388) (lf 1802388)) (node (lf 35738356244511) (lf 8265006138411358617658) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 855775192826740774) (lf 6241820749) (lf 6241820749)) (lf 115457101795695841518534718)) (node (node (lf 128104984289447) (lf 1008919572671741976) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953567416) (lf 116007604027400) (lf 12953567416) (lf 12953567416)) (node (lf 15638257863) (lf 1044936275599523896) (lf 15638257863) (lf 15638257863)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 8264961092519480180776) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 8707800026287440527368) (lf 61028331806735) (lf 61028331806735)) (lf 16040730801)) (node (node (lf 5436219405) (lf 1116999922857476160) (lf 5436219405) (lf 5436219405)) (node (lf 35737953558553) (lf 9371864818334892130348) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 1062977062656868364) (lf 1777815) (lf 1777815)) (lf 136905641238745)) (node (node (lf 794655) (lf 1008900880973791256) (lf 794655) (lf 794655)) (node (lf 69823216672799) (lf 8265060184905422045248) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 8707655929791062081578) (lf 1843423) (lf 1843423)) (lf 70926889394241)) (node (node (lf 129204361732267) (lf 9150341752166807830558) (lf 129204361732267) (lf 129204361732267)) (node (lf 8412634141899923931268) (lf 104462195253310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016101) (lf 1071964470836232252) (lf 16712016101) (lf 16712016101)) (lf 3293509))) (node (node (node (lf 109962438189190) (lf 3539327) (lf 109962438189190) (lf 109962438189190)) (node (lf 11879702701) (lf 9150503887250951602216) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 81367887151116) (lf 1712209) (lf 1712209)) (lf 68727597867123)) (node (node (lf 1745045) (lf 1008919579315667022) (lf 1745045) (lf 1745045)) (node (lf 136901614297257) (lf 7600923345159537033262) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901705) (lf 8781478919489890746382) (lf 8120901705) (lf 8120901705)) (lf 16980598971)) (node (node (lf 125355869667460) (lf 954863182198259736) (lf 125355869667460) (lf 125355869667460)) (node (lf 105015911243935) (lf 8265060189303468556360) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925349) (lf 855777396279197738) (lf 1925349) (lf 1925349)) (lf 3293453)) (node (node (lf 59926403964941) (lf 6863008537417445982238) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 6789068426640514777096) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 936856483223175236) (lf 15906726059) (lf 15906726059)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1597573) (lf 1597573)) (node (lf 61026184060943) (lf 8265042151815214858270) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 7010555456314998652936) (lf 1663051) (lf 1663051)) (lf 16980484301)) (node (node (lf 43433863667727) (lf 878304192522305566) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416606357) (lf 7600878308063751618604) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229322191048) (lf 882802288551657484) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16443547861)) (node (node (lf 1269899) (lf 900806791724777496) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 8265006136212335362102) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810587) (lf 882786895388966932) (lf 1810587) (lf 1810587)) (lf 1139548161054703836)) (node (node (lf 57727649128487) (lf 918844280247222296) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575929) (lf 9371954909019137376334) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 8707800048277673082928) (lf 16443613413) (lf 16443613413)) (lf 3195179))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 97318524477583) (lf 9298167906335885885470) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 882780298319200264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718415)) (node (node (lf 5435940877) (lf 927848737836482614) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407855638) (lf 9298023798844391161900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 130849266171916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2039929)) (node (node (lf 86441664369572064459407374) (lf 1008898681950502936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 8265069188806141919290) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1062940778772791334) (lf 15101305037) (lf 15101305037)) (lf 1148555360443547838)) (node (node (lf 15637815465) (lf 1135023662652096536) (lf 15637815465) (lf 15637815465)) (node (lf 1614019) (lf 74775381303304) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 855785092860592184) (lf 16577781927) (lf 16577781927)) (lf 3195197))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959783715651726) (lf 7527136365566029725736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 9003056017858387312648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15638077617)) (node (node (lf 663601) (lf 918844288233209928) (lf 663601) (lf 663601)) (node (lf 66524279136281) (lf 8265096202707324796972) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023623) (lf 134149009473548) (lf 2023623) (lf 2023623)) (lf 1121531563521933496)) (node (node (lf 6510092313) (lf 819750793317302296) (lf 6510092313) (lf 6510092313)) (node (lf 106115691405487) (lf 8265069192104676802624) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 828755793951522858) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 129205167055019) (lf 7379472335485979164702) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893181639) (lf 792708304429219848) (lf 13893181639) (lf 13893181639)) (node (lf 16712016073) (lf 1062963868517138492) (lf 16712016073) (lf 16712016073)) (lf 3424585))) (node (node (node (lf 2885787659) (lf 107214061027352) (lf 2885787659) (lf 2885787659)) (node (lf 11879686313) (lf 9298113868637915480104) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412361) (lf 91263491948556) (lf 53331750412361) (lf 53331750412361)) (lf 13724918087124272316500)) (node (node (lf 2080563219) (lf 1008922877850550356) (lf 2080563219) (lf 2080563219)) (node (lf 136902151184553) (lf 9371810776238875213870) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564368585) (lf 1044913185855340558) (lf 14564368585) (lf 14564368585)) (lf 16846315707)) (node (node (lf 88859811084653856798556166) (lf 1144014369366392856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 8265069196502723313736) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990887) (lf 801737494722134064) (lf 1990887) (lf 1990887)) (lf 3293461)) (node (node (lf 59927477723149) (lf 9371765731446508404766) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135164195684672269221896) (lf 6272640657369000624136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 1044949471350030416) (lf 16846250155) (lf 16846250155)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 61027123585067) (lf 7822338308443889827870) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758980235) (lf 8707655911099364409352) (lf 13758980235) (lf 13758980235)) (lf 9298226494919463764140)) (node (node (lf 113810124955783) (lf 954870333990141982) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443138197) (lf 9297978762848117375020) (lf 16443138197) (lf 16443138197)) (node (lf 1990867) (lf 96765613572108) (lf 1990867) (lf 1990867)) (lf 8121147447)) (node (node (lf 12550660251) (lf 1008893184392282136) (lf 12550660251) (lf 12550660251)) (node (lf 1423172670715281452) (lf 8265060179407863906358) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728667) (lf 765703200144965670) (lf 1728667) (lf 1728667)) (lf 1139548161054703836)) (node (node (lf 31339370061833) (lf 1117002666804314136) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362543153) (lf 9371954912317672259668) (lf 4362543153) (lf 4362543153)) (node (lf 2007269) (lf 936846584397135922) (lf 2007269) (lf 2007269)) (lf 3457325))) (node (node (node (lf 1613957) (lf 3277173) (lf 1613957) (lf 1613957)) (node (lf 96218744414351) (lf 7527046293573482151976) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 1071931485487333384) (lf 130306155323589) (lf 130306155323589)) (lf 140203773452463)) (node (node (lf 401423) (lf 1116999922454822970) (lf 401423) (lf 401423)) (node (lf 7010591510958326464662) (lf 9150485875051465343020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974919) (lf 936856480001851404) (lf 974919) (lf 974919)) (lf 66528306077753)) (node (node (lf 999903581552459926) (lf 783720896249823256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576148527) (lf 9372062984415078187066) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810645) (lf 8707718977986822127654) (lf 1810645) (lf 1810645)) (lf 70927023841401)) (node (node (lf 8560118009301034123400) (lf 1144037459110920216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734412161093) (lf 116010288382000) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 882809985133166652) (lf 66527500509225) (lf 66527500509225)) (lf 3350935))) (node (node (node (lf 4899282953) (lf 3473789) (lf 4899282953) (lf 4899282953)) (node (lf 3288719405) (lf 9371810772940340330536) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 1071931486695702536) (lf 114912858267791) (lf 114912858267791)) (lf 130857454665904)) (node (node (lf 1220629) (lf 1117002671837872200) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 9298167914032467279916) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777753) (lf 9002776797980024717326) (lf 1777753) (lf 1777753)) (lf 1121530463204868280)) (node (node (lf 417827) (lf 918829986595848216) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 9298113881832055013440) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095064) (lf 882798990016872490) (lf 123709958095064) (lf 123709958095064)) (lf 3285391)) (node (node (lf 1053944578930204810) (lf 8264916051025648255006) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13893165191) (lf 74775380721672) (lf 13893165191) (lf 13893165191)) (node (lf 9150634525732254580904) (lf 1062977062656868412) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391821))) (node (node (node (lf 13624270987) (lf 107215269134360) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9298275998224501112872) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 828755793682972684) (lf 5436448841) (lf 5436448841)) (lf 136905641320661)) (node (node (lf 12282159251) (lf 1117015865977405536) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399019) (lf 9298077843139431333934) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 8781505941087655018510) (lf 16711885001) (lf 16711885001)) (lf 70926889607229)) (node (node (lf 127005338443943) (lf 954865381221548056) (lf 127005338443943) (lf 127005338443943)) (node (lf 9371810785588751548590) (lf 9298276015816687157320) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1990851) (lf 8707691961886615994416) (lf 1990851) (lf 1990851)) (lf 3490073)) (node (node (lf 15906218155) (lf 7822257243650597011486) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 7010510420318724866056) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 1062977063999078504) (lf 68726792478797) (lf 68726792478797)) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 9371864810638310735902) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 7674647250169005228040) (lf 59928551710789) (lf 59928551710789)) (lf 13503584176538450182190)) (node (node (lf 927828394254614662) (lf 1144021518340046878) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 2007189) (lf 9150422824656682041388) (lf 2007189) (lf 2007189)) (node (lf 102762974726248130400632900) (lf 1044936275599491084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114800375)) (node (node (lf 14765211796) (lf 774711497837576216) (lf 14765211796) (lf 14765211796)) (node (lf 1423205656265465900) (lf 9298167919530025418806) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 9224371956932425629850) (lf 828753594928267302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 115457138711704186634747998)) (node (node (lf 11879653543) (lf 1008918473160097816) (lf 11879653543) (lf 11879653543)) (node (lf 96718788228421268288241712) (lf 9298276029010826690656) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274535) (lf 1062947377185128498) (lf 7047274535) (lf 7047274535)) (lf 3227955))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 9150368779262130241576) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472298815690) (lf 7674728314962298044424) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16040960209)) (node (node (lf 3288440841) (lf 954870336271843392) (lf 3288440841) (lf 3288440841)) (node (lf 9076653869361651826838) (lf 7822338316140471222316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 107760730013708) (lf 1777875) (lf 1777875)) (lf 113643749955258445950812216)) (node (node (lf 253977) (lf 900814488306286616) (lf 253977) (lf 253977)) (node (lf 69823216705583) (lf 9150485886046581620800) (lf 69823216705583) (lf 69823216705583)) (node (lf 794719) (lf 6567833617236861780010) (lf 794719) (lf 794719)) (lf 70927023808577)) (node (node (lf 90068884478223274941366282) (lf 6346436652957855711262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907840344261) (lf 8590614588) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751456828358694338600) (lf 104462195081276) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821))) (node (node (node (lf 92368171745412) (lf 3408255) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416605737) (lf 8265042157312772997160) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191291231262545068174) (lf 78069352218636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846332147)) (node (node (lf 1243039678253408260) (lf 1117004870861127756) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639145) (lf 9372080991117006307372) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 8781451897892126474254) (lf 5973385241) (lf 5973385241)) (lf 8523833403)) (node (node (lf 1876137) (lf 1116988373152940056) (lf 1876137) (lf 1876137)) (node (lf 140200686117023) (lf 9371954901322555981888) (lf 140200686117023) (lf 140200686117023)) (node (lf 942187) (lf 1071950177185005610) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 26941055131661) (lf 7084333437505344225310) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 639585917903945736) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 1099008059235991612) (lf 7449960491) (lf 7449960491)) (lf 3408207))) (node (node (node (lf 5167489035) (lf 116561319460888) (lf 5167489035) (lf 5167489035)) (node (lf 11289920815357025861650) (lf 7527055302971760164908) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573325) (lf 936842186350477324) (lf 123709085573325) (lf 123709085573325)) (lf 16443662549)) (node (node (lf 3825410069) (lf 1144050657881211000) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276715) (lf 9298167915131978907694) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 8560226076996030562318) (lf 1007709) (lf 1007709)) (lf 70926889361469)) (node (node (lf 819750800968704134) (lf 900825483422728216) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 9371806279240076607646) (lf 8265096220299510841420) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7852597349) (lf 1044931877553012784) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 26941189349415) (lf 7379562407478526738462) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 6494019600652427411464) (lf 119311039013001) (lf 119311039013001)) (lf 13429720636300764741676) (lf 3318163))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 9150449838557864919070) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 6567833598545164107784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16980484325)) (node (node (lf 3154370575) (lf 878296495940796446) (lf 3154370575) (lf 3154370575)) (node (lf 16308986035) (lf 9297942734051098345516) (lf 16308986035) (lf 16308986035)) (node (lf 14027432137) (lf 801737494051029004) (lf 14027432137) (lf 14027432137)) (lf 139104664461525)) (node (node (lf 3959676955) (lf 819741997224149016) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078618) (lf 7084387493895012302902) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810643) (lf 765693304540315668) (lf 1810643) (lf 1810643)) (lf 114852675792889672121417788)) (node (node (lf 1384489) (lf 1116998268757737496) (lf 1384489) (lf 1384489)) (node (lf 4362592313) (lf 9298276018015710412876) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 7674728336952530599984) (lf 15906709733) (lf 15906709733)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 97318524510351) (lf 9150539910550412492830) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 8707691939896383438856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718439)) (node (node (lf 1006739465) (lf 1135014320024813612) (lf 1006739465) (lf 1006739465)) (node (lf 34638441930791) (lf 7822284272944942678060) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 114354578489356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783975)) (node (node (lf 1302559) (lf 918826688060915736) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 9150449853951027707962) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 882796790993616934) (lf 8389369941) (lf 8389369941)) (lf 140204578889919)) (node (node (lf 101716168335497) (lf 1135020364117164056) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953567408) (lf 122604673794056) (lf 12953567408) (lf 12953567408)) (node (lf 15638257831) (lf 1062950674377441336) (lf 15638257831) (lf 15638257831)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 9150404808059149271080) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556239) (lf 8781587002582412951560) (lf 61028197556239) (lf 61028197556239)) (lf 15906709713)) (node (node (lf 401417) (lf 1135014321366990912) (lf 401417) (lf 401417)) (node (lf 66524816023607) (lf 8265069181109560524844) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 127551939608588) (lf 2023635) (lf 2023635)) (lf 136905641238713)) (node (node (lf 6510092319) (lf 1116987273641295896) (lf 6510092319) (lf 6510092319)) (node (lf 69823216607263) (lf 9150503900445091135552) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 9002803834970951778346) (lf 1827023) (lf 1827023)) (lf 70926620958785)) (node (node (lf 102815948431499) (lf 6715389548831227346974) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670170696942895236) (lf 122609506189392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 1098986069003108412) (lf 15638241481) (lf 15638241481)) (lf 3342661))) (node (node (node (lf 109962438189188) (lf 107212987154456) (lf 109962438189188) (lf 109962438189188)) (node (lf 106114751783081) (lf 9298077839840896450600) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535523156041) (lf 1062930883167813644) (lf 44535523156041) (lf 44535523156041)) (lf 66528306159701)) (node (node (lf 14295408773) (lf 1117005970372755534) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 8265006131814288850990) (lf 12953526441) (lf 12953526441)) (node (lf 5973286937) (lf 828740405352136718) (lf 5973286937) (lf 5973286937)) (lf 17114816755)) (node (node (lf 30239724216359) (lf 1008906378532012056) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866543) (lf 9150503904843137646664) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990885) (lf 8707908131370195288106) (lf 1990885) (lf 1990885)) (lf 3178773)) (node (node (lf 33538393350157) (lf 7084369466302363254814) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259970569) (lf 666607515668217864) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 1044942874280263748) (lf 16846282987) (lf 16846282987)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 34637770743847) (lf 9150485867354883948574) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 7231916385199915925512) (lf 5302231115) (lf 5302231115)) (lf 16980484269)) (node (node (lf 96217938911371) (lf 878307491057238046) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443187379) (lf 7822239236948668891180) (lf 16443187379) (lf 16443187379)) (node (lf 696403) (lf 936845484885409804) (lf 696403) (lf 696403)) (lf 9298276040563618513108)) (node (node (lf 1532059) (lf 918821190502694936) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 9150449851752004452406) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056415) (lf 1062930883168141332) (lf 2056415) (lf 2056415)) (lf 139105000128748)) (node (node (lf 31338833174537) (lf 927851479636181016) (lf 31338833174537) (lf 31338833174537)) (node (lf 70922862567481) (lf 9298276019115222040654) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676933) (lf 9003074054247129382960) (lf 15906676933) (lf 15906676933)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 9371954882630858309662) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 936823494652952584) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718383)) (node (node (lf 122889) (lf 1008913531129298998) (lf 122889) (lf 122889)) (node (lf 93696104730989123407757334) (lf 7527172396562072010796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 134148203708428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70926621139049)) (node (node (lf 105014032031887) (lf 1116985074618007576) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 9150593969139103825978) (lf 35738356146207) (lf 35738356146207)) (node (lf 16980386013) (lf 1071947978161750054) (lf 16980386013) (lf 16980386013)) (lf 1148555359906676926)) (node (node (lf 12416524425) (lf 1144030862041055256) (lf 12416524425) (lf 12416524425)) (node (lf 1630403) (lf 116007604584456) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 882806690624864312) (lf 15503777959) (lf 15503777959)) (lf 3244349))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 8265006128515753967656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 1044909888931430408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 130857723298000)) (node (node (lf 3422724115) (lf 927851487487967304) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 9150539918246993887276) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 747675607495917582) (lf 1630359) (lf 1630359)) (lf 1121531563521802424)) (node (node (lf 794689) (lf 837765192095219736) (lf 794689) (lf 794689)) (node (lf 106115691405471) (lf 9150512907644345892928) (lf 106115691405471) (lf 106115691405471)) (node (lf 106390194929471084095537232) (lf 8707691958588081111082) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3219847)) (node (node (lf 837765199746654346) (lf 7527046288075924013086) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15503794375) (lf 828737101985054728) (lf 15503794375) (lf 15503794375)) (node (lf 16712016041) (lf 1071971067906097212) (lf 16712016041) (lf 16712016041)) (lf 3457353))) (node (node (node (lf 2885804043) (lf 107214866432024) (lf 2885804043) (lf 2885804043)) (node (lf 12953460909) (lf 9150593959243499175976) (lf 12953460909) (lf 12953460909)) (node (lf 5436465225) (lf 91268055351308) (lf 5436465225) (lf 5436465225)) (lf 13724936101522781798484)) (node (node (lf 2080563207) (lf 1117009268907638868) (lf 2080563207) (lf 2080563207)) (node (lf 1116998273120780456) (lf 7600977388355065577518) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885013) (lf 1062927584633257998) (lf 16711885013) (lf 16711885013)) (lf 16846250171)) (node (node (lf 88859811120682653817520134) (lf 864793387331960856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 9150593976835685220424) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 828759092486406192) (lf 1892547) (lf 1892547)) (lf 3375385)) (node (node (lf 90673421238059478307651596) (lf 7084387480700872769566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135754527527676485877768) (lf 6494001586253917896712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 1062963869859545168) (lf 15772246187) (lf 15772246187)) (lf 3424599)))) (node (node (node (node (lf 1597579) (lf 3260777) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 8265060166213724373022) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772278987) (lf 9002803816279254106120) (lf 15772278987) (lf 15772278987)) (lf 1957999)) (node (node (lf 113811198697607) (lf 1008913529518686238) (lf 113811198697607) (lf 113811198697607)) (node (lf 1515669) (lf 9371765739143089799212) (lf 1515669) (lf 1515669)) (node (lf 1728659) (lf 936846584397053964) (lf 1728659) (lf 1728659)) (lf 8523800691)) (node (node (lf 12550627475) (lf 1116979577059786776) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767532) (lf 8265069186607118663734) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056395) (lf 6789194543922755797030) (lf 2056395) (lf 2056395)) (lf 139104597410012)) (node (node (lf 57728186064937) (lf 1135017065582231576) (lf 57728186064937) (lf 57728186064937)) (node (lf 70922862534705) (lf 9298276022413756923988) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876165) (lf 97865125298226) (lf 1876165) (lf 1876165)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 8264916056523206393896) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 1098953083654209544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773255855)) (node (node (lf 663567) (lf 900827140743299136) (lf 663567) (lf 663567)) (node (lf 9076653869361651925158) (lf 9298059827641410191404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 581655) (lf 1044942872669356044) (lf 581655) (lf 581655)) (lf 70926621024313)) (node (node (lf 999903581552459918) (lf 819749693805658136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576148511) (lf 7527172407557188288576) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353229) (lf 855775197255942182) (lf 16980353229) (lf 16980353229)) (lf 70927023841377)) (node (node (lf 1400875) (lf 1135043453861691416) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 122607358148656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 936853181466918972) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 7527172394363048755240) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967695) (lf 1098953084459974664) (lf 131405666967695) (lf 131405666967695)) (lf 129757943038128)) (node (node (lf 1243006692703223812) (lf 1135017070347386952) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308769138242404392) (lf 9371954890327439704108) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288981) (lf 792711603769704462) (lf 6510288981) (lf 6510288981)) (lf 2056315)) (node (node (lf 1417385) (lf 927837185984806936) (lf 1417385) (lf 1417385)) (node (lf 140200686117047) (lf 9371900858127027437632) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958095056) (lf 936842186350624810) (lf 123709958095056) (lf 123709958095056)) (lf 3318163)) (node (node (lf 1053944579064422538) (lf 9150359766565317345310) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15503777927) (lf 6124958618387998687240) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 1071984262045827132) (lf 1925227) (lf 1925227)) (lf 3457357))) (node (node (node (lf 11476885643) (lf 109964249595928) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 9372062974519473537064) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510223437) (lf 93462515236876) (lf 6510223437) (lf 6510223437)) (lf 16712114419)) (node (node (lf 10671546503) (lf 1135030264486920288) (lf 10671546503) (lf 10671546503)) (node (lf 33539064487979) (lf 8265069182209072152622) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454554312) (lf 855762003116408846) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 70926889558125)) (node (node (lf 100616656707719) (lf 1008908577555300376) (lf 100616656707719) (lf 100616656707719)) (node (lf 9371810785588751548574) (lf 9372081006510169096264) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1089999768121016514) (lf 855780690384879664) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522841)) (node (node (lf 15906250925) (lf 8264979101420431556638) (lf 15906250925) (lf 15906250925)) (node (lf 114912455598217) (lf 7674593206973476683784) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 1099005861018108008) (lf 68726792233005) (lf 68726792233005)) (lf 3391835)))) (node (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 61027123585039) (lf 8265069173412979130398) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162629) (lf 828737102253850632) (lf 59928820162629) (lf 59928820162629)) (lf 13503516619794991923246)) (node (node (lf 927837190347636870) (lf 927848736896958504) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134152768077972) (lf 9371783753541599313964) (lf 134152768077972) (lf 134152768077972)) (node (lf 102762089264516544363790356) (lf 1062950674377408524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130791)) (node (node (lf 14765211796) (lf 819747494782369816) (lf 14765211796) (lf 14765211796)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 8560118003799113007142) (lf 6510321749) (lf 6510321749)) (lf 115457138711704186634616894)) (node (node (lf 11342766217) (lf 1135019264605519896) (lf 11342766217) (lf 11342766217)) (node (lf 106115691389105) (lf 9372063005305799114848) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 855785088431390776) (lf 7449927719) (lf 7449927719)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 9297942731852075089960) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097464516) (lf 8707745983091911983112) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16040960177)) (node (node (lf 5435924489) (lf 1008911876090232867) (lf 5435924489) (lf 5435924489)) (node (lf 9076653868811560468630) (lf 8265060173910305767468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 1044949469739221004) (lf 1827033) (lf 1827033)) (lf 113643491687329514818043960)) (node (node (lf 4362330137) (lf 918828887084204056) (lf 4362330137) (lf 4362330137)) (node (lf 69823216705567) (lf 9298059838636526469184) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 792726996932493354) (lf 778319) (lf 778319)) (lf 70927023611969)) (node (node (lf 90068884532266470469812234) (lf 7084306415907579953182) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713432342661) (lf 14161018940) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712016103) (lf 936856480001851452) (lf 16712016103) (lf 16712016103)) (lf 3195205))) (node (node (node (lf 109960357789828) (lf 3441023) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288703017) (lf 9150485872852442087464) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 78073915621388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846315699)) (node (node (lf 1220755) (lf 1135019269370642508) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 8264961095818015064110) (lf 16711622839) (lf 16711622839)) (node (lf 6510288969) (lf 828740400788733966) (lf 6510288969) (lf 6510288969)) (lf 17114833147)) (node (node (lf 1417349) (lf 1135002771930857496) (lf 1417349) (lf 1417349)) (node (lf 105015911309487) (lf 9298276011418640646208) (lf 105015911309487) (lf 105015911309487)) (node (lf 942147) (lf 1098971775351881770) (lf 942147) (lf 942147)) (lf 3326217)) (node (node (lf 59926672416811) (lf 7379481342685233922078) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874311) (lf 7010402333927667777544) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 129750962896956) (lf 16040960235) (lf 16040960235)) (lf 3440975))) (node (node (node (lf 5167489029) (lf 123158389325848) (lf 5167489029) (lf 5167489029)) (node (lf 12550856883) (lf 7600842279266732589100) (lf 12550856883) (lf 12550856883)) (node (lf 14027448525) (lf 1044928579017981964) (lf 14027448525) (lf 14027448525)) (lf 139104933028069)) (node (node (lf 31337759285257) (lf 1144052856904466556) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911211163) (lf 9371954891426951331886) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 8781695092272004923406) (lf 680011) (lf 680011)) (lf 68727329366077)) (node (node (lf 1035927981531660455) (lf 918839882200645656) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1581121) (lf 9150539935839179931724) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1062946276330930224) (lf 7047258181) (lf 7047258181)) (lf 3473695)) (node (node (lf 34637904994347) (lf 7527136360068471586846) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035209) (lf 6789167505832317108232) (lf 128107132035209) (lf 128107132035209)) (lf 110016824868412175078228012) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p24640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ea45d581d3039e15cc2f785eb05e20bfc62382770f361d3c3c2816b0816087401b8be10036034c267813108b60292105cc45001600d40e98bd3187a10ec2f5842503da082c62340dd985e0004624859517ee09f400e8c2317522eac3248c4318960e3c0c886b701ba30142f2822503a2074c17f830100f2147438585390c2903760008c4917ee054418b8be904fa00746118293183a033c15282f704ee0b5c3cc88490f4d00561498c1c80032fdc18b8be904fa198c0008c2f002a310c0d68e2f187a126c3248abc802b30bc725827d003a308c35a857d062e2fa40c8859d002a16f41ec82d90ce220dc3ab876d01b90c761d680350b2e0f1206ec27d003a0c5c5f48bd3004a37ec06e42d98932126c61e80d9875a00d42cb83c6802b09f400e8c230d6a15f451a8c1d062e2fa4409874f0f5a207c41886710cd6126424d855d0cb230f41d680350b2e0f2420d8c2f002a31142ff81ed17a5005661782a117a60e3c18c831d05e207841448c05002a00162f281d480032fdc18b8be904fa007461180d9030e06b4621857d0d6a16740008499093630f41d680350b2e0f1c1ec85bd102e1d543d482d880032fdc06c81ad1886167413e801d18461ad42be8187062e2fa42dc81511022204c3a5874f0f061da42058001000a036a16cc2d91845393627784ac81b30c5c5f4827d003a308c7178c3d0b0a00a424d8e4d18861ad42ce819101b239463c1874b102216e206ccc23032216740a88be9081600142dc88130e9e1da46fd80d89c9f1d5c3b64e4d862e2fa413e8e2f187a126c7264abd97a630f45d48c45087610940f68abd0a6a12ba3c5c8490f1539366178bd3187a198c3248c4508761bfc21281ed15862af429a8716946b054418b8be904fa007461180cf0cb60a9413d87990e9620bc51a8e2f187a161424d866d0d66312a51ac27d003a308c15281510cb60c5c5f480cf04f61e643a587a7030e06b462186b505b337ec16c431784fa00c418b8c450b2205940d68291053a310c6178c1d189215f451a8e4b8df2312a724c78510961e6a18bc31717a528d632d815504fa00747248c22862f0c5c602803104fa00746118291053a30bc60e8c4903da1bfc0aa865b0b0228d47178e49830e06740d68bf718860a9435a866b105e1d2c3c187990816001413d4a35989230742f9827d003a308c61e843b084a28d40b2819d035a2fdc62182a50d6a2a2c56086a1057613143684a3584fa007461185630aca162c0ae8c43146a06445fb82230883060400781d2862f01b40f28317185d10ee22085090875390e70f812284fb09f461e859703ee31146178bd303e230140af806d0bb6076418b8be90ece30741498c490b02312437f8be9004a01b42ed81d91752390c723c5ff1c8b020c41287658ffa1d92721c3ad08360f141e48e4189da38f629a84aa8ecf00941d6806d02a60bdc06781bf0f161d2c3b087670106036c20d849907910c5e2ed8153052e0a4414e8c23183a312417b85810dfe196c0df878b0f1e1d2c3a887ab105e1e7418b866b058e09e213ecbd303e2301403681f7188a176c0a98c2f03b2160c21280271c7a307417b81bf04fa1e2a71ec02707560a441498be91892126c04183bb0ec71d8c71cc8390f8109f63a58e38803b06a47178c3d1c7a002c00e803117d20a2c14c8c1d189230bc0aa80cf0cb6126c06d87670e961e6413e82f105ee0bcc6028c3b044a073a71fc06d03ca020a71ec1a91c5e30f40b2829705160a642b285790b222fa460e8c49185e3114067849b02aa196c37f866f105e1d2c3cc827d05e20bdc1798c05187608940e84e2f806a165c0b24abb80da2f4a105ca7d042608746028be10416087e03981ce841717ac62385ef0bda2ea45d581cd14fa082c5fb8e2f0436304461d82fd05fe307428e8abb043e2a2a55dc2a502ce308c0d48a34843f0d2c1b08aa3139e051c2988abe841717ac2f781cd14fa087c623856b008e06140c08abb1876082c0ce8c1095770ac41a58c2f18460e34551421f988e2eac5f0845f043e2aec61d8619011a2b141b489ce9c7717bc03c81d49c731d84041480d8ea220342b04e2f97ee094453e8e2f040e0824606cbe1188e01cc2f581d2980717f43c5884910391de629584eb0aa5028e42d87788143028400780a2923f0b4416382d3123d2fd616582d512c50e3e6178c4b071e308a5f6c0390b3a05b2102cbf517da2ff41028c0297eb30345fa81ff17dd303610781fd181938de17383a89c6b18a42bb4e33897e12f403880750a3938c603985e503ad210e42187cf905a1f3a717cbf7182207f46024e2d8a8a38ae27985549c5304240994e278a8e383a712c5ed03a5388e37786ed0aed3886089801a881716740b744058816130420244a5875a12942c983c88bd307ec0438e208bcf17a42f3851c9c43241404589109c3f042c086801a9c3b200470dc8510fc93866089807a9c2f103c2144e158a92134c393851c9c27151c1e6841108f61172708c1c10611383e1e684609c1b1bac3974e0b882210da704cbef181206446094e078bd6075a182c1cf03a6043c2f685ef0a390c0e182851b060538162ed85fa9c07090c0c24e01822a04d26fec4e9059a1af227cc4f9140e2d640a0898689f337f4515813f136112c624784b109f212826ffc109026937f60a68147122d37ee5f480fd1845) (q (ReplayFast.packedGroup 6 0x3a1e2a48e869d1316d42728055079611bc1f74e878c5e1cba704c69f0b7e1b2a700c54b1c01346e68d819b1c113a160b382ae9c4f1204713484f90c21e5e4168796856f0adc4274e839c821af2740c0df01c6006a73fc54b01f2045409d45338a661c5273ec26b074539ee28c843e856f214441e42b5856a134415b4e559caa1ae2731c6a90a92398a73cc50b0a1a0c1a73bc48f0cd212823d3c68b09551d3e2a587a686c70d8c3a74e7588ae0282720ce1b107928de3498774937b1244720491d946e26f409e891c9ce7123c1da849c9caf14c409047c58db21f123cfc85b0f3d28de72b8a368c6718cc7364e67821e399a738c53b146939be417883a8fdb216c3f684ba9cdb1a8c3538576946f28dc735c531146939a613a82ac9c7b124471e47bb8a8a122c27885508f731eec3dc4e678a76047a732c8610fc320b43f04e638dbe1cb2730c68b0a661c4272fc54b06d2380272ec1091579396e24a851c9cb3387c0904e5782962472727c5bf1c9e1b843884e55896a0fba729c52d09121542727c5c50aee1c3630086e30e19392e2a58e4a9c9b00f403044cb89961344725c34f1c011e8e42087a28ee721043b94e498d3e1a6c2bb4e2b8a7637ee37287108f6315143d84c498c5a116a623c54906ba1cb428d8134988b15241ae8dfe98871ba43738576987712543738660984712447264c1d8a921bac1b487329823124425544a78922129a402c8071009019e2a483710c5e1cc2032c0650012019a606c52f0e211e0e2e287828c6b18cc31a8576980b19dc3418576980709fc1814bf78db60c3c3824be98a761c4a5d5c27f060d2ea631086270aed2af62a5835501f204d255dc6910da528d60848120906f14c408f47e589ea1734369479b8f361f9241ac5e503a520ce3ff882f90b6216240bc6e5102b14dc306871285731a8407c827f05be0ae23e5c5410d320cb438f47c58a821a641a2871e8f8715142988e2a8f1b15143c647b390a2213a3d8c5310aa91eb61f887ab8fca1ea642887ca8f4f0d8407c8e008eeb150436c87390eea1c7c427879b90a221723b8c7e510a21dc23ccc6eb0d3a15241a8872c8f1b13cc3bc47878b421caa3c1c69d0a9216fc2bb86e90c421caa33fc6730cfe15da3c0c8070f011de629785548eef201440388448eeb1ce43b6c6d90e091da62a287788eb31a143abc4ef0d9d1d56276853509511d462d785ad09a51d3e375874d8d521cb23a5c57d0d6216e2220c5af08811d2640387748dab169c36a407780ee147238dc5e503a11c3e29c84388dab011c0c2406f8bba085c03781bc834b08b42d381a501b91b3641487b08ce301bc10881bc8bff01cc2ff466b8a761c4232cc7fd0f8917fe11381d28abf0f4400d455d8756126c1dc44a58c0a15da220c04b0305102e01984a487931b3426186d4871f20e440a41198232045c00d43818a761c5218bc83910410b661d5858509360eea16bc8490f3109f63ac877681b719bc06d8e4f106d082e387850b0e2d00065e98001018230420ddc3ad079105c63e18829106901a62ed815300da109403440dd808e0602034cc03037900de4248782803b17842f1851c802b1e14425878c800309f4000819d0692301401b8c3b045600740b2800902fa0acc60e801505ee30ba00ac27d00020d24602819d006e30ec115801d02ca00240c085ab188e17740be82b3183a2f4c03682a103760c5c5f480150f3a30bc3a881e10f1e06fa01bc00103760b5c034401d862e2fa42ca8c4904fa00040ce8e2f0b16101416c801d1846310c35a85790ac60d2460281bb187a00a41d5817f030200dc0238be100de05c41058c3b05663074067865b000e19b406e874882e30a8418b8be90b2a312413e8001033a38bc2c5840505b200746118c430d6a15e40dd806918760acc0b84349833a088c1a481650ac6159422041bb833a09f40a98155180a3074111834902ca158c2b2817f04fe06ea1a4c0090016060418cc56b03a50b5e0ce827d05e2082c60282230376073c151c56504ef002c0b2420b85ea30ba0ddc22303a105c660e865b002a19b43cc80dd909220ba034c31717d209f4000819d1c5e30f40348c490936161400e8c23185e0e0455e8e4b06321ebc3a888330ce21ad43248c4280d300040ce831717d209f400e8c230b2a0594005829317a6307461780cf05e60a8c1c082770f321d2c3d5831503da07846228c050bca088c0e94001800230ba00ac0cf04ed00060348c3b0002312406e82f30029037613e8bf700d230ec06e8c05041600746118381054e0004624815103760b5c1148227188e2f842cf803b02e21e1c3a887b306921c6c62541bb97ee09f400e8c2300d230ec1538001189216540a8831717d2002c039816517c2061c0d682930076310c60e840b019e06ea16bc1cf1c4a0a4c10cc10f060d082e0fd821b0432303206ec27d003a308c0348c3b07022fdc0a8820f05ea03745e941bb9c9209da06ec06d03c20c540dd878b0f5501a60008c4901ba30bc6228069180a078c2ed8bf702a20c5c5f4827d003a308c1498c1d019e0a9417b82770f3a1d443c78abb037d01a60008c4901ba30bc2ca8bf702a20c5c5f4827d003a308c112820b02ca061c0d682931886307406782a505ae01a40398be117a600ec012840b0f0a1d3c3a6879b000e157c13d42d797d23074067859d02a2) (ReplayFast.packedGroup 6 0xd2c79dc10f1d1d3ce636f866a9e6f16342ef85768ff31fe432c83b69dd7002c7754f358dd60c1a799c5d30da53cc629c851c9e5f0d5c621872c9e5b3cb44a184e315993cb626e84d712893cae2e783c88227044c04881329e5302247784ee9893a3ba42174f278a4a385c774849c9c83390435c4f258fe61f4a422c0a908951d4e3a98844820b041408f4f238b260f02790c3cd08b53c7e280842c9d6f181c75b4f1d8d36125a78dc519087921261e588489dcf147c26b8473076a3b9a78cc13b0127023c049801a9c07011c7014ea38b6a3a8a705c47f1c15395602a85b51ca93c5e34e86d28aa71a742a94f158d3a1caa76fc5391d8d2ab634c8ede9557165c0dd4aa1899a118a4e5c36f02691e9e27587a68f5b0ed429287ad093d24ee550893b027a39c44e54aa99d061282553c53b02412a8649d814b155214c45508aa388ca155a550c93b02962aa42988aa309aa139c2a8848b15412a8e49d813d139604240a58aa90a622ab476a8aa115462a9c08ec0e502392a8e49d805302962aa47168aab0a4e19a455185569e2703942544ef7893a3ace7598700954b3bdc4304aa38912120c5518aa5076a0f2c5f6849c9e23134409a4f0f81f23832786c03d1c193c2e28b843e8e671aa41b787329e1300f402f4f0786d23c16375872c9e071f843bf4f01880e3bfe26686d28d4b1a9414184969dfb12ec3e783ee9df715dc77cc4170c46116a377c6ef0bfd3bde3f0844c9deb1b64349871c9de7045409d47ab8ada1a3a1f8c3f105031eac24e40f581ea0a0222cc5e708b21062750c2cd1d413bc61e5844a9ddf16e43fb881290630ecc24e40fb81f620c2776c6d90e01387670e849c9dd714e472144499cca1122213c3b5093e109c774c7d70fcd1c862278e650e413b9e24f8e1b1002153a3fac7f510c53b96072868e9dc703cc00d4ee18d263b7e36c871e9dbb04cc08a837485030a040694edb8822116a76cc3cb089d156627985589daf03947144e9d881e112a742c10f023d38d628f87410cd2153c70e84a09c530424624c53502392fd607980d297db1eac1f6485b8d521cb2428c7410cd237f2425c6df0e5519e633c872a9093103c224484184fe0ad241fc3cd080120c607a801a905b109c224882b8fb61f4a414c5df1c69209e26c8e9c903f1a64742406983ca01a240dc481189119c60a88670900f0b445fa427b83262fb20aac15504f509e60aa827882db05440b6416b82a205aa0dec153037906fe0a981be876f0eac1db43b987560ee21ddc3ab0775128e24784a2889714fc22544a1891e128224ec48f0939153e29e854e8e3f150438f412d8a8604b2390c5410e411c762a0871c8e4b150439244518a7e1142227c53f089d112629f8448889b14fc22647f5900e1fd23a9c8070ea51f4640387d08fef212c3fb480f909620c23dfc84b0f7d202e425881e8faf20b43eb4795905a1e523f7c8410fdd2026420883e8fe321443f847d590a21f523f9c85b0fe51ed63da882a8ffb1ed440d47c78f6a1f1a3aec7fd0eb91dae414876a8ac321242b047fb9092209a2b0c8090ac11fe640785608fef202c2b045038ff2140a3fac7fb0a051fce3fa85028fe31fdc28144bb8fe212ea3f7c7ef09751d4e3f984ba800f1d4c003416f82a205ba391c5410e4537f634a8dfc8d0f15243434e0f8902383a3aac4910ea90b6601482d880df054c0374e0d8a9638a2330c5491c190f061d683c0878f0eb41e34497892a1982069c49701a5155e2a285568aa315142a844af892212ba254c491095112b624884ac88330ec420c43c3875a0f0a1e2c3ad078911762a3845c8ab315142ac445f8a8e117a22dc54708b511862a3846088c7151c23147338a921cca395c5490e551cbe2a4872e8273152c09c41338a9604ca09ac54b02691cb62a4872c8e631524398448589e2121273fc3611cfd398e1ab8e6298771a8c61d434983e20d2274ec4751d393b5629887ba9da700bc21c4ed18dd21b9c3138783180a0f22767c10901f20dac09dc54b0275393e29d86811c9e0f22766c31f1bff152c6ff44ab89de14d424880e509553b2e285811e89571a142554ec99d360fb2763c10902393b162e686ca826f152c09b4ec38a761a0470487110e2e1b8a760ce6f0d793afe2a480f906de37fa3c3c0eb055d1a1e35387868cf31a1c33c8ba89d7b1c5c75b87129d7719ec5d44eb98a6a04823d3c535092203943d34eb78c0239b22d1c5a30ba91c5e30386890e2d12162a284848f8317f418bc3170f813ad642b87d9900e1f62759c7e910ad394e2a28e528f530f2c70b83ed0f521f52367c1671a65154e36786d30cee1e0a242c52d090a154a758c2cb0d2a1af2757c2b70e091b8e37186e10aed1f3642087cc9d273a4c1e44eab8c0e3aaa756c52f0f753aae30085769c1f18c47074ea988ce2afa753c6df1d0f0dc474348598d8220ec41cc85b0a82216438f47798a8a1de23cec8390f393a9636e854106721a6438f4ea385963a8634a86c09d3f17cc3894e9d8b6a01541da83f08e9b152c1b7874c9d371f6c3e44e0f8a960264707449f891e127a2aac5450aa93a6602a8c189d2f0f2c1f74e958d3a1b3a748ce91053d3a4e31d820a86c715241b14e9180620592624c3cd18911fa640387e88fb7216c3ed4e8f8dca2eaa746c05100aa24f2742c3431d093a2e3658c3b0f05))) (q (ReplayFast.packedGroup 6 0x41961d683b1087d416e0d581649f63051409e887e8e2314ec0a290411f6214ec38987110536416c1d4864b0aad418e307905ea0c3146c389505fa0821c4a82ec2710b9e06d282dc87f0a7628d447042ff85fe147282cc4751a8d415e173905584e20ea2829c26f0751414629d83b10926413e08786e50a3910de1d683b1086d413636f85490762124c29d81090a39412e82587470e7e23f2825c8c50e76232265dc3ad076214dc306843e996f32ec3588cb6a0930ec41d78f44a08f183c10550458d02410e29d87112083146c090503f81f20af2479c34d074d238609e889691b3238446c83b511e53ace26b854e8f97149c75984a08e13120441f44a98a5612a2381c7390f9513f638184fd0e1140f6044808714fd38d62708e349fc701cc2f58fe2a07704f44a25039968a40de23a8b3a8c4b18ac3128576a06b08e40264aed95ce2bb439d8ae88547073c15181d0a013402453c5033892e15da13dc15104f540c6020805ca05f07542b9801aa05b15940b24147827e051c4a2502b8b4e05fa814cad50e7e2b72813c58b0366409601681648f5f1fec408479d85321c4213cc7af0f3a09e2811c5a70305408650183b513f9400e8018a0a960f0cfc58340698b0601a280fc5db037940762d5817ea0370a2c1835019808e05f2572c08915c9405e2ec85fca02b1d1439c8afea0271cd457d501195ce1cdc576500f80820602806c04102f9402e2d381808a0b143c2828fa4a013402439b873514dd402653a873b14e129de537873714ed2796199832d064e2792803c345067227ba802c03914b1400e19b8b28a00316ac0c04fff807205ba7fec7470e862e827fdc3e90b753fe62ee81bc96db11dc235847516d93fde2cd85ba9feb00ec10e8a589fe70b9c1d04a598b3e05b252bca5d14b211a452b4ff180e6381a7f7c5bb0ffa1e227f6cfeb1386052c4804feb828a04f449644b98b560372155c5110a0a0482154c2ab09720aa27f4c4f500c53f9e039823503a507ce2f281f30bfd3f961fb831c9fc708f40e94fe18c520f4c22d4ee18e6a3b827e0c3fb0b1200bc1e34d4789b2351a1e2c02f0b120fec1e24d9b8d263f022c9c58f0b26082a6cac62d091a195a64bcd95192e07b46cd4fdf8dbe2fa27eec6df1fba2fa26b1c167123932ce7ef8fe11ac607846594fe183c607b463c4fdf9b72354c0f28ca29fbb1b7c397863f074d3f6e2c88fd302c93f6664c86b719613e4e11b817e9f233e4c0a58f909faf08a47eac5eb03a13f4e0068e6c9c0716ac701496d8a5613ac2aa43dd8e3225b41ee46ef822a0c1c18186ef026d19e633c87129fa332bc3588ca89f9f1cbc39886a718853f36290854e9f970254048801a9f93195c22b86509f2f121c30686568eff3e5c40044ff8efe1f843be854301120f2c3f784ff08953f1e08781209c4b38941834fc58a161434184417582ea16c27e1c7350db23f0635e8e6f0e393efe31787310e5e130c353850b095230442c98c429f7b0d0c224c6190796103c22487248cf31b7c75b86788977112c3f084ba9c4303cc09c813701ee3882092ce6d0e61046e08d850d02493eee36d87048c671cb4319872e9e3f1c040408f1e9f730d3c1d34fb78dba20e27bac53b1eea1c427dac115026d3ece26284cf080d3ec629d81249f23051448441118d263e42079c11101e604d27d7c73713712fd60888bf49f5b0d3c09b4fab8d7a0adc3844fa98a763b1a265c6eb09961cb2226c40f08993e9e39d891a9f4b183c3894fa383820c0a7d0c5170e5d3b8e07b8ee29f3f136c2728990988f3e742aa87538986131462346c18ea61b027cec50d0a160d747888f9b86ba1cb27bbc62f0ca13c0e2968f769dfb14fc1e58efc93f327e409e897a9dd33c0c0964d478a4a0ed477448478d2a3df23b7c5f70e0d12c66c18c9303c2351a251c9b5027a28ba1f0c4e11f350f6e24783db0fc61fac70d87ed04fa20f408183e10d7d0f7634c896887b7123c25884a307ba040c3b7827d0fda211c1ed43dd87ba0f9c3f6883b0d7d20ce419854e9f37136c27489a89f33149425049ab8a3e1282271c9ab09c62e427cbc7d508593e4639d8f909ea33d4408148399072153a7cac967027a27aa7c9c9f7027a25da7c8c51f15513e3e6c980b51a013e362928aa89f170ed424f4f89827a28c25bfc5270a522dfa760c6d91d821c7a58cc6930d2a2c623bbc6bd0eee153a4b6c6930d2a25b27c3cf87122e05144d84f87829604f45154f8593663e0e09e8a2c9e4f0ed47934f818906155a7bfc539024107260e485769efb136c7bdc6690a4e2aa27bcc267074d3dde24485569eeb146c08f4ecb8a363b2a7b9cdfd1cde3a927b8c3cd090210227b7c10f1e6936b616a833d1b593db6344820a9ed718bc3984f698c1a382a414c7110416145c37088289ecf0b8c35087e4907320e43ff4f658b7e0f2221bc5370c1a10da414c82908b53d8e16689c69ec319a435e4ed18d3a1cb476887309ebf002c02f442789b2109a7aec07300353d6e34083c89eb302642314e2580e638922b0c5610f793c0e781844e9eaf1b7419e871e9eab082c32483c89ea70ec428e4f51809e10127a7c5950d1d3d3639b8ada9e970b8413883a29e9318bc33043db87b61afa7a3c26b069a0e8a7a2c62d08b5172e2e583c89e870ed46df4f4189a204ea79fcc430e553a3e08a8e8e9e7b) (q (ReplayFast.packedGroup 6 0x7ba3c0c6a90e6112fe25f851c8cdf0c444bb40a38a52150c0518669135e268c4c887c50db2103c02a885d175a1fc2051c0f10d2a3e7c29486bd107620f40518e1b025a0224337470d9f3e24ac84589248cdf268c739898e87d7046c06a833b07d61484270866f0296246429d870d021e38ac37286630e2617cc30784771206153c04088010faa386c2168f99081a103c48989110922151c28e470d923214ec2708521121211dc2a787ff0fb620bc75e891b0d261b747ab8839120a0c7c85746798c32022c226466f8296035423b8e3501ca244a1f5c91507d61e04516853b1f8e03542748695059a1e045168679145e14ec07589f706723a9442e885f01ca386c40487730f4628947cc8ea102060abc333866f032607ec4e182e70e1919e644b8f390cf2198c7c68a248f030b3434a80d51efa039451243eb922a27ac1f58a2d0a763f1c7318a2f0d2614ec27480d513ee1b7407282db144a36b4292831f06a641f442e885f1c362024250870d0cc60b5482389c304e239f21f5c9eb112e245406a83eb06960d8c51786930db2039406f80e305b609fc5128303056a419c7be85f705aa27544e181c7218d0fae4f5891501aa27dc36d80e505b6289483385f713aa09bc85b8a2f0d263df416a815713850cee0a2833a868311a47e6433b8676046c1a0813d136614ec1f5810f1c561b9438986010c1e2514040829b052a3d1c185895b03a6021c0398c5e87d703c42a180d512ee0cdc0838bc5136a1b74752885d10c6039470d878107c226a4096852507d602240438f8b081a2694867895a978b14ec43f86791e723f74855835b07c226a433189a512b63e6404687e3014604b21a0c0d50a5204f45e28341136a1f1442e8e1b01ca0f8473b89a8978b1a5406a89770db603944d490671efa17dc160905312890cee0a2833a9053096466d44b7838e0c2219dc543023604f44b38829136a0d8c1ab86a91cc625dc7b587310e5a26cc083895b0c2e18b436b8529067626945e2840f011a1fc43bd87dd025a12dc228482981aa20a44bb810f0696039413f8f3d07c226a418383031366149473b86d70fc6419c41785f71dc225141a381c112b520a643f854301aa041c19f86dd20fa217470d80e507c226a4292841d07d63e647c589b3081e198c4c9853b0e2e269424083cd1051418e29d90629d773aec19f834715c53aee599833b15fd2c2e75d872a86830d441a090c2937b14d44de8b0a99ef163434743418c5e18b44ad80a1068217a467b50cfa12a264a33cc53b0cf23ce2859c6df0e2539f64f190b313a91c364f189f70d7a198c823870d13aa07440dc8d509b5b39f47a589e31b5a270a866c5350a39432e3348d46a19306e46a650c782ee006a862c073049d430629a84ae9d7b219c8608ebca1870d4433050c18c2e18bc3168905122217a42264f518766126c7a850bf92ea42d44a150bd8a12146408f417382e6092285dc1b91ac119e636f8678a1730c7c77050b786ae0e8a85ac6db216936566ca865081eb042c07a4d6986a20e923e5c0fd0f95359e6b48d66a16b0c443b750b38102095464a50b18cd23042776c6690bee3bb2857c26b074d42b61a88f04a15718b475ec6df1d7a1caa854c5f7010210b284ac4812129429e36c88389e3f130c782441d8f66386c29484db0cd2127420e83ea9c3b11cc1da8e1d0a9d13f62fb84fc883b10743804c118f661f5429485f71e3d2c2e18e84ae93f7387c55349e581aa046a259c2b709650f0e84c83c286570cac1928b0a8d87279436189fa92cb198c3348c1112c94296004800b013521061af8840a1470adc38050a18b861724621509f92fa04f44fe509b86ce1bac84d509d941204f44c4509b821e384284cc0e30235425e08681209ad3353c35a8d689bcf04f45004db7875e124c2694d9f92de04f44f74c639926126c6314d77876a16d46f34d719af2360c4f6c49b1a110e466dc8db5083e36da1c4c389071a0e1c1ca8d7687130e246b883911b3d0e261c483831add1b0e19289ec8d77050c0a78a2487d7123c29287f085030a041f544b38d7612cc36150958c623c82849c72321233994226506789b6419a445c88b00354236193830f211938061b28e00a11f147420c85e30e25047629a810f023904a62a1840f07960fac3e487db0fda04a4225508d8d2614943348774a11714a41da8e829e770d7c79d50898cc630462988c10a10f050c48c4c1189d60394608508581f20dac6ff480f8286240a337c66f0326040a337c57d0b3a040c13d87850f12203c3fe866f0b76420e2928f8a81a303dc068801a93db0c8419389eca103050c0a789149f871a4c7e1411189c204423d6c4d90f591afe27486bea0bb0bb482e5007865a401a265c3690995138e1f084e29d4313a4750507f8e7a41fa759c51f1d651c0e36c87029f2716ac7c94f9f89d23e7a4e5c0f913953a3e1b08e8e9037152440d44a989d612a283fc6dd064e41f6349871ea0f71a9c3518c4317521cba741c6691d06127222cc51d00ea1162416c40f10591afe34a82cd0d7d41e61d685351e2541de83b87450e82231283bc8c70e8e23ea83acda7193210946d050738d02082a838c53b1f8d3cd638888869b8f371c6ee8425195d14ae08783511e69129e275852b094d41be1d6906d89d614ac789506b876a17dc65c50698de21472833c6690f95) (ReplayFast.packedGroup 6 0x1cdc5af50c78592207a85fc5cd080942de1718f46a16b004c00b83af01361172855c2e90745422e071812285a30b4c1688926a0f7171c83d42bf898a0afa83dc5c10aed3d4e2498f529a9307846a44b3988e22ce2834c5230ed9419e2d985f304d21942829c41108fe10f2823c26104c62472820c5d108013f366d58db103c635427d5c41121293b4e3df881281eb037c07a46138a72184c2cb843e9cb73b4c09148318cd220c2711c41108f63c821dec47f08223f842a383cd1df2388c30483bd1c15388e2bb8e231cb53e7e35483570e613d16208847f1e893b6e23f8eda9cc30394730851b18913e662e084049c8339042504c3b98762ea27c6d07b0e593e2e2c781ba90470b1c16989668d9b1b344114f6b8f6a1e22094c3b502512166349885886570ccc195498d800e263272ac27f1ca91a2e84c89fa8a671a2c2994f618796119c1f64f57808e060a360c4e9059a1a543604f498e5a1cac31783728f373b843cd88289da714e428c8ed31c3d3cf628c81209e533c6c7bf4f1f89b63d8275ec4e521153a8e2728ea29d63136c3348eb097ef19a45fb4e7d8a623a1272ac35f1f45339e06a8f7c98bf011c04d433f876a0cfc4244bc59f0218b45d8c4830a12142c22d84cd0e5521262338848960f0354414c52710512bde2938bf6932f043c7bf48738c2210f23bbc4e10eed21c60e08fc48f4f0d14583433f867e1e9a3e2c3b50f4f136c292849c8edf18b43178af68e2f098456b41738b1e0f02077c16715f903b634a8faa814714a4189876e800f028c003899680fb021c03e407f8d1219ec2bb40078286001a03ec08912ad001e09e8173000e262c36f88750e2d001e09e887310e205cc34987c513021e9c4c180071d5a25f2003c52509b6123c235840f0a860f2c1da88370fba1f7c3ea8e1b0fde10a47c580ed01de01fc03e80068f8b04f40b9841b1d5a120c4be876908ea260c1da8cdb1bc91e9e3d381728e3b14c47c044198bde106225dc46b1c2d05ce0a18172883b36fc2128ca682e73b5409e8989083a25bc294897d09ca11d425d8aab13161a4c36c8bb1038209945e28983076a19a424e87e30fce386c41787cf107a3b843e2871d1caa0c7c4b1861702e6248a5e2c13d131210743bd896e976304f44be8475127602042fb877b2196260a41bc475081e3ca23bdc10f106d12ee09e897d08ea139420e896f0a62150c0938951010e1dec4c58f8106c626040508963081e0f2c5d8869501e212ea3bdc13d12fa11d427285290d261b641a384490e3e260442e84831c361da43bd8982883b3b5409e853112fa11d47c08981081e02241e5844b0fba1074585c96d13052aae1b38f489553055c177455f875e157a27ec31309f920de07288368fe31aa41b68f6a8ef719a4739476b8d521caa06bc7f10ef5001e003876b01ad1af634a82c70d79269e36f8716932f04f40518985024e42024c7c52921691c5e29d87131d6e1c5a346c0e50d1925d633487048e2f1b7c29d8717161619aa346c68d1c7910be703842f12e3043428e433f8fc21f9a192c325164a0ccc5994325864a0cfc5ae4147828e24ea498c5750ae60ec4834492b880e191c201492980aa11d42da87ac8feb136c554441d8a86041c36d841c86770d6c7b540a381460fac3fa833a924301544954827806a2aaa3fac7f5027a209c20d877909e2336c298855709aa3e04138864b0c9a082c38986630dae146c36f86e5023e339c06a869305360e9418f892120fa217442f8e1b10123e6435c85b51321209e2988ed504e2155c4cb893100ca19342da8055189d1fd6298813d104e1de41d483a70986135427882c105ce41c418f841b19b6155c7c08e7700ca150c490892912ea25c44c887f5131d25d62da805518be31041da897492532f144cc8055188124862a1892b124224a449987f5891e14943fa48278a6226b476a8f810aae265c4d38465081e02241e5844b0fbe1f344138e37126139de36f87131a0318f439547f5820e1b7420787f520f9140e3f7850299b7164c1e0433b824e0cea62fc6930dba0cfc42c4b19821a2a9a4d7c2391c612386470887e89f705f40bf80490ea110be03c81d6885710ac27d842e9347130c26282ba92cb0d4478f855492b3099c1d0482989b639da3e8c5311f8d028e051811a8e1b043c375830887d7039408d40a381ca317c17382c1053a049c1f585311daa3e04386826f074e1f4433482db01460d6c050813d134624ac4ac80891051028e334831f0a62155c2328b1901460d3409e89af134626444ac86d90891028e3348065027a25944ba80a312551f46173806518ae031c6c9470d824e0fac298855509863b540728c5f05ce3e04294870d215a336c334813d217e268c4c8892b10ae1f447444cdb824e0fac76a8c5f05ce019414e8cda8e1b049c1f585311daa039462f82e700ca3e04160829d19b60b6c7e386691632019409e89af12ca1c344ba83450147041c0514cdb98ae02ec6664c5fa0a60a7409383eb0a623e042ab83a904d6192c3268cdb18be1ad46ed86ff1be9317e09380a11bf2317c6804dad8a621554261855707521914820872a9aef131426190c70575339e4d789331aee266266dc127014236c46738c5f8bee40f232ec65d0de12fae01e805c978b26bc1da899890b70d5c42d4bad8aca15c4347492581fa04045f541ef8372)))) (q (q (ReplayFast.packedGroup 6 0x2b74102836f21b50816800891d15ba1fc42a687eb04ae0dfc3c0862d040a449419780a104e640f466c42058d521cb428587bb0a361e04316891d0fe215343f5827d06fe03e409d82731e8212e4746820495bb2b7439c873d15b1449e09f893a95bb2b6c3a18adca24b275c3a189d8a247251c39d894aa0030b9c8004f4d9e9a448c56b873515a9448e3a0873b15b93d365698f4d15b14006175893b20021cf43a1814910d625244d3894aa003400449d51218a62155a88ec93b20523aa488b911d223f228c4d3511da22e40a4754911b8e8e22944d350298e8a1d0c5694ea995aa1d1c56c4aafa0521d1439c8ad688db2abc2368ea8955f2acc2348aaea23305344a55117a22e2b6c3a38ad6a22f1cf439f8ad2a00305244a34fef8292252a038c12f00e20f561ea80a08f8f08bc800402181fe008402c4155832616741f385831fde09ea067c0cf02a900fe01f805c862f0c5c2fc475f8f8e1d7c02c511580b21d7c3fe85baa227167467c505b805a416a888c4cd0d95420e2b886149f430f6402f40db819e196c06d49a18292268262fc22d18bd3c0627a8f0093973e8484147339396146c39946878d0e1752215c0810bee10aa1d1c35b07451c8630c8720a153103c8544e8b8d3a3a2a228c6190796103c2284ec18cd21a4c76046e18dc21a927d0c7e30fb62122550cfa1154139462e98e50a21f18643924f2789ca19a4793510d83d630ca885c3b51ec1361e1da8d869e731a0479c510981ca38f2881c4f50da5440619e86190dba1c92728c4f5081133fe29c8f3d087d33f67e28fc694ff15fc53f4cfb822a1bac1b4830899f339440b64be388de2f8c3228cf919f92f8e67f8cfb07ce2f8a67ccbe107ce33e287fd0e70c9d43ee6f08d61042634ca51bc5270cd228da110c259044138ee71d85e500ee0752874c6811b670bac7954c598d2a339a3fac5250fe91d8e3b18082979b02bc0548bcc950b04244478e1e950701c4084809c908b2f6c05d8c588fd71fac54142b986c20ae23f5cf030fd61f0c54247eb908a24d213ec3631c0e3f54395425184a243fc56f425184a22bec6d990e90236256c075825115f636cc33180d50d0a2be429384dd09421fac13e8271147643e61648051020543a63408afc9d23190c873425192b6094457f835d21f109464ad9101063e09441378a83027a278c1a78ae31ce22bf4188873521d136ce1378271150636cc1cf8e909b670e7c88483c915f616446d991031bb136ce1058afd21f636ac6d986ff1b6143ee1058afd0e6a43ec57f831106a22b8a884c1ad073e441e137858b1d233a44882c2910235376688286b70d663762882cde30d6a376a87dd0fb1b51440e881904315f9440e1888ae3069e43f2880d0ff15be0b344ad50ff86aa43f64f1813d12b543ee1058da70dee2bf287cc13d13c543de0f9820a896f046425b43f188ea0ed41f84f6d8c0e3db287ac6231e413ba61e5846f01123ba209ac64121cd034608a81351cca038c068812100e63f12879c34f074943c62fb8caaa15f0d648574f9d9f3a28d2877c539146943b61ac83a0a1d73adc31f884aa1d336ac6c2839f1b79012e0258180a1cf1e0c3738f14a1cb03e46ff4a5b8a76417a304c6090aed264607c81348ff30eac3fc492183a60d340ea466d8d3a1cc211ac2350b4e03722c4c58900a2296a2c4c921132115762c483c682e3126c2ae81710cd906fe2ed81be809311040c1804909a541de83b8edd918623dc3a188f495d33b745748afb0e862b9a574c7450e822ba276ecb0115fa1d1c575437b9dba0dea871cb3b08de2d327d3c1f5204d3e163a0873b1375128e7d384a30e6a3e127d3c14502963e9a3c4c00f001601720aac2a502a9000e3c4879302da000c0de50e18a3604ea86fc62d1cda3cfa86ec4f10aa1271649790dd14de04f473589c4a1bb052c4974fdd86ba3f7286dc149101d4206840890b028a261286ccc3907ce3722782c3cf080d035e08386db025a103c06b455b80e6075a16bc369022a3c1433084d11fc604ea0aac03705ae3ffc2ad81549a6f059c69b412d820e03c419b812c90e714e4208847f10e50ef629c83bc9ff715ec2ce8ffaa1a715fc13d83b70f7e1e127a0c03d00be002c04f445988b23d02862c1d1218a07527aac5ed03a93d3e3408f549cdf152c0848f5288bf0b6c1d2422182ce08821eac45b08be0f5404d4e65821204da606c6df1819381e2f681d0907f14ec372871288f711ec41f47238d321cfc41c44518e4639942284a878dd61caa540c01f0af6109453fc3e7076d29f617e8e0694f70bb482a484589d229f42988a870ef23ab42758a7b1f022a0423a83b500a629fc29287a91ec20f2c20787c90fb62112543ca8712da2a025f6c14912752a1e54384e90cd23b547c0855714f629fc23283b50f8a014c1e58bec973717bc0e94b619e9e0a7a5aace6f0e052d065a0873f0e8a2e6a5a0cb550e6e2d5a59fcb3f0e6e1d145a046c396c21d14869432b86561b0a4d5c4d71355420e26c908287b7139c1ed476783c21d9a27fc46f09fd112623384489f7b1a647de43f189b20fc2797c6a91e5d1ea623387a8a1af1a7419d4aa195421cc286ac655086a194277fc6ff182d2dde2608efe967f2cfc39f8b76a1a72d7c39f8ba294b7014c52d47078db21c1a868c05314bd433e3408e2aa1971cdc4c44b6196c2) (q (ReplayFast.packedGroup 6 0xc7c7068109097a110c14080d70a8a081456287251f861b5c5618e33211d113e081896d13a60ed478189ce87470f2c14080d70206153409483a313b61cf449d83a91e0609ac4e787eb0c3221221d1c1030a6215542628e0d010a112c227840f040b0a0406b81030a9a04a47818ac50e7a186449d82050fd50cfe081893f0a5a122473b42819566251c0a48ab302063b5455a81030a9a04a419f893b040a1fac5598f031582035c56d8475050213147258a9d0dba14c472e8f8115263ef4564433f9566040c4eb833f12da2b3a19fc1030a621ec44a38ed51f02155c26a8f03156a2b242328ac100a60f2c41b83b51d91035e06b893b0292035c49d8d871566251c3a1894881af216c06b8103188e15341d18a8909ca1fb431787eb01422a3454583a30fda18bc0818c4701ae3b54544885b09ca15343f580a1151a40f430b812908de338409e84890c7a25b44a1833f19c52a3630b81030252274448183cb08de022c029844f19c21f7c244863d0f9a273c6718c5b084a3d823f6c3a31512216c0818c471b0e3e7c54689d913a2271c481853f07961a5407584e5020625b478189d3139e123c33487ed0fc61f12546cf9f2186216c1d18a8909ca040c6238a8b011204f449b893915621a5427fc4ff02592a2e09e89409513040c6238ed5139a04f449e485b9566040c62389d7027a251a1d1c62d1d290a063d8810281af0e8c6c3810304e224744b68ed51e06035c35b86b30596216c7cf8bb1152a2a3c5448a8b05022a3242dc3a304e2247406b82cb0206311c55986450aae216c77d40d782063c0c76a854d04d61fac138891d188e2acc4eb8ab515820154043847501ae191431680a100ca2f8206bcab3020625b4567848f188e275c2a18d8715b23c0c5bf8ac121863e7c5d88a9d1526035c5644efb9d2224da74ac10317632ec47c042818a520a02748c13d1c9d0cfe6c38ab31292251c49e893f12821bdc19f4e778aae040a727c9d71ec6240a6c3c1030a5e1ec42618e770aad336675689cc95671f0c0814aaf899a1a6c77d428189b20ed423383cb05011d26113821e8a6f14dc7b441478d3e16fc36941358d3e1a6c32b8f370ca9040e09a81470206052c3a447a581d6431a3a4c94b0e6e2522081c9452256051c09a89451e9a1d2448e810309563cb23a4c135155e24ec53d8f4c820704d455781031275081613590ec8207397454882c901d604d456b90af0fd6431c3d280510e9227940814147840a051c49d81351146445c0948e4e840b051c49d81350e7e44620a3c147054204d409483a9074a081456b894501d609c41358f4f123a1fac56980510592431c27487a50e92040c06a9122840b04a41d481351e9e052c1024147828e2acc56ec14b126d051e5598147157e04a41aa83a49567051c5488e5d13a9051e0a2903a826b2acc09a893b1fba051c563c145157f052c4814ab3828e04d488d8f39026b04d40a3912515ba24ea53fc14b12911d4e0118a7e828f04d488f8ad4826b1bcc09a8cd9028e40a449d846d827a3e744ea41478de604d40a58cd8826b04d43a2814708da052c49d869d0252240c3a9886b1d2111b60a28134828f04d43a28f10826b04a480083c90b9e247409490011d2a13d41e4869d0eae25140a387eb1146439c31685c5026a190c2df863b158e11b412b893b1e5e2a4480e82c902ce348437b8d2288db2514559891d00ae2b348968fc108762afc2368d86a25b305c37b8c148ea71d4c369512b827a2752800d0012253189c88ecf1521ef146c2858120a003228c3418c431e2a18846024f1192760e8e09483a8828f04a40a387450745051e788814713a93c46317837100ce3c4439741478252051c81483a3927609ac1d14147a1ae051a7a0d0db1275229668c8cd7042234fa094c1290f86229409482e912763d044a4874512893d0609482e917d91ea61da87a89d87152480e84fb0a263c5256ec14d129122960948f39114a1f0c09448a5914a24ec56e8ec30e7e252a761c94515bb2294800893b155e04a448e8add11461a042558ec3159a13d41058ab30c1a015c55f8cdb076a01948238475181e192c61e4add914a053449d428f851e43da452c2e9025304a44528add1e6b40ec4ea4adda23a3e740948f34914b2b740a288a513ad2b7656e88a58252229479ace711e992b764528129028a2b72452d11d02523d044528fdd1e693d064d38f410e824474892c1451f3a2762788c51b1e213d0688e89a71e814476094911ca247399c7d4837c9e833e744eb812902823362453c17f203a1a9c42548a59146229c3a088a49e4304e409b84d10a363e6a77ec17f203205f42b780091c4123ce13588f29d5312047904cd9928a25243a08946956324dc0788902840b448c4a24129840a4004298855708ca1ec426a87bb12da3c0c7c08a350252271c09e89368253247466c8acf1562274c34a812899b324742478cd90d2a3aa449e812912053aa634a891d01d6014409e8e8c825316d40944e8d939a27442da8efc99b3251c09e8a3513ad04a60948c0d827a250a094c48f027a24fc094894087e314941f8420585b6081256ec9db0e762752102cadd12761cf43a3820519b224ec7f782991819336688f911695bb251c16d8bec840b081416d893a8ee31dc4081485b8a16216a197c13d13ad09f60a58946840b08148148ea8840b) (ReplayFast.packedGroup 6 0x220c43e88770e6e1c7e26b8e1c8d230ba41d6800d075e004c27a85cd080e415402e43598f8615d417884f311860ba438880190e3e397414488af074a018c2b980170ade004c04883590116186431c809f030a1a4238fc7c311c11c46442814b11f11a4666e8ce5054a334229ec1451185129e0a184a689e7053c0a487c310fd129e0a48866893f027c70643df8f9e3d820a6c051187105062798e5282531a7403340638fbe018c3e188e680c704a447587df029a21ec03188bb075a0b4c24f889307be22c482688e91d7e22b434a906d02810f7e09488eb0fbe1bac1edc5450a62043c7a9412990f6018c45d83db07be23a409487de893f21ec031813f11750f7e3ef814d10f6018c45d84a711c614f44268853105e202438183df115a239c35084f3093d14f603188bb0fbe14f418787d1116114f625388e30a4e05343b686690fda239a253c3ad20da1f7a24fc7c907b50f7e16986931e3d053643d806311760f7c0a688e487bf018c45d853107be23ac39e8e2d11cd0f7e43d806311761f0c473874311d241341edc13f112505064718f1f0cd220f43d98af681fb152c08a8f5280c703f4474853b00c603f447486e51cde1f32088c54520a103f63f688e701fa23943a0806307b60b040a088e30cd2046c06a81111efa23ac34890ac828303f4472806320f221ec26281411c96224a1edc063023a27943f688e711c619a407e88e513561f8c4178e350de615d42b4868f00c61d042b98017002635a4475879b1dea0c7c1d0826b04de22a404f81d3016e085466a40fd8de6018c3f688e7075a15d42b4853112ca3a1447580d51dca1a4c39a84a711c63df43cd82c1063e0e92031c3df11d21fb447380fd115a1a5443d82cd07b6018c4498ed711c6339c08d406390f6018c0a088e487b70f7c47487ed11ce1d0439a88e511d6018c623889280c70f7c47487ed11ce0eb483688e30cd215d42b4868f0a6203f445680f10a861a5400c8289001a15bc009887b0f760b3446783db01aa2d84173889f0baa018c2da805718990f7e1ef88e50a5e28d43e643df8fda239c07e88ad0d2a22c429e84e10e22224c7ee88eb0dba0ce439d871f10ba217c4318e1b10121dcc40287f311c6123c28f8eb308ca3ea406a84a1093e21ec16680eb1d421fbc2d983df1ea2233a3f9c7111dae224a07ec87b01fa239472e8141112503f616d83ad10f641b447187f311d20e943f688e709d20c7c1ab88eb0e6a03f43cd47f39cba1f323f6c7c30fbf23940a5887a8f9b1c4444947c98a9603e46db450f8a26143c269478d8bca3f9a370c50d20c11abe57f8323166519ee33d86c3173d19ee7fe8b630e822d72252c60b0949157e2128cb08a7f07c482d42058a7e103c3f982048a5b0a6436544ff98160f7605a8bdc812339ac048435587960ed42078f611d36112a048c34f06b202445718359069e19ea048c52d06aa0d641ae831f1ce213fc228814b12c2257c436895d07ba1b7429184e1107211c423c847712ae254c4aa8e131dbe024404a8e8089ff0d541ac835d063e2b7c57f8afb12b613fc57e452d8a5a157c1ac90450296257a2afc34f06b2157c33dc14b129d157e2af873706aa0d6418f867b155a052c42e87b30d5e41a43318a7b05d20ea488383c88d5f0c4449a826f061119ee0a5894c8abf0d641ae814b12c114b61ac8251061113fe27482cd0e6a3b0476b8af888a3114439d87411609114658187371601113e39a8ec0884f36140c68d3286130ba41d4428f810a383209bc1150dca0d3c09b83a5060e0c241478fb8820b0e8c094810487db0b141638946825314bc51a41058746041486d893b0f62135429785570f1a040c1f68947120624dc5588695025211f483889411272022427f43ed8aae11943d884d512da040c1ec80d700a604f472789d713a6271c34a848f01d63e047818e8d0786273c48e83b505ce36ba082c3a3020a0fb436f874d1cc63d021f6cfef127639744a5813d13b50efe2048405077e157a082c3a307da04142278105027e24ec1a9845e820b1504297908502061e3448184e713ae1de427589d3091e3cec4e486dd1f023c0c2ab89d1139e014c232840f0a4a0ed47b084270f92035408287f2884f14942078929139624743d684270c2e419a224c67b0dc10fb61d183ed08921e344a34449889224ec72e8903089f3c0c09444498a9a1fac19886930a5e035c756893d1f023c0c4a0893f011611421f6c14907460fb449d82db07523b54081878d065e014c13880d7123a019416a8c2a87df1a842e782e50da50fb672e8bec874725241d1813d13b10e8e53f8e6b15a90cfe17581b4850313bc71e42058fa610b2076c4db0cd203b2081ced5020504a62a680d7127e1f0c00389468207040c49e40fd81fa3b02081c531027a28d44e640d7820604a406b852f1daa24f451a813d19b1035e09480d70206081476a8ab8840b0a0409481030e6a3b5455b41298252040c2988557040a3e0451a813d13a108160818483128104a614080d70206153409485310746081419f894b0e6a1cf43498949127639dc1d483a504d6192c18f87eb0e261b5c22443a3820614c45514205827a014c1e5828109ca0e8c3ef87e10f9a218474483ef07da247435b86b10d5e113c081896d0502139406b8129040a0ed4568873d20aa24ea102c1031e0614c42aa84c51bfe))) (q (q (ReplayFast.packedGroup 6 0x1c423e3c7f30f8d1f1633487c48fe71c7403147c79156052c43647a78046434a2a2c7350a8914162938504894f14a4253479986ba3c8238fc5210e3d1dfe00b8eea882f105c87a47118e6a3bd227ec23b14f910661d884fc80f301e420c470580f22e6a35ed04900c518de12d8255127510be2f5842e8b0b136c72045458a523bb2282c4db1d05124e249893089fb42d403144cb8a5e3e9225cc3330f4d12be29c85350375010602087c68487090c25c41718b0a05c21ddc3bb095e346c0cb819517f112be1dd8bf11a2e066468f43bb877612bc0c5818d184912be1dd8c09032635ca1ddc1890322063c60943178b060c5c1dd44a788d642a2234c23d1fe110de5128a2d0cd228aa1edca09140619a4503435986e218dc04c8aa0868f1b7c3974345868a1d0439d88fe868b23dc39a88f8811b201447b406380c602347d84329800e236a046c7d101190606307883e81fb130c425408d80c6060409e886e80c7018c0c08345011a39ac459408d868a018c2a5808d068e21fc82888f701fa397472588af098a1a54166907911da046c06a8f7d0e6a132c47c40fd868e0d14031854b20a223dc046887f09d21ab44618edd05a60d64457869501d60f6c07e88ed0cd23c7c41d883d0f3e20bc3d9870311f20da47b7884d04ea236c15684fd0652228c84d88aa81fb152c82888f7075a14d425780fd0cc61bac35e8b5511f10f6e43f88af0d2a230c16986ad1dba23dc06a8f7d01ca23b21acc74f00c50d1e03181151cad0d163f980628683279471a424f894e2342088c1111839060e783811189a2397a052c2ab20a1018e04680a5030222340318019001a004c00b889710ce044444d8183111611c412783591d09093e291874109c2153c3ff882f04fe0d8c73c90b91139060e291874109c211c42a7880310120eb44288dfd112a198c3ef4111912e04442328469086e2242088c883112e138439d9051107e205c5e18505178e17cc3258891110e2ee420785210682079c3bf40a583022234052811111350296837808d014a223c0c0888d00c62254334852709b61d0c0068019002e004c1ed86d70dd6227434981831e3e366c760883d0c320cb43d9888911161c141898e55110d060e1698866814b15140c0888d011a41bc2989051112a3a144b2889b09b6035444e879b0d261cd418f8f7b05820e92046c8390f8621dc43c8839030222cc04688f9112e1e640a188c2811b060c43c871111860604459871910ee225c41c80630ae6005c2b78013049e0d341a588ab014a18e44578185011a33440b38a7b1141093e41c88790e22230c0c1818111661c6443b889700c615cc00b856f00260274044824f115618e41a38cf4849f00340098f47216e0bb4457887f00ba22841a2805117bd060e43c87111186060445988771072018c00b80130c2e1864455834d030609ac04e824e8e2321e4388887790f2221443f814910ed22163e1883890ef20e43e18879118621e40c088771165220e44e854920a1220634e8a8690d317dc0408cca8fe721a43f9487d89ea101a43dc053221521a64348877802e004c43b41838ade004c7a390b705da060a43cc869002e004c0a2814b029e219c43a8877869e3ed4857809e90d306040a5886e90c7218c39f874511fd218e46387371191216e34e8f06909b1bac2a483b10926043c7984839830222d442d8863069a21340878881002e004c41c809d1bfe13143d8486390b6060445a810f1102005c009809f10733eb441c485b91020524462484d91ea052c44048058cd223b20c0c1810f921f3627983a88f9300342b4826f0d8309c40b244f3852e046a253c66911ad0d6606a80e51c6a22520c0c18109e61fcc1ac87c88807129c5fb4359875a00341d7801309e20d6420144a7856e3c7a225c0eb0d81060627987cd100a060422584a6893f19a462b444b802e004c3d884c3098a019c24f428f8286219a0c0cf030302018c0a483cb0a9a21e4440888508de103c39e907f000e218443387e10f62112c262828e907304f444c480589e6052443b47f3829e13ca3e6c4f3029e1f323f6cd611b0a077c6ef47df81ca43023e6c4f30f93052443f47118286225a201c48b00ba100a348c14b118513ce006801309e614c43488a8502411a4609e887489e71f244614359875a0ebc278848b20810af61b7874d01f243820c0c4f3057a1f2403182bd08e20d6417883ad001a15cc00b856f00261a4402f87cd10ee1c44434805521ae075c04f818110da022c12c8be117b22f5c5ed82130c9a2f8a388c00d00261a4402f83590ade1f7c388818520b91f7e176835906b625623e6c14b05791c461ab8f4a8a1f13d43e642bd86b21a743e184f3075e230c4708f9b057a13d4388850e8f9b0bb4799471189ea0eb400683af0fca1734176803f080d0af63e183590d3a13cc461806311c20d743368f9b0a360af4457887f001a005c009805f11a6014c86b809f1156022c19a8bde857b005c00982e301f20af409d8243013d0d663888359208a220a1acc14b06b11c461ac87110f9a052c43c47cd8f860d647d8857505e215cc37986f10a7239bc0a588668e230d6427987110f93052c43a471185d2106c031835908e21f0c388800d002641143e48f2b079201742e6848d0296220c43488770e6e015462547c986b241143e187110cc61a14348814b0a42) (ReplayFast.packedGroup 6 0x159c8414b9786862ab25cac5f71a8d292e029805114952e4e19e834316112e4630c846b0116424a5bfc08b148d224e6f0889319e52df66058d7b07ca35e259ac08701121dba30ec5dd0072167c109816d82da3dac30e48b583722c240b38a488f3b1a5420140e78dd63c1c088824d06c60da408a88b519f61a8c3108e030f3a115c073493380a6015449944038a4e100a0b8c02902e1247e2bd901691170dfc44548058e82201226dc5271669113e26d844e915b064c7fd46ed875e247a34dc42511590a1e37682868ce71a6c339477f801e1dfa20bc481082d2d8e31386210c5a018c2bb44038e86100a076c52701d92abe34f8aae9583253487f46af95821aba59ac74317ed033e0c780ce80e31464038461f88ce3c9a163c2c705a6241a222c445043a187a568c371024903861b8862f1f7e03845504a8f8e7e2cd2523c40f151d247e2b4857515a11726875864b0d79039e52385c9123d038607380e1012518ce1d783b115090496092863296af06e45694a8f88ce3bc2519c73f0e8a28ca522ca45151d2d066028db296072c0c5a0873917252d5611b86389653019461c4a938c322a4a593c6451ba52c8e3168f148da31a8416f86d096072d045ca4a6395e22c540b38a6288bb11740314a45858a0b3c5224b0196662bfc0dc8ad68eb31a8416f875886ab1364233835495f30ed46e44af78e7228b256dc69f0d36129256cc331065a2b7a56ac32d064e2c22568c62507623d640314acf84c6096c51d4ac9963e29cc0b38afe9587131426886ca8e13173427a870885cb0b947954ac186620c9c57149f393e61ce439f8b1c93e72c8c3a28b1e93e326ec3a289b48097012c15d475193e20ed44f9404b89a61d440254ab9822a0d947084ab78796119c3ed8e9c946328ac3a28a30941f0ed45074ab596360c84597479d84da1e7213bc27703a52ace354836f207d23961b8835901e6018c4724a95952a3072551c94f1b092a86398872f09a2438254ac36909a23bca44cc57f11312a4e0458220951f2a3c4b3489b8762226a547c2c312592a366218f148f3b182c2e486568e23186423590910e210abe5c8873d172909361b48fb4848f1e740da416982d20aba024c1c10a963bcc1268247098a134431581570091220e2e882711f2d164e23f85370b26220a44ec89d1f192a2e7038f1495131b8c40a4a7f86de22743a64a1594fe285439d8b528c13180c30445a98bd616a431c4a8588c6018a53fc73f142929f60e281f8948f406c0da42d785ae33ea50acb570e8e2e624cdca1516fa052c4cd4a4384d63dda22cc6eb08b128565218e6b1429290e09e899a826b173c09a4459822a152c1b48f0708b219824fbc31f21c927662538eb50145274603c82fe939f0c7478949cd80f214724acccb11bbe07946b042119a9a084466f4957938a255c4ac49cb9316432c4c249ab96822d424b4ca5312c3295439b8a4e92bf257c3a3873f1605257e57f873d15f525665288a4f0e7629524abc7470e7a29ca4a9cb29164a1cec593430b8a1a0c2a03dc5090a1a01ea4a7c94f1ac2079c642494f83ba076c658494d875e0ec422d8062929325244a68c8903d2327a4a6c1ed03ce35d24a4cd6f193207ac6d3493189824442494c2e91eb5247e2e1857690cf149443346258c62018c31248e791ce3aec4f1833d145d23ae3408f64896312c44758caf03ba357a475c1e703b6320a442c18f18d1220e28b8fe10dc5077e44181df11d6077444248eb83be356c0f38c8083bf07a40f581df18ed23a61038d1491cf3aec4fb48e5812638823d5c5630f55238e34e910281fb03f43bc48e180a62702468c03d0f12027a467c2e700c9232628b872908c50a1e14384969177022c39048b58dd63e32391c32d0e4522ce29386d90e720b4c34986691d5e3c7a458d0811162052c09e8a0491630524840488b9152247c45843ed91160fb454948b1859e0b0c4b44459898e1162457c4f50d3a3b12455c0f906d63c6203fc07f0dc619aa09acf2b04e204d43694457847a00f422b88aa915b160c01383b6915701cc04f48a99152248c48f892e915322a452182cd14a122a6162891f148d06f62ee8213037919ce33984968c6b0bac36944fd89fa40ca271c29d02350f8627183e109ae13744d841258dce1ba431a812491434064679489f986e30e437b8c3285f736f417d8d96913b1b9c3748ba902490bee17d8d6091370ebc031886d0c5a118a3d7c7af0c39226601d859d040e33e244ac5951885224e7018d329123084410b8d2e911b302c0c98d7c91170b4c1f6893682d708240b547b5856208fc80c42418b5609040c2416b83120a942cf816a8f271774426859b0f261ed430e484d84063fe2361c3d900c919ee33d884d0d862d623d3c3e70f4d222628a8507024112fe25e84be910f029c000461f8b3e3fd47b5861e910b076c65548839106221463881e3191522160f681e51a7d220e6488d4503c235fa43cc9a1169521de24890cc8cf71ab433d486f9a7637dc0c98c5690db004c00b809a8cf719ec426873b0e6a2d6a433c4d91ce520e641c8cbd1bca108c6f44851876a2e5a426c67b0e7e1cf439c8b9c907320e46f78421199520e620f8425198520ce5c1874316890c061b9876b06f100562ee821300da401400a81bc85ff0c0417f40418346010240bcc631919201629184e11066)) (q (ReplayFast.packedGroup 6 0x3ac0c28b0d068636f434c85cf1bb61ab40c388bf118206041368b5b1b0a14a4556889310ba217c6b087b30f460bf43b68b9f1b2e198c2be85f50cb60f2477782c102d109165738b59161a26141668dab035236140ab8636841b04ac001820d10b609145678d8504e606045678bbf178607fc52284f509f634cc5648ad9073a1edc41788cf04a2059c3818a70848b216c1758dab1e56198c867838704a20b144da899d13661a642948774841b0df410682451b55083610681a91b0a098412d87ea841b09b410642518292259a095c12b0005091641189b1058a2c6a095c33b0256090613588b082e3386c433412b916209c487e817102560d2c5dc8b56825743f40b8812b19e604f4367417182e2081e1a5845e82e3270c4f58bd702ce30e469980af114105365a28b51076a2cea070c28d023502161b8862f1541000e0a681091cae05340429085010a07ec070814d02e2361410383211b7a090404c8245047208fc6f08d61000634ca120ccf302e202d46c2420782e23614857810916ba2d145928b0d06723a9405a8dbd10ba218467987b30fc202641228aa7169a03340638b5b148e374c61c85290e0e2cec2f983ff0ca1000e2ee859f04c6098406680c70006374c61c87fd091a0f641fb83ff1b92376c2bf8ff682e30994134826b034e0df45228dab02e207fe4fa8065187201442e341718d5a0f647178299052e0a2c6e48de31a22365c32d8170834f2d140c2c93b010232c2042c33b029a03840ff81850d5e069c0a4899d12ee26d436e8085040e27d41368749141d02160428859048226920c2c1a7030a39745ae8b45164a0cf436e898504a2081c59d83c300a606ac61c4251810a2d3442c8241972212d43904207890228320ffc14d01c23c3c0c241a7830a39744674185861206146c283a70122224c6b081a71c6211a43288de10daa278a0d3ccf3040e38320c2c30904de09c44ee821f203235846998b01030a22d46b18a90830b2b8c1288adf067236f2070c14d01c239743f8836f057a1ccc3a68dbd0c5a11a43738d6116c606140d38dd30c8a18f46c287ed159e096c0ac87ea834f069c1918b2b08d62cb20d3caf108d61dba0c2cae7168a2d340ff846b164e3612070c14d030a019c094862f06e23a1c1ac84c309a213346de8aa100c6311404780e106fa2ad413488231b562b4485086510caa182c2c7848d1eaa101c0d3824881c33a9c743862f025226145868b5916b60b346d582ef01c209a48508b510ca217cc0764185829a3e740c282e1041b361412d88ce840f03dc10682071bc2090469942e19f3a061417088cf029225dc367826d043e283e85d89448d9f259c80c86cf1259283642c8dd293eb0194496817318710b867ce8cf31c1a399446784cf09a20b84464c62d11921caa170c149011626920c2cae705c2361444980c7016a358461c8cf30ab611a401e856b1bc206144f1c2091a650b8659289dd13be09b410f82e093bf2c3457390190d9e293a4eeccf3015232c24e0d0d91bb5157e2af8dc8931b17b42ad48e7838601ea190cad516660c8458f48e1829226d2184c3751b7a1abc1848b9315cd233e573814912b521660618cb086132ccc58f833515fd05360a683088ea326344ca455792fa015449144d589aa243402a89008a1f243c23a890c89ab01444704427884e021c57244279402022c4ee43c380ca292c61c437d91160bbc6d542e185c23582184c8b10a623b544b68e2d078637241848a0f17350c264b683c31b92050c0a48bb085c32b9c0dc893a829b05341708309084e1f0c4738dbd06fa3d9c53d850e884f109c184c26b0611109e3e188e71b7a0df41718f670752290c48a42e1829a0b842988ed51f02109c514826b1b0a0ea41738065018e30e2213ced50f6213ac1e18dc909aa14c42ab8f8113ea28443a886dd084e09ac6c283a9074e0b04173831f00ca216461c90d903322702213cdc91762028467980b51b0a09c4521864d00ca36f46ed90d9067a277a170c14d05c209ac19dcd85018232c2170cb5711ce36f41be8a2b13c636f419d89c305c2415219dc2591b0a0e7c6d582d51229053619d87c30676109c0a645c780a62972213d0d70d3a29ec7c88feb119e3e5419b8dbd0a1e1f942e684f5073e376c76184268a1f3fac0328c39027a05ce02a8992829b0cec5138915142e1a7486b814d0b9e0bb428782711e2e365450684ef02e62be4512414d93862f5c0a6433b8b8e2cd45e287b109860cec514c0a119e604f42f48a28966b2f142988ed50f6225b41e184c30aae372419d8bb1014233cc05a8d850c8a1cc4521c271073e01946d581011871171e5ab85c6919f3e7c3f8862d01422cd467945c7922a28ac51389eb0b8e0b345068dab05ce270c02b88cf1871289e7cf87f10c5a278c50f80a1144d171e4f582cd1b560b9c4e1889700a230e45eb826b06b63614092825f0b8e27543058a4297af270c4f589e3201a1b3a095c12b1b7a02d404382511b09289e0458cf2941f04f45e349f59432283c51347518ea227d25e3c97f000e261a514c955000e2572508ca1d14520ed45084bb985c60e92449c1fd0402080c44941d7a12e075a5abcbb9000e3e1a57dcb2f16ae2bea5dcc13d13392ec64878913076a24322afc55f1bbd12ce33484b2975304f44bf4b9f8a521c1a5cdd02113fd2e661138ece8acf) (ReplayFast.packedGroup 6 0x9141ec83f5018e2f446198c35061230b434d85d9084a160c3e04245852e0c7424684a9053207fe10580c717a230cc616824503fe10941318b488787162c24184810baa168c2b785a507560a3433d437d80060f0c1fa823582d608d41be43c38b16000c18e85d50b4e0df6063837c8773296c33d43ab913a1cac4648a87047226321becbd118662fcc60f8c2d03120e5c2128a4c86e32f44619842518590d2e5e880c500010cee0fc81df01ad007e00181b10b1617442e185cf0752007a184d10d17a10c1e2a3823908a60bfc2ad420d841a26da00fca5b02b60c74329815701ae077c4a48397003e120c298906d00c60c2418386b3168e261c5a98b3d169e020426e852500a61ea2184c29d175a390c742800f03a90c1e65781eb1bb9007e00f90770cf612342f685ef113a1cac31b84cd15d208e423143059daa019216cc6d3098216c20ccc199031634aa06dc49b0dee036a146c299041509ee2288aff20262bf2122cbe703fe30dc616849b14d905460a88a6f0e8a29d2106cfaf136107fe61986f7186d06f68088aea8303060461881951b4906060cc8197183d05ae06383dc82a31d0c3a38a7080df14e4182405b875e2a12024c6e317d1007e246867b20ee437a001c33b000632c4322837c80070cec00183fd0301000e6f0833b0006377c00f805b009207646ef85d9083606ac813905b069238bc6ed85650af216546998dc90b3617fc6f18151075633cc01d821d00de06446d5829705160a34688406f82a2166c2ec8a5922261e1440587f70cca17e202dc01f03b237846ef80491872377c19d800308360d2469981bd1bb615ec0c9806f196207fc02d816a83ff10cc106405b86762efc5e1805a837b0cec00181ad1c5e193421d406f987207fc6e4401f9bc2377c19d8003083609146ed891f103a20843c58e39003e30e40378d3304f635840de806d196109ee0d5853f03e216542cb891d1bc637240c882d91b560a5c688406f805a06ac1a48d6100de2fac679401f9bc2000c20d891f104a1d944108e39071e207401b833b177e2f0c3a98dc9003e34cc0c988ad04f63fd46e981fb21f6086c6798431086607c46de82ff043d007e19d800308360d246b08cb100da007c04142459bbe378419d80030836162c0d68cb1048a30e4813853f1ac201b41838d33037a1e443b28083004e37241fd8064860f169c132900e848b0cec6588de10006106c00f8245035a162c2ec834903e234cc0b2891d1c5e05442cf8031031e37246888dab0756160c14c828b1bc60a366cb82d90cb61582122cd6100da020c3b0878b00de407c67981a521f5080e1ff8064822f00f4039801b000a20d408b82850dca08e418341ffa1b21d4c7698ff682a70fd418e4003996207fc0018dc902a6163c10183f71ba60f0c146406b88120f440354203996230e40a9834b030332c41228c3882d7029c6794153800637240ff8cb11bbe0c241fb83c50302376c2bd88270cae165c29f905b1ac20764072806d0bb634442fe80251c8901ae0728e4280b707c411380730609000e0ff83d919620c24016806b1b0a0dc46ef859108860ffc6ed857f0006076455181650bca061c02d819f035e1854240863d1a6636ac29d80631bc2390c7fb82911022365c01b816a800707fc18483d900d632c46c283711bbe110c1ff8ddb0afe119401383ab000615f46b0815300da0e1c290863d1bc2080c2ee859b109a1e4c3c7838f1c7220347fb85b707721a5c0cb86670eed15f62c8802d0bca07d430a848102ca14ec031805b1cb1110e6c28cb1018a374a1b8c3d90302160c34d81eb0cb203141c380ab104a374c0368cf306e23582035c30900d6377c1fec591078707dc82d406b861206ac0ff83d9196206040358dd307fe0ff46ed83c303b2079482d8d610b2a1a341a48de3133634cc24d8d11052e36ac1e481911bb229921e1c69b0cb2209448f86451bc101ae03581d903ca416c6b085650bfe02b4679406b8d3619644128583070e405c036806b1bc2358467983b783e23f8a1c3c0270ec60eda1bec0c31ba50dc61ff84571bb6247c6f0434b817a3612191c1ad064342640b24309996202ec61c41a7834e046a170c29707910b16016803d1f9206cc03041ff996207fc0608d84851b03146c241ff83fe32c4001854d0186374c322848d035600b40308043007a118c128c5091e7907fe6588c3903fe377c122c64b041b02fc6e941ff9872000c2a680bf1ba619343228de103fe110c24641ff9bb630e400181ff063a37220ffc5d90b3615ec00f842507ce2a0446587bd0cb21fe43fd88251032186c2fc85bb0b6e1a4c291819b0cca1dda0d3c29d2085060621184251ba60fdc6e440499ac20794658400380061f4402441698ea22432095cb0d15ce059c52740498256000c3a7812b00062efc0b490af030201240d34181a15e0d940c0820d03fe383c6de8aab177e433c02488e1065a2c545488b17163a1b644ec404984ca0122106c37d05de2c344c28a4f059236aa0c2c3d90919060613490af177e06045a28049030906066c283651b7a2aac5df80490e2e0cb41308a9080930d94376810f1f4621c4142908b012601220b4c12b000605a41a790f31f7209bc07086ee82d304ac001820d161a2b9c0b489df149e33cc0b3808b03fe34cc5a6901d1c4d05a6573824510b62d745a28b0d130a))))) (q (q (q (ReplayFast.packedGroup 6 0x19046bd858b0bd6322c52d867b20ee18b473680ad058a335a024c63100c618bc315867b04161654024434b9c6e0d2a1cdca1d14321cd450d434b8282000c00f834b1fbe0eac2198d830b2a0e6c08d4469971e2d3c3a28b8a88b302a466b44339afa35fc35886f7173a053c5af43ab9fbe35fc32085d11af606cc605843307560cea219c31d1af2107c1f2842f96ca2d9c3a08b6886970ee400141c7838e3b8a065c0cb0695050652d81408787257c57641598a16425a0a3c52d0da505060018159028e05041e143f5a08e18dc12f8a388787054c32b8487073333fc1c5c59708650bfe34e88af05321f920a3c2ff003e051c001815907160e4608d82e1853a0b821c5c33b0c5e1734316869d058a01940b542ff803e0564001833b028e189c2f5862d00c62d0215dc97f133a1d144cf41478f9a051a0ffc2ff085d051e001833b02b2007c1c886570732122c0b68147086212040ff84f5091617ac22c83c30c7208ec1fa838b057625a21e1c4f5078511662f5823d08ae3c1431c41478916051c218c4ab104d051e0eb85eb168213d478281af028d0fd66da8db9084a328a1e2c3d1076a26aa1ccc003003e05641c887c30cae12347e480b507310e5e65280ab19d10e4619d86410b9e17142e68559062e0f040b683c507160e5c581839120ea08ec3638297159e0df459f84731b7d0f164d583d108ea3d0a1e1c2a1028d0d4643b882685430a6470442579dc638320ebc86311f223dc39c81d682773b8c09d41d790c6230a0acc01f00060a8412b833b07560564310862f0a720e9c1a881d682b3122431781590786035a1d5c5390cae10f42c585170a321054091829d0755056631680630c4e18bc2a48539091205440ac8b63188612544cb842e87870954574439981823172150c2a1003e095c310862f00060cec1cc83a902c20a2c29581d0873318b4031839907510eae31680630c4e188473684fd11390a86001801f04ae0eac31781510a621eec15080650cae0cec0b58e7508b211a20a8c15115d10eae08d815d073718b4031829d052230ea1ccc28b053230ea183c62d00c6189c317854916c6310c44e849513a210ba162c0a11e0e11a212bc7cd04ad0aee05a8ced031a333a100c20119a607f4667428385060aea100c20111d1032e06580bd194d095e00f80030cf614c43dd825700ca0b140b5823d06750b16001867b003e14c43dd82570542195c241806506760b14234816a858b0b14050816a858b1d3c17781810736294c528873514a90a862d0858b0ba9095e001801f067619ec29887bb0bd6095c234816b005a017c007815703a90a360ab8fd484af1f4433d41ff8bd616ac5aa41b18c8244820a8c1b104ae05420d8c2590a2506860cd819118163464014c02d2061007e00186530ca200a400f848902a717342e787cd0885007e32880290ca6007c6bf8d810bb2000c0a98d7903421b1c14b8d831a12322c37b81fe83431f0c1d486530ca2054c6bc8bb51afe322c19d8a5b084a05b48738f150cda15cc1d8805b0a160c1c031416d878a0f0a014c7cd0051036e14c8d8280531944329801f1afe36042ec80030052122423f84870886018c29c858b1b022ed40c385c3036606845448c0b1a3219ec01c8719113a42840b6861d0e5607ec10e8d3f098613442668e6d19ae17bc05081091c2900a63288653003e35fc00182a103620a5c684828d0052122c18e80651af212a414c8c0b0b12126c6c140298b1606c414b8003058a0a5c684800307ea35e42c1802905320a2c6c180db1ad90b167658430854319442c586531afe35bc162848b063a35e41cc85d500ca16642d38c0b1a32063c45482a11ffe1e143df8c8b084a1a6c02989268733194c162848b063a35e424180630a6235bc328858b1afe36042ec8bb5176e061c2e181b3034201246058d190072322c19d842500f20eac1cc887902da227485081fb13a21474084830087572d245c382d3133d0e6639c8735167a014c4c342c59ade0e6452d86510ca635fc33d907707560b1229fc1510a27293c0a88a530e8229421d5c58b0b820fd4621872b0ed61a8c1d58d83053a1d5434743ab8d661bdc5af8a7505862c82162c6510b16227438c86531b0217542d1848d0b4a169c1d588c91a3234fc1628c0b031e18721ccc651073235fa263d04b11f2230c39e88f4873306cc60585d1063a35e46b78c8b02020e64212897e82db167c0b64451a1de0282122c4c70a261caa00fc4f300060cec329801f08fe018c24384890ca20ea4001844303660912221c58b14b60dcc2188cff086700d425583c688631a1c33d43738a72145c765843f006203941e342458b1614e400181a10b86173c02482450cf61524850872b0ed6134426384cd1cda104c21f851d05fe00d40848e1f206a0dca1ffcf151d960fee14e83c8803f007c328436d86da1e021fbc4c10986080e2d88f3e803f080c00f43dd81120d52101c1b30406194a1e8cb3f16750f161e28b850e722e0a1e2c7450e7e2e221bec37d0936371a1e1cb4916961cdc5a2437d9a1e31942128d0c862f13bc29a89ce848b000c44e8235809219ea00fc4f3003d07fe212802709360c5a00fc3a9048a1734122801f000607fc11a43099a62349c24d8d0283ff0c7414b86c90d8e12b40ff4235803e000c19d831d046a000a122c01f00060cec329837d0786) (q (ReplayFast.packedGroup 6 0x35c10b8b771ca20c742bc82e3851a0cec1be421781ae19ec06d862d080a0c5c4138217010211dc08e8c771fb22bea15dc003003e01a452d86430c8a0b8c0ec81f1057600b41b88dcb1b9a355c694838709c637421c3c59d0bb615ec35886f71c0a2074410878b071e19c42db8ceb07b239321b8c06506e20a342cb882708620fe433d91090cfa2d8a1b8c16d0c5a0bfc18b428d851a0dc46e14317862e11c45a1874716f50dc6146856081b719ec31680da857701ac20282bb00e218b41b88dcb000237346ab8ca71b7e15fc1f3828d00da0e1a1b8c371194a02fc616406b875a165c01a831d104e12bc276806a85770aec10a42e38006007c03482e304e50dc619d8a56857710141b882bb06fb2cdc5b2874516d10aee19d82bb1b950cee1f183e518610b8e71780d714b6190c0fd82290c5e15e40b6807106fa1622108c2111a390aee00081931a51085e6ea84231951021e33d862d05ae022c043842708ae11a2107c1d904e501c622089610e8a1ce4539406994b6007c038827104de11cc00f807104e209bc2798e2f04d6000c327806906920a8c38290f3041e0a9c10b8b7707550a9e82d85650f12074a10bd0c304f6085c05480bb17b9086e5348a670e6a299210bc33b18d9083e2ff90a5205901a6327801f00e209c413784f30006035c1358069041e086c72e82a7042e0f24171829d2179085e13d821701020aec043839a857733bc0f28cd2842f32b463b821718b90a9e06e90a50ac60592107c01f09e6000c1228e2f04f606841078173073e046c14e82a705763f446ec80bb183d0aee106814b17010a9e1b890751bb22712034cf9f043601a4336839f07fd086e0bf817d0ac600240b240699f3e38bc06b82bb00d2086c82d85951f3a0a9c1cf855b1bb23e1a153ce2f19661cbc76582970ab60a9c6ec8ae08577430c107839f06ba046c14e8f871f223764864421b80d214ac2ac8af514c61d045794173805a2faa038c01f000605cc03881ad033a06a4136821b0576091433d42bb84da1c140d6864f033a06ac2a48489092a12a483b84c309a2133439382bb08c601342468407006a209c70f887685771d2408888b08437035c10d824589c60f2210dcae90b4202040d8ccad18da084c63b407182e6007c001859b03e201c433d816d037a10c40ac864d051a16646e14159872219ea038c1f102b219342c5894d15823f3c57481b100e21694815407195d20684038811b024200c406185a1095e0a346554159a23a193c122854903e214fc57485a3077205642d2900d09f60f14219848d00a20aec1f9821a8b4b43dc3b5421b85de41d4403888b130d056610d81592031168e29f81a1023600c42d085a301ca209a2d1cbeb06e1168618b814f168e1d045a443718ab20dc405d8c6c8b3705cc139801e8b33193c14681b10ac3108465544738b160c820b9c01f0006099413480d71c5e02140b6856108e605cc1a482270b320df40408ca48b330dc42ac8c6d014e333a0b9c0d702da11cc71781fb0af20df41b88589045a08ac45881731f6604e22c4c55900d10df633d8e2f20b6165425583c9052e0df42becb03135515e66e18ca503ca35522b0c64d204e0a341b88dcd017e32aa2acc21506e2064c6ea84251951021604281291161021600f800320ee156404288b080d334546968c6d00d2349a2adcd4d1932369c0348da08ab308c43978ecb0062037c04988b08a5728f451d8741147d147634e8f1507922ddc2d8889482b305643b5451380562faa27ec881131a3c52171c2e31ece2ddc231848c863305f40bf800f063112a63958a871c0d12563308e070e5d12264408a8a88e71104237c08121e1054e59f81530e722dca22bc747143d05ce02a8051167e05ca220ca7114f21cfc5294433980230d410b8bdc837b06f480a8afd0e7e2c1220ec21317e508566e08c2d0326349a107c41d042a34bc1078d5c883b354c6dd82131a490f16220817f0d4e23221dcc2450a921e0439884c309f5086e80c873318bd085610d82151a290eae231887d09190d2e1e283b516050cee656821d18b90c5e4198b80860f31b40568cce858b02ec617428d883a108c20f8ca4834306846978d15042e333a0d8cdcf1aae085c1098ceb034a34a20d0c1a11122084c67841a19aba0874669414195de11c457840db96da10bc23c846f16f1007e52d80490f86007c0d0804901b6195c244848b028235f40018d7f0a620c744b68d79058a360c2ca83070675068602485311c5a012406d86570912122c0a08d7d1afe007c00181b1063a35e44b682c51b060a646b786b7051a06845358a65076a297a146cd7f051a0cea162c6b10dee0c5c4288b86851b061c0fd857b046e08f468c8cd7191600ec053911318161adc0d78d6e836314c42448483091635fc18e8d790362019460583e7058a0a3418bc6b10dee2dd2162c4eb139d06c60d8833a851b360c5d687ab0c7106c62988fc70519036e00f81b10093012406d839082a72cfc5b840db8f9a050400f86411af635fc02480030b9a0e2c6bc841f20e6036c0a983171336190435e86210b8a16846028d8318760a444f640db82a605b2024c7cd0006007c024834b0282007c00182c51afa195c1dc8fdf0c5a0cec29f8ae90756335c04584690d6e1ac406d8d6e8757090c22b8d190326302a162c2c5067508d62638234858b) (ReplayFast.packedGroup 6 0x15dc873818e81230124091905d031606cc0c689290122084406582128367062c00f8049024641742c881f704d6192c0b2894d0012002c17483c916ee01a404f8aaf1df216c4602418b803e1924030c647017d01260c5812300923c5428b802d043606cc0d7851d11c63c2402d4049831608540248123003e08bc01e81d7005a01840a3802d007a01840d78244828f00b42c881651fd22b6c0a340618b9e1734030418b842a0124091818b031a0cfc104422f8402092c0de420980e23c541708eca831f14741fb82a0831708540248123003e16442e786470b9a16fc4a68a8d00e205040c782970d8e1b24104861102da0c745be84ad0afa0d2c184818b1859082614b807101ae38bc5be84ad04ba15f44e581b100ae08220ccc5910c1e43a40b2418d831a066468c4215a08a048a043cd79084235ea024c123003e01242c8869d0c92192c4a683f70a5a1472024c01f07fa0854117864b04d206f404380c9009108be0918215035a06a47ad4215803e0ff40fb81230b2219240b28e2f0c960034202822f028201c410a833b00020f9c6e5422f8b2218047a786811c920a2c36584c10b623aac3718672833306340cc420983ba30020ccc19917e5048e1a887cd024506c66328ca5093632ba0c7c18f17e634740ca8d18819706c405e8086817f032c6058c8b017e35ea101c5910c0201fa091c3570642048c38c8351003e091c83b822f0caa08242c886110c0a39b4101872b08aa310c1e7848c84130d4400f81230e320c841ab8247045e41dc0c385490b22035c1048ae915a20dc4016803d1c3e3dfc06b82090c2a175c2f185e110ee2eb4258837304c208d40408fd109f10dce68c8d811afa167c3d7874a86e3091c1a8801f02460c841ab80d704122ba438c822f036a41dc1b8422f830e06cc32380cb06e608ba123c01f06a2048c19083570b22180436f884b1d6e3f4c031894d0902191c29d8f09048d0d5e09183510c660e1a190c123003e16441ab907706fa0c8400f437d8c0a39b487b872a86af18043078fdb1095082610981b103ba0822091c01f0cf6183c1a88123078618dc10941238cf60d441be84c7024600b401e89fa82470d4400f837d0246131c1ab864706e206d21c5c0c717a10dc60ad8297051622c45fa809286af007c33d8601098e16441b886548247007c33d860f0c02131c2c8816512ae0024018802d1d9619ac09182990c8e0eea1a8c01f0c960e2c138826906ae0d4402441238a7601fc09185191fc22a0a1c5c01f03ee0c862c88320841334541048d5c870f007c100824b067a2ba21bec20104960f0a101ce6d04050dce69f8d810c3a302a183ce6d060d0dc62e1807e86a30d441abc3c30b922ba2124c5b10cfd024612481fb01223fb21a8c0c303610cf675b884a8427346469f82131b0106060c08d7d1ade066c60540b3867a2d72034c0b300d10c5e35488a6860f428439540af815e13fa10ecca918ba3f6444c421785fe302a0b5c67b0c5e2ba2057c16b015e335a01dc57b00761adc10e91128167085c05f80b318b9080610088a485ff02ec64542bba01229dc3a082ba85c714fc425895685771cd4539418d911a06340c58c30831f063c0c58189183d063e605818f1add0a9e0648bd0851b13bc27a80d884f7143478d423596922d143a08b46845f31b45f980bf1a5108ae5a58b450e762d1a10dc2ff00c9084651d8a3f0e6e29020b9c3570d5205ca0d0c22f045619b20c8c58b079105ce87b872c810b300461981e517a101be73c8fc6809334a46ab82131b9d007e024801f00de06740d0806f0092067452d801f000602140b98645090e0e6433d85a502fe158c35383730e5501be00f8539009206440f8806f04e209ac7178705087d01be024819103e2007c29c8003010a05cc3828487087e0364155849101ca1dfc0374191803e01240c88271034309bc7178cfe8323000c042804914b6007c29c905302e619140d08ae9090e064478a838b1e15068622881a083230e6433d417382e6296c29c9065087a10ec32785190b2e048c14e829705220f2461d867a82e714e4832864d0b1606b421e84430a2e146420985c10b9a048c83d829d046a0a443518496810b012452d801f0a72000c13282691c5e10fc21d85190c8a19340918085053a0a5c1e4867a82df01c4336853e82a72ddc728414182a60f42043cc01083a30d2035c8e5116101a66178bd1015a2f7200fc01f000601a4322806b04e209bc13580d7010e373465381e51aae0edc153888719d5021e138826f0c8a190c52d826b09e638bc146808720b605cc153859507920104321826f01ae05bc135827114b6064431687990282084435b8f86832309ec10d8307032208420b7cdd51ab2079465440879c5e101404380db867605ba043c42f16ca2da41e487370b2a2dac33b8b6280d7000c00f806914b6190c322808700820674121806b01b6000410bcca7014e33aa06dc405051a036c1be816f9b820fa461640db880a0b8a043c003003e01a452d86430c8a0aec0c381ab035209b413480d701b6372c0008dcd1a52329c6d180390af607942ce86b7222616e46ab8811076e3f5c01b8ceb02de021c1528f2b0526325a06dc26904da06a40d58a5b0c86191410b85eb1fae1c140e9801701b62ddc7288b41063a189c146816c81b7043c33d80db0a921bac1a88404842f))) (q (ReplayFast.packedGroup 6 0x26da101c26305860e72100c919000e267a0ffc80705922c3a043c4b3010d07f67718dfe816b02d45e68844816b031c05a80c11791071e0e380c1018e2f3a0f9c9bf027a248a0ebcba913fd06be0d79003162507460608bce835f12e40d741c7981202ec64441afa00e279a0d2c6950f0d068e8448912833f0524484419982f2063605483548303263c75a84a682f314943d4416f829224420acc13d140d049640388a881bb2f1c48540c38292246a048c149210d021e293897480eb281c09e898680c305240a18900809305240a189168083014402a8994805f4344497402992662982001c003003f007c02480c3008e00a40d2822d00c2068c020900f201a16bc04382730c96183c01780750e6619ea043c049005201840d180c3045a403c2d7900d003e0104325807511a23f8428c8abc80eb08b40508c5f00ea116a030c01f0052016e32580c48053012404880290092030c0488243008e018480580dd0b5a40640c6805b07720ac40c083ff05c5016e02480c300b602440238061201640640c6867b00e20b7c0c0405b80920244061824300c2021c06e856f008e402c02d40618092030c11f818d0122090c00f812502f20db40ac867b02de0b7c030818082b3007c0c68159001a06642634159803e11247554125803e030c0248591047e063404880471eae408c2b7812502b201240618091008e408c00f8591047e3d5c2b7812500b713cc0c68091003e183c02d418d8092030c04883a90f6a0e9a06dc2eb031902b606d80ac831f07d43c6418d89c63caa048c049033e0242017c065005e017205cc5630171030e0618049031a068c014418d8186084400f40c38092030c01480ae82a30174097c02b0235030e024819f015d02e62b5861480b7007c2c88165005a06044ab807111d6180402d4087862e212a02dc67f0791012605c8087003e012431e86bd0c5a18bc31f8591005a227402d80a106ba04bc0b2821b0c1e054464580c31af504be043801f009218f435e8591113a016c317862d014204bc2ef8157034e08aa0b5c46b08ee2d32062c0c501860a9a0a3c985059a2c320a0c5490e5207fa091ce2106f6071c1ba40c5858a329a056cdcb185e0f9c6df402f89ea00bc200405b803e012431e863f00b603140564087803e021c024863f0f99045e02184008197077465340b98092048c00f4087803e012431e863b0c7e02e408b80cb0c1e184433d81d7037a05b4091803d03ea051c56d81af0fca1b4c18e814109de021c1a58d2703fa3552091c63d0c7e02fa065c0b9003e012431e85df024600f42c8802d02ca05ac33d81d70c2a032c6d9416b803e02e4091802d007a0664263868a8247012400f863b0c7e0634091816b067e01c20b5c01f0406048e00f80490c7e18ec0c68957036a19ec14c8122822f02e400f80490c7618c4031816b0c1e19ec08b803d005a051c56d81af0fca3c220b5c0490c62018c31581fb003e177c08b8591005a05945a0807f02d5045e024863100c618ac00f863b0c7e177c0c685910c4a045c10486e303e5045e024863100c618ac0fd818f02d5021e0438c8a8173007c024863d0c7618fc2ef80690b22074430781f50c2219ec100816d1c9206f431280b9104e045c27a852d0fc9074600f8591009218f4034863b0c7e177c0e8867b0c2a084c0de820103a609dc00782eb1b6606d4065c29d0195084e0e8867b003e1644024863d00d2177c3158213005a2d040b2421383a2012400f863b0cf6177c31e80690c5618fc0c68209968201c20e8c01f009218fc0e88209005a06641e1820120e21c6a104c01f009218fc0574203a13206620f9c67f0ce60a2c74941d1803e012431e80690c56063e101801e822f05041a583971af102e627786750d9501a61d783b108b9016e05c8c5c8093012400f85e5022e01a402d90c303ea43141ad81d080b7012400f81f50b2201a408b85e500b607cc0c786150c66002c0b2820921aa061c05781af0426085a115cf7f0c2908262c3830683e7016c0f9907709fa08e433641f38bca39b47e78a87135d063e41a8aab000902b666b80ad1af5016e19e860f068e005c1d8805b047220d205ccc8b0172329a091c2971ee9045e034818f1c6e063c09180690092007c2c885e5022e19ec0eb8e49041206bc0f94209867e19ea08bc049003e07d42c881230bca045c0cc800b001a20d40028e490412380445841178092007c306818f030e048c034865503ea035c2638091005a3f940d78117042e020410ec22b10f21cf439f8b80842f322c636821d1949024610b80910715063e09180690092007c0fa85910bca059413b800b005a00140c6818f12423d1c855828b05320aec73c8dfa831f01a40918049003e07d42c88165005a06340058005001a0aac03889570c1a1a046fd8507031d07ce16c8b4080d3007c325804903e60ff40344215801e3d7a109c0c108b1084632580688413131426782490d9501e62298078836714ec827418f803e0124091860f015e01cc0028e2b12ae17943038e490dca1c2c33f85b1021e0f4c4e6418b83ea161c2f285cf0b7e39240b28577180a002c14380048247007c02481231f4e0182091c049003e07d42c38322818b03140558cea819714e472d40918182085a024c01f01220ff43e6804881230124091801f0b2202443368f1521ae0d742f086e71136) (q (ReplayFast.packedGroup 6 0x5cc03488751cd6053c43f41a582e601a4147887482e71f0c03481490d2104de20c886d026e118a0a0c64b0c7e253209bc63d0c8a041204dc64d0d7901a63e4826f0ae6005c0348105124242aa034d04504de018c2a38573075e005c2b480130c2a14e47a2810300d2026c0848fb9092504d64a78d4919290346068888e820b077c0fc80868207018c23f8631129903c60a180d1829e225a05bc393003d01a6031847f00d1021e043814b01a2040c05b8f9d129502de05b83d081af28dc1c6844e816f02dc068c93b029e021a05bc0b7028a021a05bc0b71cba034205bc087028a02dc068cabf010d02de05b80d1026e0e8a068c0d10ffe20bc07880d7172e0414857893481a3021c0a580d7010e3acc05b80d1021e021c23b847110d624f449f83bd128102de04380b7029624e205bc0f10d32021c26b851f01ae0ce47db8471010e052c4a080870a3e135c34c80d706723edc23b814b01a224fc49e8417010e147c26b869901ae0ce47db80b7029605142328ea510c21e5c42e8e1b0e3214e42088e231f56185c4818935026a042411084f5097e24744a3888305ce0e8c32e86f10f36197c13f41359c46185c7d5808709ae147c49a886b0442247444185d1026a0e8c23d8831128d03c656e808681a3021c0a580d101e2021a068c0d106fe021c26b851f01ae042455e8105126e11e42a787ff100620bc4048ea51d4624e448e8309069e3fca082c14b010d0346043814b01a2040c0848abd06fe021c26b851f01ae24dc23c854f0ffe20bc75289391f7223cc1a78a7b061224d477e837482072b1c04340f1828a240a068c27d010f035c068810501e224ec081817307a219a4293811b01aa021c349879b070e161418f82c10b6a0c241d0408781a205cc1e881050236035441487e70f9e050408180870a623c0c7c0894b158a21ec565417381a21f0c4a380d10f8605cc197414181a2040c3e184e509ce251a078c14301a203c42988a35028105ce73580d081e703cc0498e64828314c471689d681e3021c07882d3028205cc54f813f021e03441e880870a62041406b89db0e9e047c62c8a9682e7050407880d107a2021c2988105027e136c4ed885702121fa4583811e828303c416980d1020a0f444598383089d03c607887d101a103c604380d1020a252c49c8327061e0f8a043c0d10a6228d40a080f11276034408280d702e606944eb83d105a6021c4e38695108e100c06a8e7d1391021e08283d101ae0d8c4e4830f0db6021c6d582dd123a16d408141a58f8603420b9c14101e2449a0a0c0f1127603444078531020a0b5c75f8939126e25b471683c5128e0fb43ce40f181a2041414f86db12da0f1429391210206311c3e180d702e605044818ab1128e24dc2a18007020e0cdc34a893f08fa03c44a0414181a205cc62387c31d22034462387c3065e03440b98c47028204f44e3414181a204144b683c50cd20a7c3d884c3097a14c406b80eb0d2a37f44238209107603543cf811f0a32146c395872d02820c7c1ad81a5055a1fac0b382f7123a0b9c6a8429f81a214c44b28c470f86035c54e89c9000e3c0c54c40d181a22fb44a240d1928a03442368ad681a30e7456983f315220fa41d1894501a22a6c06b813d053e275476b83c4873b0fcc548894501a22a6c06b83f515ae3a9442f87730956046c1e280d509ba0e7453d891c87eb3e7479a43f3928a397489540d181a225121f4ce711e690a7e3348f7281a344ac5f688a301a109fe06a829e846f300c13f82df046e0ad21f2c523214d0f8e0828a3707a30fac1e2c3c5159a303473589d2878b052c4a143b983b6318424d8c7a876f079c0f08d05093635021d5c1ed1b210e9e4739096873f0d0c5c8439d81d643e20cbc197189d09be13787cc8737148428f899a841b052c10640f181e23ba21bdc37b02963e0a1bdc37b13650e6600f8dda872f366417b8d648723007c6cb438f8df631421c5c00712a90e1e34987351ef90df626e84a081a30d3c068811a86f7051448c4375868634da1b9c6930db21cd433490a31e3d0dc600b800f001612da1b6c1eb1af50d5e0b08a7d0aed0d4618f879a860f0c1c427833e869711e459c434797aa32840cd8cc6841b15347c2820c867f1a641a1910e867b058453f433b8e6e2c4a195caa9053d0c8e4c3873b13150bb61b08115180639fc13f8e24859f37646d541479046051a0a0c23b02810b361768814845b119c11641a5859a06920ffc2cf03fd0c860ec83f4862f15ec7fb4309923a09c449d42ed9976164a09ac2ed02690c1e1a18a9285c7022c38840938132018c04941538ba6054a170c01f1b0904b62388b4281e303c4247810709b20f2c3f785030efa111c09642d98a1a39ea162c14b029e262215ec2eb0d06172a15dcd0b1b12126c6c742438e66090c15e42b796c63b2c78a42b1829226ca153c47908ee2cda150c40304ef3ae44d44273829225da131c5f71991091e235824684bb1d0c003424b82922432116c3b50a4a08b2124cab70fa5091e253882b0899091675a842c82f313640bc423984c63a6211acc4117aa1094629419989ba014c0cc422f8286243a116c3cb105908ae3e2861f0fc61f6c0548a46843702045ca421782862432109c7431231084610889b90e8626ea108c73d0e7226da104c6690a4e3c7c15b8fba835f0cac0d742018402) (ReplayFast.packedGroup 6 0x1c4a04dc09b1cd60242055c355015605e209fc143029214c43dd8065013639ac78189191202143c48684d505a208e4625864b0c8a120c41f8c551222242430c830d04ca241204dc5311c5a39ac02487390de639ac781854d0136001c1f5813f1335026e0cf87390de614c43dd8e6b0e323c0c2a6814902d20844487809b05c621740b78e1b09061f143b48912833f39ac02481430d2639ac78182c7033e0524484890f064e423429481a2833f39ac187819e858f39ac29887bb0e720c2c0e08149058e1dec489430b862609846c2826905a3135459442c7871e0b1c2118906840339ac02441a383461dd20ffc50b061504fe199854d03fe04fc10041ff889e28dc168831302ad0496092888b115207fc4c3407d8bd201f4482442f9496155a216c42d213a0c344fc442d86260c446cf438f86be300a1c5c89f07160e3c62b438b8df21bfc6294211920a2574108838a88470cb4227442181c6037c00d401381be038c0094005800a07d220fccc103d2323a15fc4c3057d107650a8b508833030482c433b96220cec5864417940a1cdc505441381763062203c477206d0ffe35d8a03028a2d421fec227044a39921fcc97d029e264a116c743163505c6424822d0fba1bdc0b843f781a6006a09dc1d5022a04ea1fac23f02650fce2c8816506fd0fb633d813485af0a5c1458bf481e70dac07941d983b20b5a1d3c1d90acd021e1d38086801b003404343e99f46021a1b8c371010d09be137808686570cac04342ed83b20bb205cc1d901710ca6194808687c70764812431983b20c62091c123010d039e073808687a32ae404343c583b238ea002c1d90009094e1298086877b076482d43b983b224821dbc1d91c0d0ec64398086843f076410f43af83b21c121d6c613010d0e8e43880868743132c043439fa0c6021a1cec1d9204d0a8e0ec82a2870f076471741f783ee021a0afc15f010d07d60fa808683e307c404341c5838a021a0e1c1c3010d055e0ab808682cb07640b241cf83b2073a1c1c605010d09b6136808684cb0994043437f8c22021a1bac1d90c2907560ec81d486b7182c043416182c2021a0e0c1c1010d0d5e20685171d3e10b2198c331010d0d3e00f8daa868b0a4c14881b08683007c6b0433d88d62e4425a88ba867314bc38a433792f20c444db42bb973a0c4459740418082321c0ed8c728083079c0f08d3c805f010401741c983920aec0f381e91972332424d8c66836312c419b8d7103620774683849b1aa90aee15d81ed102d0cde1db83b9102d082e137811b01c60a740b285910415012e26084cf099a012a0e4cd71036207ac6878dc309363772006c00d03910cc60068356865f00347e54329801a0cf20c5c00d0315048e006812284af003412b413b801a04ea184c00d15190b9e0068b4085a7003456840e7801a039a156c00d18750a7e006860880ff003403f428f801a392213fc00d115509f60068f1884c7003444e4253801a1292127c00d1d5508fe0068ee284430034745421b801a439a104c00d20f507f600689a683f300346bb40fb801a03ea08cc00d0231077e0068ed083a7003437141b5801a154a0d2c00d180905ce0068782828300347364137801a310a081c00d1c8503c60068e1e81a300342bb401b801a006a052c2d506e5023600681fc80d319bc4d94063803e017e7c8831106f500663078086802f1a641cf40139eba00361f580630e3a017c03480630762003483b80130032005c46388c5117a22e4334871f116e206c75486170119026e1988ee0811b0064009806900be003483b85750ad21a3c03183ad1bd602346f8880509022362046c3ad00d2017c00690770aea15a43478deb0842333200bc14f00270034009853900d223d402f808d1186018c1d688730206382c04387c704a6005a009c06900be003483b88ed11ea023446185750ad21a3c05288db0dda1f1c12d80170026018c1d68deb083e0ed46f8848111a5005e034805f001a41dc2ba85690d1e05046c9401380d2017c00690770aea15a43478df8801b0064006805f002601a447a808d04de021c2ba85690d1e15cc46d861501023322009c8f704de021c2fb801911b5003604d801304de15a402f8063001a0ec42b9801701a242540e980190c2a1b0408240d180320344137808700be15cc2b48615026e01a41d688ef01e2237209bc479026e0d044cd413784de15a402f85730c2a21a404340d184de021c2ba80690ad2017c347857311aa093c00c8615119a0204131409b8026017c478826f010e018c1d685730ad2006430a88df0102026c24088d7076a32f204dc3ad1071006603183ad076211fc387401384de021c2ba80690ad2017c3478063075a00341d885730032005c00980d1026e23ec47883450e7605cc40d8b630c2a237c46b90c301020ed48178cb70136041209bc26f010e017c0348063075a0ec42b983af0ad21d0439b88ef11fa206c7a288d511ba1854078c08120d5034602f806900c60ec41d788f511da23dc046834510363d1435e88d311b6119410d405f8fe6017c73880d100be14f473880f0826b04d455140a580d223d4194889680bf029429d8063001a0ec400c80170ad2004c137902f146a04dc13590950c6204144a686330c8e05947bc82e7047e017c0da413780c60ec41d7813682e7018c1d683af0a6e3d1447f4069834a)))) (q (q (ReplayFast.packedGroup 6 0x3c0c0ac80dd0156284a0acc02906ce028461c8cf300a601f206ec3cb17822ef47818d8504b602ac4f0890f04fe1fc42d9844b13d102ae29887bb1e060372048c0750a621eec7ef8e6b178a0f7c781854d015242740eb85f70a520dec6c28091000e28044fe80ab06e9037618e855e81230f7c73587c31e06153403a815901b901d673587c307be024403a83df178a39ac29887bb012202a47ef909d1e06075c37b8377121626044be88370fba386c4338b0a86ef0f7c5e28e6b01220ddc6f3437b805209b41db4377815239ac7ef8bc507be14c43dd8091213a3c0c0eb86f708d604f44fe805306ee13a41ef827f0fe216cc4f38e9710861afa1bbc3df13fa075c213835506eb25b450140498f8601221b3c1ab00c902467ef8e6b0f8601243a1809086bf14bc85940a9815235fc0608caa81530d7c0d58cab005a02a45f58cee86bf30cc05d8caa867739ac050433987d6209a191c63f0e550afe5ac814b130d06460b28297032108fe11f8f871fda128c43742b1858a0ac45ad42b5856a0f22019c0330ab90ad62e285cf059d07860f082879ad607b464241e183c2078c665427f80523dda13ecc27184210945e7415598a637a46fa8ccb1a720f540aa419b833637d2135c24d1c060442134c9cb13e21ce439f89b281a31894147817501a108064f9833a83d30a1c068413783d2080205cc0b906ea04dc310872a84cb28cc57b8a2e84930b3c137423f86f63e1c334823f1226052c21b42419a860784647423f828a04f44d442318a7204847e3810d000908a6413848501b105562bf8154844f052c0a7892282d705ac5a240b38d5e2b9c0598b2484470c8c4c2420f804e160c2128e4683d307a40f581e71bbd07a666581e9196107ee51887470e8628b20e9c23f04f905561f3859d07ca16f208bc02903a5029e10780298052099413482608053055411180a7022e00a473e82971081045e0aa80a704d2099408b8223044e0e1c13581fb083a162c3e182408053055413482650446089488282b505320b7c14b82bf014e1fc408b826b21ca14c47658339045200a404d87bb213a10bc1c540298a6215443dd864d005209241c58ba284530994135842c814f0554135827f014d06be2b281d4814f09ac458841d0b1615940d781550446089c114826904ca0e1c13581fb046204a454a812503aa1e24053427f973222c208bc387073a045a0aac26904ca09fc13581550fe2068429887bb00ca0214108c42f013600a6014893300a226620d0c01f12b1055613f826b04d205541088e6b046204941a74155883a162c2ca81af04d209941c381fb0f8622bc0d0801f00ca0552108c367083a162c2ca827f04d209941c3826b06be1eec08b82ef024a08440178c1e86bf09a41328387083a16543ef81af04fe09ac1af436784d209941c3841d0b2a1f7c0d7827f04d614c41afc01f06be0ddc6e48d1109360ffa13fc36704fe09ac20e816300d606ba13fc36704d603d413f811a86cf09941358e6b0a62417c1b3842c86ef09ac071806a84ff038c13f88b086cf0e3c1b381ae84ff042413f436786ce1c321a5c43d043908c61358269035e04a417741af846239ac0d7424185de049405340998c6202642304117805a019402e848b09e2045a118c26904d6099420e8377035e09042c58595158637fc1188e0c8483164433d82ef024a0ff47e642199d9608620d7c24122420d2c325841d04ca09ac14b85650a62058c0818e85001e07540d7434b883a1654245864d0c9609941358269069604940fd81e5044e088c1c38065014d11060d283c886ef3db420e41af86ee06ba0aacddf073237246998155187110f6235847702d62e2c39e8b8c880f11dc23a840716de1cf45b940a7814e10f468e8da520ea307c3d38da0814f327c67180a7184d10f60f68bcf18d632740aa8c9a887736c40f68ca088670524496429b8da60a6c36541af835e32ca211c5cd1e0110761328269059d0d2e32683c88017002c0b242a7854e40e2185c34b21c5079620e830b03ca07b46a6430b98ea078c185441d9a9e327c0f08da687cb204c3df80810ea50f7e2798dac87ab0f546fc86b51be90f5635b86b31be50ee660a8c0b0df630621dbc0650142109c2178bdc855f2854157841c87572ecc5dd80ff175d0e86040899e86e709bc2c88271059d0d7e00f8de2837306e463c40cb9aae032c6bd40ef81de2c72199ca710622292200ec3750a6a0072193c3eb078d0c2e6d381e519310b861f3875300461d7a163c0f107aa0b1a168cbff03c22f3a0e7c5311cae3f1c08681ce859f42640b242c78982131402642618236093e2c8803102c908de108823703da07846b34249986230e43588c36847317942c88374846f08dc63a81e3193d08de11b81e3198a1adc665423798fe1adc6424211859e37646d286b11b5101de1d783b700ee073a100c2e1075632520b4c56b02d1074e3128650834713d47b841698ae205a2025c4c90095029629380a4833f1cdc1f2417986be08da091c52706e5039e1dc826e817b09bc09140b184da039a055c46b076a02ac05e80b10492385a0b7c7e707be04fe3f387d70fc61f6c1da85250976029c523409b81361cf43e18200813725b40a18f031cd614c43dd81490a1e026c09f8cdb176237246f2816f0dca2424186815682df0e8438982610c96362a0b4c24f03a6) (q (ReplayFast.packedGroup 6 0x43dc00c8c0b17de008c17e81c3071a301c09582a50296085a060c0f102a9017e02f801880c302d404981548047046c148802280b3046c023817d00260acc0114019823602d40258291053a0064078806118162fbc60b8c07071a0a9432d805905ee2ff40fa8c1502d60782030c159031203045e5405f8202017c0ca83950419017e08d82c1009e02d4025829d003203c400081e10176017a025c21f049e0412000c11b052207d414e80e301ca43dc078837f1f16012c78e810d0002094c2df80ad071a071a025c37f02360a440fa8023053a222407282ab011a02d4078825100c213dc08781c7024a1a9402582530d563f8426981310141043e07180df0c7a0ac4197848c80c3046c07280e306fe3e2c1c18291053a0064078810f092e094c1048f991a020a8c0e38061068e104c0ca8196821f130c266892a811b071c1c480f102360394071808d020a0fcc4138001024a43940aa4001821a42fc15383010001023608d80e3016a03c4039808d02a90436082864707f5006608d8aa70a36043414e8019070103c6182811b2132395c14b80f10522071c05a80470a621f0c2aa89a302490436087810d023642641278165035e0412030c0611cd605661138433050901860308158866f30d46e283e71bad0cce5f98d2707ce34aa056c405015a05ea195c3e702f50c9e0ab80d8864b206c0bd4321879a05ea15fd0dd02f503ce084908b01e502ae2c086ff015617ea001c003057d0a9e00182a683af000c0eb420180060802059c0030165089e00182268447000c111431b80060d2a18cc003080d0c2e001830a855f000c15741258006049218ac00321390c06001842e85df000c20b42e980060caa162c003058901c60018070828f000c0a3421d80060872170c00306410b76001853e837b000c0de42db80060f0a095c00302550536001814c858f000c1ed416d800605b215dc00312a50ad6001857c84d3000c13442b180060c02151c0030cf50a360018ae8850f000c19242858006293a053c003014d0a0e00189fe84ff000c5a2427b8006260213cc003140109c60018b4c84df000c4c1426780062d42130c00316b5092e0018b5e8493000c4bf423f8006261a11bc003131108960018984842f000c4b142118006262a106c0031245082e001896e840f000c59241ff80060de20f9c00315cd05de00189508283000c50341378006281208ac0031405042e00189ee81f7000c50440dd8006242a06cc00305dd033e0018b5880ef000c5ae406b80062c32017c0770c060e1c03585cf051a00ba035c00300ee1834037806b1efe146c28885150a1a3c0c1f6810f078901de001806f00d63dfc28d8f0304f6121c2cb8035078e14cc255867b026d01be00180cf005201ac7bf8f0304f6121c05380030dc2144428a850d01b201bc33d80dd00ee045445840cf80523dfc28d85190a22145428684350b1e192431f8387006a06741de80fb019e042416340fb806a146c28885150a1a033c08583bf064d01ae1c3800301f618843018f7f0a3614642f8850d0a2214544cb80771e0600d403540fb8b2e3dfc28d81410e562d8c4cb80031efe146c28885150a1a00d4067810901e23d240bb82dd01f60a0a037c2eb00dd079600f89c083c3000c15841df800608420e9c40502f5073e28b83570e26020400c402f85d600ba0e1c11506c22eaa0dbc01f1b91066e1b782df03bd05ee001817b1cd6066c1fc41a1862611ba0bdc19b042e05ea0cdc14902f7000c0cd817b029625f20cdc0031cd6427a047c365021e0f441f483a30a2e0a14845808f03a505ee0018b3b0292264a0b5ceff181500761d3858d003a33da0adc3d702f616c20acc00303e504b607883f6811f023c0e18e1881ff000c0b58477025901a607f80690151024601c809082ab000c458411d8ee20df2073c1ff1d0901be34282b480c704641fb402f87921b4c34f81a48007415c105826f00c6426413082cf023616542c582970522064411b802300060c1476a8e6b005e02141c58f89066d018e279806304de0e941d48225039d018e82b826f0416000c1038063063213cc1d290f31ad24264167811b023a15942ca858b0322039c3c4823e80c74414001834d00dd017e6498c910dfe322a011c1ff1f8d000e00183731c6e000c2c88248800713cc1d2800314b6018c137811b0046083414e82b48047000c00f8a5b04de0d7402f400384de04dc13782ab01ba06dc444815502ba06ac0d6826702b6000c011807682ab037401482a2804712bc01140ff81fe0db465340ff83da107a034cd8d03ce3302031c00300d209bc3e6802900c609c41518a5b01fe0ccc165826f09e60792034c7cd005209bc13882a314b6018c0aa80ff05760ccc17481e5059201a20aac26f0546068207fcb1d06222c22031c2db0752117c1a98e5d04de09c452d82a304de018c06ec1e112b1033e20a897081571b3418d409183260b8202cc2790629008e137802306920a1a011c4f304de10ec011834703da066c629402384de024405581ed18a637a46fa8d3902aa008c1f38039053a0164689875b019e0a4c6ce40ab997a332c6638bd518de160c1f380230072167488a409184de02440f6810117a90246629815501fe0a7468940758ca61944104848c809339ac04880490122050c04885310f7639ac1258e6b00ea14c43dd8091178a) (ReplayFast.packedGroup 6 0xd8c0b3805701dd016e05b805900b6001202bc22d00d5012602c80b700ae0014024805b807607640584059824e055202bc033000a01241b180d8809302dc02482c504c101260aa8033000a007c024820706220ca419340498066012201dc03301f600ec0a0404b806608dc1128741047d01263a0800280771d0409b403389e600140da80330b8a086c3629105055900ce002912907921a0c22086210611006e18683131661001605b801b040200cc00281bd0546007c13086f900ae01242d985cd0b9e16fc0bd807104b201543ac82b507e205b401d80a7182e0ee433b829e80770a8c02485cd02f6173c0388055003e00cc13086f90b66006c100803b0eb20ad41f883b102d9012602b803b003e00cc13086fb0546006c10086a1000a06f413481a302f6012402983c90da613bc02c82a7029a3c8c61f8c3d0c96303c12c804b00e10166151804916ee00ec23f84111df23f8422040578036080415182df0546006c10086a10fca0194151801b04021a843f2821507de0b9408d80e301be0a540fc404b8546006c10083ef09de0ad401d817b003e00cc13086f90df600140de8255076210640b640498546006c16f82008077006c10082a305be00ec877815480770a8c00d82010d421f940bd816d00921d6415a401b806600140de80b7003609c4045805e80370a8c00281bd0066015c00d801f04da00ec34c8343016e098437a805900b6173c1758b7700960ad437c86fb1db605b4040905902f612040a9405f80b2007c02b801b04da00cc05b826100960ad4151800504d21374075848f05d61bd401d86990a8206f430c833f048e217c0b687ef005e0f2c211817a80b70bac30b8645009a1c940a9827110c205ec185808b0fc23b6202cc2a30036015c13682bd077900ee03b83131741006e0388033000a06f4151801f00960ad413484dd027a00ec02c801b0f4a1e841c981e11c3643bc02d86fd093a0ecc384814c80b300cc02c405b806600140de801f04c209c437a830680b302dc03b40578546015c06d807080af061c000404d8c4618a4173401b8066006c00f404b89560a8a024c033000a06f4130807704e218640b8403b84ca0122019c14b04d100160148005006d006e37c800b816e0982002c033001617941518029000a062c2c884e300be00ec1478ac312620f8c315815b0b62016c119818f0271002e01982a30052002c00285eb047a08ec31581cb00b2012c0bc801b001204ea019c029020a0a8c01484e31b660e1c1278c2303620ad2005c2a30052194400281cd00b100161518029009a00142e785bf0316002c33b82cf066100c61308311040d002e02680050546062c014803302be00c401a800a8067013400282a30b9e01c42e6817b031616fc2d9802902ca0714198828f04d2015c08d80d505220a5c24b87570a16145c15a8033087e05b423a87ac809b0a8c01481610b22058c2cb815d0b2a0644005cc2303920ad2002c2a300be0134002800b03e90136151804d0052194431584f3088101362b8804c80bf0bac6d98b770cee0344026c5e5022d006e15181cd00b2006c0ae82eb05ce0a3c5bb862b02e9006e15181cd00b2070400d805b001205942c885950ca22b0c4988f93047a013202cc58b00b1016e0e581c1039a012c2b1856d0c56045c32a823908fe027405a404b8882069401d829705162b0c0b180628037072c0e081cd054600b41f1839d0ac6165402584411586064408c801b0516034a02cc5bf0075012e15181a5001207041ce819108820a2c10c404985de03ea01dc1a5051e07a201cc87d02f500de0ab8000805710840814023846204d2010c2510871005601c8023002a192c32480ac802b00e402480ad006e00ac01180210916029c0bd80550352014c199801520ea36940488da0804300e402480ad0046191405480370056007c010803b036e0e646588de107ca0c5a024c049004500de011819d014d00ae0158037010901260d680a68057008c0538c39003e008c1a48187035200ac60f403980720fac11440398046029c0c3819d035200541a7403780b6008e01b80af017e302c5d28ba717a2008c0ee80a91802179403981d5007208e403c81b2807310d43238038808f121c0bd4039890e3c0c0f2817a806f031c17f4023981607ac5e84021803e0e6461c81931a650056062802b003e008c3258645073230e469980a91bc200e42ce801504da00ec18b8811103200dc3ae8fff00420a946888291072100ee1ec81e500de0c7200ac01f1872029c00f81f106820054658402b8e3a3c0c2988e6b0f7605ec18e80290142008c05689c10666192c32280a9066e00ac029807d19da0f9c674402b986200ec5ee4023805219243268643004602a438e802b17e630d461785d9088a0cec5ee402b8c9201240d68ed503bd008e00f8c39003e19340648dd2803300645478b2e80331cf43a38b328003046c000802b0182144c3c48256801b0d6c03a400189e6071c0788155008e0b0401180b50236038c06f809300320b8487b81c3024a023417e800101e20a740b08f1d001a16fc1dd8158808f0b0400080b50236038c06f809300bd000605a811b01c6037c04980010119006608d82c101c6037c04680b501e2018400c8001808e0164009804b0002041200cc0f10032056405d888480330304078811b0582037c0718061011a))) (q (q (ReplayFast.packedGroup 6 0x26cc29d8a35006500d600889b1028e00cc084803b063e010401a89b5089e09da020c0111362259c34a8147044a00cc08482a0807700444d889670d2a051c1128033002600ec2018e29135100ee00889b112ce1a540a382250066000c020853513523c7c41d809f007501060428032807720bc38189b4806f053c1244033802200dc0a7814501b900ae01d862d012200d4020809d0055000e00187c30066014c0018e6b00b2245c0d3821280b30524019c0530066000c29880591cd60374273896d0f86008414181150a4a0ed403f849d0cc6410c1634053827a008401980030a6201640a18249106e1f7470d81a70f8608dc11f87c512da09ba019c05300061c74019814300a7000c735871d04f2069c3e18a230e862882003c1370042000c003827e805f01840384007800e033a013c021034e014c03e8068804300840134023827a04da010c023005e0082042c1090026047a015c02b0109006e178801a801b0bc400640a983860212047c08f0109028617880b2813f060c042409d86e2021204dc2ed010902460ec80848117216c042408399f6021203ac2b9010901b67e2808480970d8c04240479cce0212022ce8f0109010637580848057397c1268045013d008e0118027804e0dfc67f40239efe008c01782d8804700ac7818003004500ae7818003005e011c326864b0056005402081ed198e2f541f38cbc804314e4010403b8222021201bc9150286089201ac3690109009e19c803703ee046c2cb8035095e3ca42cb803501ca01d402340258076026c5e781f7184e07c45ff85db004e30a460f86ff00da083c61085810122381460d882505221d945f280250106106c4de8826807700ec04d81a7183e012c0458c26804f307c0548c27004e022e0f68bce804f009c5ff81f10135009e054808b184209f4013408b811602a46138c1f179e16542ed803508162f943b3809c81170a4c20d8027184200d40548c27183e2f3c2ca85db0141009e0548c27183e078c5e7806d004e38fc3b0878b0526022c0df40a9834e026c60f829d00962ffc1498c1b05ee039c042404b83ee01f4325804a81430a7460d876717c902761498c1a81370744604408b85ee306a009ce6b0006004c67e808505220bec00182910115004e6ff80f700263992045c09b011501ce032806f00e5026e1cb82f505e6352a04bc2450e01012623c804881230bdc2ed80aa81170c0c042405b8936016a042c0850122022c735813d0215016602c82be8123052404540858116052c042408d8a4e3bda038c06500e1022e105808b041615347358f03121225cc3e181a712f209744bd408b829e0212038c06f064201c2044c5b307e20192042c273040d01ce030832100e501fe26c816e801b0034112401b834e006a03ec23903e901e61ec83c080eb0f641e34073881205ea038c40102f501be240817a80cf17440bd40658b9a05ea031c3cf02f5018627a817a80bf0c4c00a405b8856055a024c04918950166245817a80af11ac33c4053819609040f381db18f9012e014806f075e1c3a024cded07ce3792020cdf518a60f9c6f4403b85a20052018c30d002900ae0d580a6803f32d45e98cbf080a0caa00cce6905d1004673591210022007c00c809b0186050c00cc01900223b543bc84eb02f639ac38e802b006200ce09e827a8063022441b87dd0faa04f413783b50a4a0d5405d84ba805705ec06e8115033209e200cd1210022007c7358f030031007e1af863d01f900660eb809b134100461f58ed502f61f0c735871d1e06004400f80191232244448b822b1225006600f817b028609bc13d801907b9007e11781d6803305ec124831504de09ec11f813f0f89004676a8f0302f61f0c735871d00a604f40a48141050603ec13c8115031a187a006c9b3061e25da002c26f0296099a001c005208a000a005c0a7000100160019071000607f40088005003209c4001800d057614ec7b68169019e01dc349802b03aa1b74001801f1cc20abc2478a5b0be6183410e831b0a4a02040058205104e0b6c17c8029068a0102015cb1900050066001853b212e000c0068011057614ec73082af091e001403b85410dba3db40b4807f0c520f4c166821d0a4a006409b810700620a1c04081d5213200ac04b82db03fe06e2018c0031c4e118c18c840d1e4a073a00cce71000500160028011801a007c1868018801b0e7c001400b881e1864880808b154900160a58222800700140068745001600cc001400d801600cc05b824a801700143a082c4800b02dc00f800b0036004401d8005006218bc0338e8706b20b4c35185170dd20eb40064031800a00ec00f800b00360ca40848031009240640be8009001e0fd2024c033019e001401d801f0016006c008832900d600c416e82cb02560a3402482591a2d00c6005801f02ae006e00d8030802300ec024800504da00441218ab2802302dc019826d05ba00a400f800b007604240248005019e0984035812b0df61bf437c82cb00ae004406a80e504ce012c1f080eb00a20472008cc490021015e014856d0dce1a8c0bf83231a4100465b08289002205f46918cf71a4100ee05b803b027a012a005c03300b2002c0fd81368017002c00281d906d2098c1ad836304d6017c019805b05ba012400f86fb00ae34d469083850596033a02fc03300b60b740028aab051a) (ReplayFast.packedGroup 6 0x310462a83b500e600e413880630c32094c08b81f2801b00840028009002209fc0058001000612ac341867702ae099c5b18173050a3c5418480510a16146c84581bb18820ed40318038800b0024008800504ce3b5c00340058042002400880cf04fe002c33180010006003c03b8693001a001403581471ee61fd406a8046800b00840048011000e0424067800104fe000c00780770d260034002849900161a240dd853b09d2198c02280f301421b7483e801710ba217c70d880910ce1ae403785b303a5003601080110012033c000827f0006003c03b80070212152c005826100320b0400680130756055c00e85f71249004e06a8351002500660048011000e003c03b82610032033c4fb844e803300840088009019e000413f8003000e002c331806b028e3dcc2278123068617dc016400f8042002400880cf04fe00040d38261001e01ac0a38019050a036402880248033002c3318003000237f434a8505076620f475e806703a611948588156801f002400880cf0096003c142815700360052007c00b0002014416a82990049002e00580351d7e0084005800f0012004400c8285004e099c13f904304c20004001807700561b0c00f80cf001a19a405286930a0a1094666402b8002003c004801100320a14028802704ce410c13080030056127c067402b8016007c0158032806b000400780090022008a019c02100120044007802704ce09fc1da800100320a14028904304c2000c1c5835b00f23102016c08f03e5002e016800b001e00240088019050a000403582c900a204f484c8137021200c401280330266095c2628087212e01ec0708221017900ce000800f0012004400c828500a201ac1649099027a04dc018802500660b5c04940338022003c004800100320a140288003025640645fd402d801e00240088019050a000403582c900a2001c06c8025005a00c601f8f0d00b9002e00c800a8057003c004801100320a1412f80a70002014400186c3183100660048011001e000401180090022003c01382672086098400080031b66033c334803103e600cc13680351d7e00ac0358147066a03ac34a8dfd108e20ec06a879f003100d601080110012003c0679099006207cc8218261004e099c334827f000601dc6c98f8f05c6033406382711be2315c04a8fa100dd00ce0108009208600440078261004e099c334800109ba09fc00185f7006601dc36c87cb024500ce010800920860044007826104fe17dc013826700063afc048806b028e006c0764031804200248218011001e098401382670cd209fc0008003210a01ac6fe883b107a20bc3d980310a8a263c04f8076806300440078009210a01ac0019099011e239475280768053002400880230001009e07285350012004400782811d8e001a00fc06100ca1b4200bc0210012004400181f304fe01dc19e8270801f052c000400d80120004008828505aa033a004c1490001001629d908a800300cc0848eb9034e00340a780051002386c000823704de08fc4f28828800b0084008800107c200341cd80030062153a000c0170002054400080330012003c01e82568003001400b8000800b008421884ab0052005c0068003003e11943258027046a00143ff87db029e00d40bb820d00ae0154037827a800b00340088003029e3acc0024027804200dc006401f8042005c0068003003e01943248479189620e402a8926803f0034001804903a5005e0109045001a173c00b8043004e09b4255804d03a611e4020801f00be0e82026c0210861009e0218017001a00842e784ab02ae009c413847903a5010e00b8157004200340d58027006311dc01b4017806204bc0198109002e01bc01881210a123e84021803d009a118a018c1570042003400b806f09be119482280350066000c255839b0082153c02f8031100226b44cf80750faa0ed4040842912d6140439140178042005c008818509a201842e78634802f0084008818500c211942e7904509560bac55d80331d9a00d40068017046e09bc26b819e8083008400684df000611e41cd854f1002386c3ea8249046e09bc433805b1dcd00d601a8017042201040308065007501060108003001a005c1248477042200d4255826f1d661ffc3ed8033025205dc7738b7f01aa09ec7658b2280771a74365829b0cee1a0c15b40358066042475c8021001a005c1248521000611dc11f84e10a9e200c4048801034e08dc13790b1006a085c7588157041900d600b82111d7e00ca00bc14f001b00840198011000608944ce8035208a26cc01d8967002e26d4094808b12b6003412d8d85008224b40b38d33201a3b0c61c805500c10106010869d208a09b415e80b90341005e01080110076259c4ce8035208a26cc11280030e061b6442e87b30146014c01080170006004401a904513661b64112899d0076259c381885d0f66028c43287b9065a00cc101800d011d005e0108003002200d482289b30db208944ce803b12ce1c0c42e87b30146217c3d1803312b6005c4d2804100a7055c4964041865a059c161881f055203a47068113213209d404a8421025900ee0198109132200840088035208a26cc019819b136a1b644ce8003063e0dac4ad833d134a03e407a8e0d21320cba01ac035002226c411280330212439475f831f136a39c475c89b301ae26a201ac011006a)) (q (ReplayFast.packedGroup 4 0x1c009800f01fe09c4608840f030220f404b8dfd0dae02a4035401380420024008827f034e09842fb80810016198c82c83eb04cd003e010800900220034003827f034e09842fb85290016198c001806f064202640078701131e1b6403b8083075e0c92007c021002200240f98255001a001c067827f034e09842fb80810016198c000800310a6215440487951bfa01ac04d801b03dd00360048011034e09842558267001e1b640068076801f0084004801104fe069c13085f70016198c04090590002137429480030e02023442b83b30fb200bc2538270801b0084004801104fe069c13085f70016198c04084ab04ce41640308005009e022401d400580420024008827f0016198c0008003000a41141308529001a17dc0408015003612ac133905900e603fc138840f012e1b6409e8077011604da006c00500161a1401080090022099c002904504c2003403b86d904fe002c331800100061a0c33b8157050a01440448019002642640dd8c41001e0ed431280730072005c2d4831f014201b200cc00100120044084802280270084004801104fe002c3318267000a00040ab828500a2022434182ab0006422c0dd8baf1882003c1da85e70072018c0d2400f80420024008827f0016198c002800102ae0a1402880890cee1a0c00680770006) (ReplayFast.packedGroup 1 0x40a580290006001484c81570061000e0108009002209fc00586630002000c0d3808104c214a42fb800d019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24640 : (runProg 6 (evenMask 217) (s24640,get4 s24640 0) p24640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h76 h78 h82 h90 h94 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1151,Z5270,Z1151,Z1151⟩,⟨Z1884,(R Z6809 u94 94),Z1884,Z1884⟩,(R u120 Z2762 120)⟩,⟨⟨(R u8 Z263 8),(R Z4112 u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u90 Z1283 90),Z5425,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u120 Z2081 120),(R Z6967 u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u16 Z582 16),(R Z4921 u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1507,Z5584,Z1507,Z1507⟩,⟨(R u45 Z2309 45),(R Z7172 u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3179⟩,⟨⟨(R Z985 u81 81),(R Z5014 u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1626,Z5829,Z1626,Z1626⟩,⟨(R u49 Z2527 49),(R Z7657 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1173,Z5295,Z1173,Z1173⟩,⟨Z1956,Z6841,Z1956,Z1956⟩,(R u120 Z2815 120)⟩,⟨⟨(R Z350 u72 72),Z4296,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1360,Z5464,Z1360,Z1360⟩,⟨Z2178,(R (R Z7000 u70 70) u128 128),Z2178,Z2178⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R Z4941 u76 76),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1573,Z5705,Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z7527,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3235⟩,⟨⟨(R u82 Z1019 82),(R Z5035 u76 76),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5868,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),(R Z7734 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,Z5339,Z1192,Z1192⟩,⟨(R Z1995 u70 70),(R Z6868 u128 128),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u120 Z2872 120)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4571,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1413,Z5485,Z1413,Z1413⟩,⟨(R u107 Z2228 107),(R Z7023 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3077⟩,⟨⟨(R u16 Z784 16),(R Z4959 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1589,Z5760,Z1589,Z1589⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7571,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3276⟩,⟨⟨Z1070,Z5199,Z1070,Z1070⟩,⟨Z1778,(R (R Z6599 u94 94) u128 128),Z1778,Z1778⟩,⟨(R u120 Z2660 120),(R Z7777 u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3635⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3884,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1215 8),Z5389,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2047,(R Z6904 u70 70),Z2047,Z2047⟩,Z2942⟩,⟨⟨(R u90 Z495 90),Z4648,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1444,Z5529,Z1444,Z1444⟩,⟨(R u43 Z2248 43),Z7131,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u90 (R u82 Z927 82) 90),(R Z4978 u76 76),(R u90 (R u82 Z927 82) 90),(R u90 (R u82 Z927 82) 90)⟩,⟨Z1610,Z5787,Z1610,Z1610⟩,⟨(R u49 Z2505 49),(R (R Z7604 u94 94) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3372⟩,⟨⟨Z1103,Z5227,Z1103,Z1103⟩,⟨Z1847,Z6742,Z1847,Z1847⟩,⟨(R u113 Z2712 113),(R (R Z7795 u94 94) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1155,Z5275,Z1155,Z1155⟩,⟨Z1888,Z6819,Z1888,Z1888⟩,(R u120 Z2772 120)⟩,⟨⟨(R u8 Z309 8),Z4200,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1306 u81 81),Z5445,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u120 Z2089 120),(R Z6972 u70 70),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4926 u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u94 94),Z5658,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2315 109),(R Z7229 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3184⟩,⟨⟨Z994,(R Z5019 u76 76),Z994,Z994⟩,⟨(R u16 Z1633 16),Z5837,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2551 113),Z7669,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1178,Z5302,Z1178,Z1178⟩,⟨Z1965,Z6846,Z1965,Z1965⟩,(R u120 Z2819 120)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4396,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨Z2203,(R (R Z7004 u70 70) u94 94),Z2203,Z2203⟩,(R u107 Z3044 107)⟩,⟨⟨(R u16 Z729 16),(R Z4945 u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1577,Z5716,Z1577,Z1577⟩,⟨(R u45 Z2337 45),(R Z7533 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3252⟩,⟨⟨(R u82 Z1026 82),(R Z5042 u76 76),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z6006,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7739 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1196,Z5368,Z1196,Z1196⟩,⟨Z2017,Z6872,Z2017,Z2017⟩,(R u120 Z2879 120)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4588,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1421,Z5491,Z1421,Z1421⟩,⟨(R u107 Z2235 107),(R Z7032 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3098⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4964 u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1594,Z5766,Z1594,Z1594⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7577 u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3317⟩,⟨⟨Z1077,Z5211,Z1077,Z1077⟩,⟨Z1782,(R Z6713 u70 70),Z1782,Z1782⟩,⟨(R u120 Z2667 120),(R (R Z7781 u94 94) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3652⟩⟩,⟨⟨⟨Z194,(R Z4060 u76 76),Z194,Z194⟩,⟨(R u120 Z1234 120),Z5396,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2051,(R Z6947 u70 70),Z2051,Z2051⟩,Z2958⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨(R u90 Z1452 90),Z5548,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2252 43),(R Z7138 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z954,(R Z4999 u76 76),Z954,Z954⟩,⟨Z1614,Z5794,Z1614,Z1614⟩,⟨(R u113 Z2509 113),Z7628,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3413⟩,⟨⟨Z1110,Z5250,Z1110,Z1110⟩,⟨Z1856,Z6758,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z7829 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5284,Z1160,Z1160⟩,⟨(R u109 Z1918 109),Z6823,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2776 120)⟩,⟨⟨Z341,Z4224,Z341,Z341⟩,⟨(R u90 (R u82 Z1341 82) 90),Z5449,(R u90 (R u82 Z1341 82) 90),(R u90 (R u82 Z1341 82) 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6978 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999⟩,⟨⟨(R u109 Z657 109),(R Z4930 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1528,Z5670,Z1528,Z1528⟩,⟨(R u109 Z2321 109),(R (R Z7264 u94 94) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z998,(R Z5023 u76 76),Z998,Z998⟩,⟨(R u16 Z1639 16),Z5854,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z7684 u128 128),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3843,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1182,Z5310,Z1182,Z1182⟩,⟨Z1970,(R Z6851 u94 94),Z1970,Z1970⟩,(R u120 Z2823 120)⟩,⟨⟨(R u8 Z359 8),Z4528,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1391,Z5475,Z1391,Z1391⟩,⟨(R u43 Z2211 43),(R (R (R Z7008 u70 70) u94 94) u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3063⟩,⟨⟨Z767,(R Z4950 u76 76),Z767,Z767⟩,⟨Z1581,Z5745,Z1581,Z1581⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7537 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u82 Z1030 82),(R Z5048 u76 76),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6165 u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,(R Z7765 u128 128),Z2626,Z2626⟩,Z3602⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3875,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1201,Z5379,Z1201,Z1201⟩,⟨Z2022,Z6879,Z2022,Z2022⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4600,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1431,Z5498,Z1431,Z1431⟩,⟨(R u107 Z2240 107),Z7092,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3102⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4969 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1602,Z5774,Z1602,Z1602⟩,⟨(R Z2482 u128 128),(R Z7596 u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3322⟩,⟨⟨(R Z1090 u81 81),Z5215,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u107 Z1819 107),(R (R Z6722 u70 70) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2673 120),(R Z7785 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4081 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u120 Z1245 120),Z5410,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u8 Z2058 8),(R Z6959 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u43 Z531 43),Z4688,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1466,Z5561,Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R Z7142 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3153⟩,⟨⟨Z962,(R Z5003 u76 76),Z962,Z962⟩,⟨Z1618,Z5809,Z1618,Z1618⟩,⟨(R u113 Z2515 113),Z7644,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3433⟩,⟨⟨(R u82 Z1122 82),Z5259,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1863,Z6796,Z1863,Z1863⟩,⟨Z2731,(R Z7842 u128 128),Z2731,Z2731⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,Z5289,Z1165,Z1165⟩,⟨Z1939,(R Z6828 u128 128),Z1939,Z1939⟩,Z2807⟩,⟨⟨Z346,Z4244,Z346,Z346⟩,⟨(R u90 (R u82 Z1348 82) 90),Z5456,(R u90 (R u82 Z1348 82) 90),(R u90 (R u82 Z1348 82) 90)⟩,⟨Z2155,(R (R Z6992 u70 70) u94 94),Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 Z664 109),(R Z4935 u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5697,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),(R Z7503 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨Z1008,(R Z5028 u76 76),Z1008,Z1008⟩,⟨(R u16 Z1644 16),Z5861,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2575,(R Z7711 u128 128),Z2575,Z2575⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1188,Z5330,Z1188,Z1188⟩,⟨(R Z1991 u70 70),(R (R Z6855 u94 94) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2839⟩,⟨⟨(R u8 Z363 8),Z4560,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1409,Z5480,Z1409,Z1409⟩,⟨(R u43 Z2224 43),(R Z7018 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3073⟩,⟨⟨(R Z775 u80 80),(R Z4955 u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1585,Z5754,Z1585,Z1585⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7563 u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3268⟩,⟨⟨Z1044,(R Z5055 u76 76),Z1044,Z1044⟩,⟨Z1755,(R Z6492 u128 128),Z1755,Z1755⟩,⟨(R Z2650 u56 56),(R Z7772 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3619⟩⟩,⟨⟨⟨Z165,Z3880,Z165,Z165⟩,⟨(R u8 Z1207 8),Z5383,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2038,(R Z6889 u70 70),Z2038,Z2038⟩,Z2893⟩,⟨⟨(R Z483 u26 26),Z4620,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1437 u26 26),Z5506,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2244 43),Z7110,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u82 Z922 82),(R Z4973 u76 76),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1606,Z5780,Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7600 u94 94),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3339⟩,⟨⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1837,Z6735,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z7789 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4092 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1276 u26 26),Z5417,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2067 8),(R Z6963 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2978⟩,⟨⟨(R u107 Z557 107),Z4708,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1472,Z5572,Z1472,Z1472⟩,⟨(R u45 Z2297 45),Z7152,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3171⟩,⟨⟨Z980,(R Z5009 u76 76),Z980,Z980⟩,⟨Z1622,Z5818,Z1622,Z1622⟩,⟨Z2522,(R Z7653 u94 94),Z2522,Z2522⟩,Z3460⟩,⟨⟨(R (R Z1145 u70 70) u94 94),Z5266,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1878,Z6801,Z1878,Z1878⟩,⟨(R Z2755 u56 56),(R Z7851 u128 128),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1152,Z5271,Z1152,Z1152⟩,⟨Z1885,Z6810,Z1885,Z1885⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z272 u14 14),(R Z4116 u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u90 Z1284 90),Z5426,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u120 Z2083 120),(R Z6969 u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u90 Z2987 90)⟩,⟨⟨Z589,(R Z4922 u76 76),Z589,Z589⟩,⟨(R Z1513 u94 94),Z5585,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),(R Z7206 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3180⟩,⟨⟨(R Z986 u81 81),(R Z5015 u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u16 Z1628 16),Z5830,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2528 49),(R Z7658 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1175,Z5296,Z1175,Z1175⟩,⟨Z1959,Z6842,Z1959,Z1959⟩,(R u120 Z2816 120)⟩,⟨⟨(R Z351 u72 72),Z4352,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1361,Z5465,Z1361,Z1361⟩,⟨Z2179,(R (R Z7001 u70 70) u94 94),Z2179,Z2179⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4942 u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1574,Z5707,Z1574,Z1574⟩,⟨(R u45 Z2332 45),Z7529,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3236⟩,⟨⟨Z1021,(R Z5036 u76 76),Z1021,Z1021⟩,⟨(R (R Z1673 u94 94) u128 128),Z5872,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2603 113),(R Z7735 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,Z5353,Z1193,Z1193⟩,⟨Z1996,Z6869,Z1996,Z1996⟩,(R u120 Z2873 120)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4572,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1418,Z5486,Z1418,Z1418⟩,⟨(R u107 Z2229 107),(R (R Z7026 u70 70) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3078⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4960 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1590,Z5761,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7572,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3277⟩,⟨⟨Z1071,Z5203,Z1071,Z1071⟩,⟨Z1779,(R (R Z6600 u94 94) u128 128),Z1779,Z1779⟩,⟨(R u120 Z2661 120),(R Z7778 u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3637⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3885,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u8 Z1218 8),Z5392,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2048,(R Z6905 u70 70),Z2048,Z2048⟩,Z2946⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4652,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1446,Z5537,Z1446,Z1446⟩,⟨(R u43 Z2249 43),Z7133,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u90 (R u82 Z929 82) 90),(R Z4992 u76 76),(R u90 (R u82 Z929 82) 90),(R u90 (R u82 Z929 82) 90)⟩,⟨Z1611,Z5788,Z1611,Z1611⟩,⟨(R u113 Z2506 113),Z7608,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3375⟩,⟨⟨Z1104,Z5230,Z1104,Z1104⟩,⟨Z1849,Z6745,Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R (R Z7796 u94 94) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1157,Z5276,Z1157,Z1157⟩,⟨Z1889,(R Z6820 u94 94),Z1889,Z1889⟩,(R u120 Z2773 120)⟩,⟨⟨(R u8 Z310 8),Z4208,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 (R u82 Z1335 82) 90),Z5446,(R u90 (R u82 Z1335 82) 90),(R u90 (R u82 Z1335 82) 90)⟩,⟨(R u120 Z2092 120),(R (R Z6973 u70 70) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4927 u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),Z5662,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),Z7234,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3201⟩,⟨⟨Z995,(R Z5020 u76 76),Z995,Z995⟩,⟨Z1634,Z5844,Z1634,Z1634⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7672 u128 128),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1179,Z5304,Z1179,Z1179⟩,⟨Z1966,(R Z6847 u128 128),Z1966,Z1966⟩,(R u120 Z2820 120)⟩,⟨⟨(R u8 Z356 8),Z4404,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1382,Z5470,Z1382,Z1382⟩,⟨Z2204,(R (R Z7005 u70 70) u94 94),Z2204,Z2204⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z732 16),(R Z4946 u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1578,Z5727,Z1578,Z1578⟩,⟨(R u109 Z2356 109),(R Z7534 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u82 Z1027 82),(R Z5044 u76 76),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6008,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7740 u94 94) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1197,Z5373,Z1197,Z1197⟩,⟨Z2018,(R Z6873 u128 128),Z2018,Z2018⟩,(R u120 Z2882 120)⟩,⟨⟨(R u8 Z372 8),Z4589,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1422,Z5493,Z1422,Z1422⟩,⟨(R u107 Z2236 107),(R (R Z7033 u70 70) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4965 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1599,Z5767,Z1599,Z1599⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7587 u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3318⟩,⟨⟨Z1082,Z5212,Z1082,Z1082⟩,⟨(R u43 Z1789 43),(R Z6717 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2669,(R Z7782 u94 94),Z2669,Z2669⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4064 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 Z1236 120),Z5405,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u8 Z2053 8),(R Z6949 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u43 Z522 43),Z4672,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1454 90),Z5549,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2269 107),(R Z7139 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z958,(R Z5000 u76 76),Z958,Z958⟩,⟨Z1615,Z5795,Z1615,Z1615⟩,⟨(R u113 Z2511 113),(R Z7629 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩,⟨⟨Z1111,Z5253,Z1111,Z1111⟩,⟨Z1858,Z6760,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z7832 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,Z5285,Z1161,Z1161⟩,⟨(R u109 Z1924 109),Z6824,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2779⟩,⟨⟨Z343,Z4228,Z343,Z343⟩,⟨(R u90 (R u82 Z1342 82) 90),Z5451,(R u90 (R u82 Z1342 82) 90),(R u90 (R u82 Z1342 82) 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6980 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u109 Z659 109),(R Z4931 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1534,Z5671,Z1534,Z1534⟩,⟨(R u109 Z2323 109),(R Z7289 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z999,(R Z5024 u76 76),Z999,Z999⟩,⟨(R u16 Z1641 16),Z5855,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2556 113),(R Z7687 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3845,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1185,Z5312,Z1185,Z1185⟩,⟨Z1980,(R Z6852 u94 94),Z1980,Z1980⟩,Z2828⟩,⟨⟨(R u8 Z360 8),Z4536,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1397,Z5476,Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z7012 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3065⟩,⟨⟨(R Z772 u80 80),(R Z4951 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1582,Z5746,Z1582,Z1582⟩,⟨(R u109 Z2361 109),(R (R Z7538 u94 94) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3263⟩,⟨⟨(R u82 Z1031 82),(R Z5049 u76 76),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1731,(R Z6230 u128 128),Z1731,Z1731⟩,⟨Z2628,(R Z7768 u128 128),Z2628,Z2628⟩,Z3609⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3876,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1203,Z5380,Z1203,Z1203⟩,⟨Z2026,(R Z6880 u128 128),Z2026,Z2026⟩,(R (R u120 Z2890 120) u128 128)⟩,⟨⟨Z455,Z4604,Z455,Z455⟩,⟨Z1432,Z5500,Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R Z7098 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4970 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1603,Z5776,Z1603,Z1603⟩,⟨(R Z2483 u80 80),(R Z7597 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3323⟩,⟨⟨(R Z1091 u81 81),Z5216,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u107 Z1827 107),(R Z6725 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2674,(R (R Z7786 u94 94) u128 128),Z2674,Z2674⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4083 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1248 u72 72),Z5411,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2060,(R Z6960 u70 70),Z2060,Z2060⟩,Z2973⟩,⟨⟨(R u107 Z551 107),Z4692,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1467,Z5563,Z1467,Z1467⟩,⟨(R u107 Z2274 107),(R (R Z7144 u94 94) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3158⟩,⟨⟨Z967,(R Z5004 u76 76),Z967,Z967⟩,⟨Z1619,Z5810,Z1619,Z1619⟩,⟨(R u113 Z2516 113),Z7647,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3434⟩,⟨⟨Z1125,Z5260,Z1125,Z1125⟩,⟨Z1874,(R Z6797 u94 94),Z1874,Z1874⟩,⟨Z2734,Z7844,Z2734,Z2734⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3800,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1166,Z5290,Z1166,Z1166⟩,⟨Z1943,Z6829,Z1943,Z1943⟩,(R Z2808 u56 56)⟩,⟨⟨(R Z347 u72 72),Z4248,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u90 Z1349 90),Z5459,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2175,(R Z6994 u70 70),Z2175,Z2175⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R Z4936 u76 76),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5699,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2327 109),Z7507,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3220⟩,⟨⟨Z1009,(R Z5030 u76 76),Z1009,Z1009⟩,⟨(R u16 Z1645 16),Z5862,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2576 49),Z7719,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1189,Z5335,Z1189,Z1189⟩,⟨(R Z1992 u70 70),Z6857,(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4564,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1410,Z5481,Z1410,Z1410⟩,⟨(R u43 Z2225 43),(R Z7020 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3074⟩,⟨⟨Z776,(R Z4956 u76 76),Z776,Z776⟩,⟨Z1586,Z5756,Z1586,Z1586⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7566 u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3270⟩,⟨⟨Z1063,(R Z5056 u76 76),Z1063,Z1063⟩,⟨Z1756,(R Z6566 u128 128),Z1756,Z1756⟩,⟨(R Z2651 u56 56),(R Z7773 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3620⟩⟩,⟨⟨⟨Z177,Z3881,Z177,Z177⟩,⟨(R u8 Z1209 8),Z5384,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2043,(R Z6891 u70 70),Z2043,Z2043⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4632,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),Z5507,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2245 43),(R Z7117 u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u90 (R u82 Z923 82) 90),(R Z4974 u76 76),(R u90 (R u82 Z923 82) 90),(R u90 (R u82 Z923 82) 90)⟩,⟨Z1607,Z5781,Z1607,Z1607⟩,⟨(R u49 Z2496 49),(R Z7601 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3351⟩,⟨⟨Z1097,Z5221,Z1097,Z1097⟩,⟨Z1840,Z6736,Z1840,Z1840⟩,⟨(R u49 Z2688 49),(R (R Z7790 u94 94) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3680⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4096 u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1278 u26 26),Z5422,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2076,(R Z6964 u70 70),Z2076,Z2076⟩,(R u90 Z2979 90)⟩,⟨⟨(R u107 Z558 107),Z4724,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,Z5578,Z1477,Z1477⟩,⟨(R u45 Z2299 45),Z7155,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3173⟩,⟨⟨Z981,(R Z5010 u76 76),Z981,Z981⟩,⟨Z1623,Z5820,Z1623,Z1623⟩,⟨(R u49 Z2523 49),(R Z7654 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩,⟨⟨Z1148,Z5267,Z1148,Z1148⟩,⟨Z1879,(R Z6805 u128 128),Z1879,Z1879⟩,(R Z2756 u56 56),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1153,Z5272,Z1153,Z1153⟩,⟨Z1886,Z6812,Z1886,Z1886⟩,(R u120 Z2764 120)⟩,⟨⟨Z300,(R Z4120 u76 76),Z300,Z300⟩,⟨(R u90 Z1286 90),Z5428,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2086,(R (R Z6970 u70 70) u128 128),Z2086,Z2086⟩,(R u90 Z2988 90)⟩,⟨⟨Z618,(R Z4923 u76 76),Z618,Z618⟩,⟨(R Z1514 u94 94),Z5586,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2313 109),Z7215,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3181⟩,⟨⟨(R Z988 u81 81),(R Z5016 u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1629,Z5831,Z1629,Z1629⟩,⟨(R u49 Z2530 49),(R (R Z7659 u94 94) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1176,Z5298,Z1176,Z1176⟩,⟨Z1962,Z6843,Z1962,Z1962⟩,(R u120 Z2817 120)⟩,⟨⟨Z352,Z4360,Z352,Z352⟩,⟨Z1362,Z5466,Z1362,Z1362⟩,⟨Z2201,(R (R Z7002 u70 70) u94 94),Z2201,Z2201⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z4943 u76 76),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1575,Z5712,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z7531 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3237⟩,⟨⟨Z1022,(R Z5037 u76 76),Z1022,Z1022⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R Z5994 u94 94),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2604 113),(R Z7736 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,Z5358,Z1194,Z1194⟩,⟨Z2006,Z6870,Z2006,Z2006⟩,(R u120 Z2876 120)⟩,⟨⟨(R u8 Z369 8),Z4580,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1419,Z5487,Z1419,Z1419⟩,⟨(R u107 Z2230 107),(R Z7027 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3092⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4961 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1591,Z5763,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7574,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3280⟩,⟨⟨Z1072,Z5205,Z1072,Z1072⟩,⟨Z1780,(R Z6625 u128 128),Z1780,Z1780⟩,⟨(R u120 Z2665 120),(R Z7779 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3886,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u120 Z1231 120),Z5394,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2049,(R (R Z6908 u70 70) u94 94),Z2049,Z2049⟩,Z2947⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4656,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1448,Z5544,Z1448,Z1448⟩,⟨(R u43 Z2250 43),Z7134,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z4996 u76 76),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1612,Z5791,Z1612,Z1612⟩,⟨(R u113 Z2507 113),(R Z7611 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3378⟩,⟨⟨Z1105,Z5247,Z1105,Z1105⟩,⟨Z1850,Z6754,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z7822 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,Z5280,Z1158,Z1158⟩,⟨Z1890,Z6821,Z1890,Z1890⟩,(R u120 Z2774 120)⟩,⟨⟨Z320,Z4212,Z320,Z320⟩,⟨(R u90 Z1336 90),Z5447,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2097 u72 72),(R Z6975 u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4928 u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,Z5667,Z1521,Z1521⟩,⟨(R u109 Z2317 109),(R Z7258 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z996,(R Z5021 u76 76),Z996,Z996⟩,⟨(R u16 Z1637 16),Z5846,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2553 113),Z7674,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3830,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1180,Z5305,Z1180,Z1180⟩,⟨Z1967,(R Z6849 u94 94),Z1967,Z1967⟩,(R u120 Z2821 120)⟩,⟨⟨(R u8 Z357 8),Z4488,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1383,Z5471,Z1383,Z1383⟩,⟨Z2205,(R (R Z7006 u70 70) u94 94),Z2205,Z2205⟩,Z3052⟩,⟨⟨Z750,(R Z4947 u76 76),Z750,Z750⟩,⟨Z1579,Z5733,Z1579,Z1579⟩,⟨(R u109 Z2357 109),(R Z7535 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u82 Z1028 82),(R Z5045 u76 76),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6025 u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7747 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3599⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1198,Z5374,Z1198,Z1198⟩,⟨Z2020,Z6876,Z2020,Z2020⟩,(R u120 Z2885 120)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4592,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1423,Z5494,Z1423,Z1423⟩,⟨(R u107 Z2238 107),(R (R Z7036 u70 70) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u16 Z796 16),(R Z4967 u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1600,Z5769,Z1600,Z1600⟩,⟨Z2435,(R Z7588 u94 94),Z2435,Z2435⟩,Z3319⟩,⟨⟨Z1083,Z5213,Z1083,Z1083⟩,⟨(R u107 Z1815 107),(R Z6719 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2671 120),(R Z7783 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4068 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u120 Z1240 120),Z5406,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2054,(R (R Z6950 u70 70) u94 94),Z2054,Z2054⟩,(R Z2970 u26 26)⟩,⟨⟨(R u43 Z525 43),Z4676,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1457,Z5550,Z1457,Z1457⟩,⟨(R u107 Z2270 107),(R Z7140 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z959,(R Z5001 u76 76),Z959,Z959⟩,⟨Z1616,Z5797,Z1616,Z1616⟩,⟨(R u113 Z2512 113),(R Z7634 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3418⟩,⟨⟨Z1115,Z5257,Z1115,Z1115⟩,⟨Z1859,Z6793,Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R Z7836 u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1163,Z5286,Z1163,Z1163⟩,⟨(R u109 Z1925 109),Z6825,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2785⟩,⟨⟨Z344,Z4232,Z344,Z344⟩,⟨(R u90 Z1343 90),Z5452,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6981 u70 70) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 Z660 109),(R Z4932 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5682,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),(R Z7492 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z1006,(R Z5026 u76 76),Z1006,Z1006⟩,⟨(R u16 Z1642 16),Z5856,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z7699 u94 94),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3847,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1186,Z5319,Z1186,Z1186⟩,⟨Z1981,(R Z6853 u94 94),Z1981,Z1981⟩,Z2831⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4544,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1407,Z5478,Z1407,Z1407⟩,⟨(R u43 Z2222 43),(R Z7016 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3067⟩,⟨⟨(R Z773 u80 80),(R Z4952 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1583,Z5751,Z1583,Z1583⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7542,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3265⟩,⟨⟨Z1040,(R Z5050 u76 76),Z1040,Z1040⟩,⟨Z1742,(R Z6458 u94 94),Z1742,Z1742⟩,⟨Z2648,(R Z7769 u94 94),Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3877,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1204 8),Z5381,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2029,(R Z6882 u128 128),Z2029,Z2029⟩,(R (R u120 Z2891 120) u128 128)⟩,⟨⟨Z459,Z4612,Z459,Z459⟩,⟨Z1433,Z5501,Z1433,Z1433⟩,⟨Z2242,Z7105,Z2242,Z2242⟩,(R Z3104 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4971 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z5777,Z1604,Z1604⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7598 u94 94),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3324⟩,⟨⟨(R Z1093 u81 81),Z5217,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u107 Z1828 107),(R (R Z6730 u70 70) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2678,(R Z7787 u94 94),Z2678,Z2678⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4084 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5415,Z1254,Z1254⟩,⟨(R u8 Z2062 8),(R Z6961 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2975⟩,⟨⟨(R u107 Z554 107),Z4700,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1468,Z5564,Z1468,Z1468⟩,⟨(R u107 Z2276 107),Z7149,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3162⟩,⟨⟨Z969,(R Z5006 u76 76),Z969,Z969⟩,⟨Z1620,Z5814,Z1620,Z1620⟩,⟨(R u113 Z2518 113),Z7648,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3437⟩,⟨⟨(R u82 Z1128 82),Z5262,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1875,Z6798,Z1875,Z1875⟩,⟨Z2742,(R Z7845 u128 128),Z2742,Z2742⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z1167,Z5291,Z1167,Z1167⟩,⟨Z1949,Z6833,Z1949,Z1949⟩,(R Z2809 u56 56)⟩,⟨⟨(R Z348 u72 72),Z4252,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 (R u82 Z1353 82) 90),Z5461,(R u90 (R u82 Z1353 82) 90),(R u90 (R u82 Z1353 82) 90)⟩,⟨Z2176,(R Z6996 u70 70),Z2176,Z2176⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4937 u76 76),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5700,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2328 109),(R Z7522 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3232⟩,⟨⟨(R u82 Z1016 82),(R Z5031 u76 76),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1647,Z5866,Z1647,Z1647⟩,⟨(R u49 Z2579 49),(R Z7729 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,Z5337,Z1190,Z1190⟩,⟨(R Z1993 u70 70),Z6863,(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u120 Z2869 120)⟩,⟨⟨(R u8 Z365 8),Z4568,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1411,Z5482,Z1411,Z1411⟩,⟨(R u107 Z2226 107),(R (R Z7021 u70 70) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3075⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4957 u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1587,Z5758,Z1587,Z1587⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7567,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3271⟩,⟨⟨Z1065,Z5193,Z1065,Z1065⟩,⟨Z1769,(R (R Z6597 u94 94) u128 128),Z1769,Z1769⟩,⟨Z2652,(R (R Z7775 u94 94) u128 128),Z2652,Z2652⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3882,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1212,Z5385,Z1212,Z1212⟩,⟨Z2044,(R (R Z6892 u70 70) u94 94),Z2044,Z2044⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4640,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),Z5508,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2246 43),Z7125,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u90 (R u82 Z924 82) 90),(R Z4976 u76 76),(R u90 (R u82 Z924 82) 90),(R u90 (R u82 Z924 82) 90)⟩,⟨Z1608,Z5782,Z1608,Z1608⟩,⟨(R u49 Z2499 49),(R Z7602 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3357⟩,⟨⟨Z1098,Z5225,Z1098,Z1098⟩,⟨Z1841,(R Z6739 u94 94),Z1841,Z1841⟩,⟨(R u49 Z2694 49),(R Z7792 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z4100 u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1279 u26 26),Z5423,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2077,(R Z6965 u70 70),Z2077,Z2077⟩,(R u90 Z2982 90)⟩,⟨⟨(R u16 Z577 16),Z4728,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1503,Z5579,Z1503,Z1503⟩,⟨(R u45 Z2300 45),Z7158,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3174⟩,⟨⟨(R Z983 u81 81),(R Z5012 u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1624,Z5823,Z1624,Z1624⟩,⟨(R u49 Z2524 49),(R Z7655 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨Z1149,Z5268,Z1149,Z1149⟩,⟨Z1881,Z6806,Z1881,Z1881⟩,(R Z2757 u56 56),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,Z5274,Z1154,Z1154⟩,⟨Z1887,Z6818,Z1887,Z1887⟩,(R u120 Z2771 120)⟩,⟨⟨(R u8 Z308 8),Z4196,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1287 90),Z5429,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u120 Z2087 120),(R Z6971 u70 70),(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z2989⟩,⟨⟨(R u45 Z634 45),(R Z4925 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1515 u94 94),Z5653,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2314 109),(R Z7218 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3182⟩,⟨⟨Z989,(R Z5018 u76 76),Z989,Z989⟩,⟨(R u16 Z1631 16),Z5835,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2549 113),Z7667,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1177,Z5300,Z1177,Z1177⟩,⟨Z1964,Z6844,Z1964,Z1964⟩,(R u120 Z2818 120)⟩,⟨⟨(R u8 Z354 8),Z4364,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1365,Z5467,Z1365,Z1365⟩,⟨Z2202,(R (R Z7003 u70 70) u94 94),Z2202,Z2202⟩,(R u107 Z3042 107)⟩,⟨⟨Z724,(R Z4944 u76 76),Z724,Z724⟩,⟨Z1576,Z5714,Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R Z7532 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3250⟩,⟨⟨Z1023,(R Z5040 u76 76),Z1023,Z1023⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R Z5996 u94 94),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2605 113),(R Z7737 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1195,Z5360,Z1195,Z1195⟩,⟨Z2012,Z6871,Z2012,Z2012⟩,(R u120 Z2878 120)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4584,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1420,Z5489,Z1420,Z1420⟩,⟨(R u107 Z2233 107),(R (R Z7030 u70 70) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3093⟩,⟨⟨(R u16 Z787 16),(R Z4963 u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1592,Z5765,Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7576,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3283⟩,⟨⟨Z1076,Z5210,Z1076,Z1076⟩,⟨Z1781,(R Z6672 u128 128),Z1781,Z1781⟩,⟨(R u120 Z2666 120),(R Z7780 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4056 u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1232,Z5395,Z1232,Z1232⟩,⟨Z2050,(R Z6913 u70 70),Z2050,Z2050⟩,Z2949⟩,⟨⟨(R u90 Z505 90),Z4664,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1450 90),Z5546,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2251 43),(R Z7136 u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z941,(R Z4997 u76 76),Z941,Z941⟩,⟨Z1613,Z5793,Z1613,Z1613⟩,⟨(R u113 Z2508 113),Z7623,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3412⟩,⟨⟨Z1109,Z5248,Z1109,Z1109⟩,⟨Z1853,(R Z6755 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2718 113),(R Z7826 u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1159,Z5282,Z1159,Z1159⟩,⟨(R u45 Z1892 45),Z6822,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2775 120)⟩,⟨⟨Z340,Z4216,Z340,Z340⟩,⟨(R u90 Z1337 90),Z5448,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6976 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2993⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4929 u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,Z5669,Z1523,Z1523⟩,⟨(R u109 Z2320 109),(R Z7261 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z997,(R Z5022 u76 76),Z997,Z997⟩,⟨Z1638,Z5850,Z1638,Z1638⟩,⟨(R u113 Z2554 113),Z7683,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,Z5306,Z1181,Z1181⟩,⟨Z1969,(R Z6850 u94 94),Z1969,Z1969⟩,(R u120 Z2822 120)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4496,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1385,Z5473,Z1385,Z1385⟩,⟨Z2206,(R (R Z7007 u70 70) u94 94),Z2206,Z2206⟩,Z3057⟩,⟨⟨Z764,(R Z4949 u76 76),Z764,Z764⟩,⟨Z1580,Z5744,Z1580,Z1580⟩,⟨(R u109 Z2358 109),(R Z7536 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u82 Z1029 82),(R Z5046 u76 76),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6026 u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7753 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3601⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1199,Z5377,Z1199,Z1199⟩,⟨Z2021,(R Z6877 u128 128),Z2021,Z2021⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4596,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,Z5496,Z1430,Z1430⟩,⟨(R u107 Z2239 107),(R Z7086 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4968 u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1601,Z5771,Z1601,Z1601⟩,⟨Z2456,Z7593,Z2456,Z2456⟩,Z3320⟩,⟨⟨(R Z1089 u81 81),Z5214,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u107 Z1818 107),(R Z6721 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2672 120),(R Z7784 u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4080 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u120 Z1242 120),Z5409,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u8 Z2056 8),(R (R Z6958 u70 70) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u43 Z530 43),Z4684,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1464 u76 76),Z5559,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2271 107),(R Z7141 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z960,(R Z5002 u76 76),Z960,Z960⟩,⟨Z1617,Z5808,Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R Z7643 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3432⟩,⟨⟨Z1119,Z5258,Z1119,Z1119⟩,⟨Z1862,Z6794,Z1862,Z1862⟩,⟨(R u113 Z2726 113),(R Z7839 u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3797,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,Z5287,Z1164,Z1164⟩,⟨(R u109 Z1930 109),Z6827,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787⟩,⟨⟨Z345,Z4236,Z345,Z345⟩,⟨(R u90 (R u82 Z1347 82) 90),Z5453,(R u90 (R u82 Z1347 82) 90),(R u90 (R u82 Z1347 82) 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6986 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 Z663 109),(R Z4934 u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1541 u26 26),Z5688,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2325 109),Z7502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z1007,(R Z5027 u76 76),Z1007,Z1007⟩,⟨Z1643,Z5860,Z1643,Z1643⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z7704 u94 94) u128 128),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨Z1187,Z5322,Z1187,Z1187⟩,⟨Z1990,(R Z6854 u94 94),Z1990,Z1990⟩,Z2833⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4556,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1408,Z5479,Z1408,Z1408⟩,⟨(R u43 Z2223 43),(R Z7017 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3070⟩,⟨⟨(R Z774 u80 80),(R Z4954 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1584,Z5753,Z1584,Z1584⟩,⟨(R u109 Z2363 109),(R Z7545 u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3267⟩,⟨⟨Z1042,(R Z5054 u76 76),Z1042,Z1042⟩,⟨Z1754,(R Z6460 u94 94),Z1754,Z1754⟩,⟨(R Z2649 u56 56),(R Z7770 u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3614⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨Z1206,Z5382,Z1206,Z1206⟩,⟨Z2032,(R Z6883 u128 128),Z2032,Z2032⟩,(R (R u120 Z2892 120) u128 128)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4616,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),Z5502,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2243 43),(R Z7109 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3105⟩,⟨⟨(R u90 (R u82 Z920 82) 90),(R Z4972 u76 76),(R u90 (R u82 Z920 82) 90),(R u90 (R u82 Z920 82) 90)⟩,⟨Z1605,Z5778,Z1605,Z1605⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7599 u94 94),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3326⟩,⟨⟨(R Z1094 u81 81),Z5219,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u107 Z1830 107),Z6734,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2681,(R Z7788 u94 94),Z2681,Z2681⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4088 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1275 u26 26),Z5416,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2064 8),(R (R Z6962 u70 70) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u107 Z556 107),Z4704,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1471,Z5567,Z1471,Z1471⟩,⟨(R Z2294 u76 76),(R Z7151 u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3169⟩,⟨⟨Z970,(R Z5007 u76 76),Z970,Z970⟩,⟨Z1621,Z5816,Z1621,Z1621⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7652 u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3439⟩,⟨⟨(R u82 Z1134 82),Z5263,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1876,Z6800,Z1876,Z1876⟩,⟨Z2754,(R Z7848 u128 128),Z2754,Z2754⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,Z5293,Z1168,Z1168⟩,⟨Z1955,(R Z6839 u94 94),Z1955,Z1955⟩,(R Z2810 u56 56)⟩,⟨⟨(R Z349 u72 72),Z4288,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5463,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2177,(R Z6997 u70 70),Z2177,Z2177⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4940 u76 76),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1572,Z5701,Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z7526,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3234⟩,⟨⟨(R u82 Z1018 82),(R Z5034 u76 76),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1656,Z5867,Z1656,Z1656⟩,⟨(R u49 Z2588 49),(R Z7733 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,Z5338,Z1191,Z1191⟩,⟨(R Z1994 u70 70),Z6865,(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u120 Z2870 120)⟩,⟨⟨(R u8 Z366 8),Z4569,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1412,Z5483,Z1412,Z1412⟩,⟨(R u107 Z2227 107),(R Z7022 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3076⟩,⟨⟨(R u16 Z783 16),(R Z4958 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1588,Z5759,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7569 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3274⟩,⟨⟨Z1067,Z5198,Z1067,Z1067⟩,⟨Z1770,(R (R Z6598 u94 94) u128 128),Z1770,Z1770⟩,⟨(R u120 Z2659 120),(R Z7776 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3883,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1213 8),Z5387,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2046,(R (R Z6900 u70 70) u128 128),Z2046,Z2046⟩,(R u113 Z2937 113)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4644,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1443 90),Z5527,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2247 43),(R Z7128 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u90 (R u82 Z926 82) 90),(R Z4977 u76 76),(R u90 (R u82 Z926 82) 90),(R u90 (R u82 Z926 82) 90)⟩,⟨Z1609,Z5786,Z1609,Z1609⟩,⟨(R u49 Z2502 49),(R Z7603 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3359⟩,⟨⟨Z1099,Z5226,Z1099,Z1099⟩,⟨Z1843,Z6740,Z1843,Z1843⟩,⟨(R u113 Z2708 113),(R (R Z7793 u94 94) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z4104 u76 76),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1281 90),Z5424,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 Z2078 120),(R Z6966 u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2983⟩,⟨⟨Z579,Z4732,Z579,Z579⟩,⟨Z1506,Z5580,Z1506,Z1506⟩,⟨(R u45 Z2306 45),Z7164,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3176⟩,⟨⟨(R Z984 u81 81),(R Z5013 u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1625,Z5825,Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R Z7656 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩,⟨⟨Z1150,Z5269,Z1150,Z1150⟩,⟨Z1882,Z6808,Z1882,Z1882⟩,Z2759,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24640 ok24640)
