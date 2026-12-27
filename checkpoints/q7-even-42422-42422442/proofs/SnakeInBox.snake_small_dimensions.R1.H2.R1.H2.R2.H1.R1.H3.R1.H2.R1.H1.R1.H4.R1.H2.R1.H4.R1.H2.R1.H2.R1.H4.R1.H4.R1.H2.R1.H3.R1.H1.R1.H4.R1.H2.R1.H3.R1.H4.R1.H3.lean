import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s25769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 10847144912192706764834) (lf 1008916280176607290) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 69823216705591) (lf 747687708834709540) (lf 69823216705591) (lf 69823216705591)) (lf 16577781927)) (node (node (lf 110511187370119) (lf 1144021518340046878) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550774955) (lf 129756533358700) (lf 12550774955) (lf 12550774955)) (node (lf 8412670172896167502018) (lf 1062953976402378814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13503584177088541573198)) (node (node (lf 3288473609) (lf 8855256889685120040976) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 17180549180) (lf 62126769446929) (lf 62126769446929)) (node (lf 1513271052682723344) (lf 1153051257985663012) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 17249001717)) (node (node (lf 7969822190145161576584) (lf 8855301933377975222302) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802102669479) (lf 801728704132038670) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056347) (lf 8707746005082144538672) (lf 2056347) (lf 2056347)) (lf 17248821441))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 9371873836529263165504) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325087) (lf 1044926383753330726) (lf 12819325087) (lf 12819325087)) (lf 132506789388489)) (node (node (lf 2885804043) (lf 1080963977066709046) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723173) (lf 1099000915631702052) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047028745) (lf 1153012775078117412) (lf 7047028745) (lf 7047028745)) (lf 62129856946281)) (node (node (lf 7748434236364146507923) (lf 1080987065535823888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766697) (lf 87970057519112) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098995421161226388) (lf 792726996932493354) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153056760913527000)) (node (node (lf 1269909) (lf 1008906383363850280) (lf 1269909) (lf 1269909)) (node (lf 3825655833) (lf 792711603769704462) (lf 3825655833) (lf 3825655833)) (node (lf 876645) (lf 140749434224690) (lf 876645) (lf 876645)) (lf 3244303))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 1080987070099226708) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047702576) (lf 96767761154096) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906726091)) (node (node (lf 1417349) (lf 123158993854540) (lf 1417349) (lf 1417349)) (node (lf 12819243175) (lf 950367284923760682) (lf 12819243175) (lf 12819243175)) (node (lf 13893214411) (lf 8560081973902582349860) (lf 13893214411) (lf 13893214411)) (lf 132507057856689)) (node (node (lf 10671562903) (lf 8855274908481676066840) (lf 10671562903) (lf 10671562903)) (node (lf 3825623061) (lf 8560036922513145774088) (lf 3825623061) (lf 3825623061)) (node (lf 1827015) (lf 1044928579018129450) (lf 1827015) (lf 1827015)) (lf 16846250171)) (node (node (lf 10805829777) (lf 1008906383632285740) (lf 10805829777) (lf 10805829777)) (node (lf 12416524441) (lf 6567779561946705330196) (lf 12416524441) (lf 12416524441)) (node (lf 8929278100447367282850) (lf 1044939574134423612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 1004403881905946644) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231053472) (lf 101165807665208) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15906726061)) (node (node (lf 113809185431687) (lf 6862900443329807499280) (lf 113809185431687) (lf 113809185431687)) (node (lf 855780697633505422) (lf 1062965522348212272) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1071978770998051014) (lf 855774093315112996) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16443662549)) (node (node (lf 10330573028832560971784) (lf 6346436652957855711262) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7852236821) (lf 855758700152324104) (lf 7852236821) (lf 7852236821)) (node (lf 1843417) (lf 1153019372953288752) (lf 1843417) (lf 1843417)) (lf 141304358985967)) (node (node (lf 352291) (lf 1008911881861595190) (lf 352291) (lf 352291)) (node (lf 1126004372998078618) (lf 1153018271562596372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676933) (lf 1153051259730493502) (lf 15906676933) (lf 15906676933)) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 12282306727) (lf 1008922877246472250) (lf 12282306727) (lf 12282306727)) (node (lf 12953575611) (lf 828752502127525924) (lf 12953575611) (lf 12953575611)) (lf 13282160193960349040680)) (node (node (lf 110512261111941) (lf 900827139132686376) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772115115) (lf 1004393987374891044) (lf 15772115115) (lf 15772115115)) (node (lf 8412670172895966150788) (lf 1062977066146562152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175194347)) (node (node (lf 11879456911) (lf 8855274904083629555728) (lf 11879456911) (lf 11879456911)) (node (lf 11216124835161333661712) (lf 140752455237700) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1990867) (lf 792724797909237798) (lf 1990867) (lf 1990867)) (lf 17249001657)) (node (node (lf 3959676955) (lf 8855364983772758523934) (lf 3959676955) (lf 3959676955)) (node (lf 100617327796375) (lf 1098966279539032078) (lf 100617327796375) (lf 100617327796375)) (node (lf 1040479) (lf 8781713125362212110384) (lf 1040479) (lf 1040479)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 9372026958916594040896) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114325175) (lf 792727003643379754) (lf 17114325175) (lf 17114325175)) (lf 128108474212521)) (node (node (lf 1663115) (lf 123157785894970) (lf 1663115) (lf 1663115)) (node (lf 11611234469) (lf 950356289538883622) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906181) (lf 765702100633337892) (lf 128107668906181) (lf 128107668906181)) (lf 7584210993)) (node (node (lf 10268876947) (lf 8855148807692109463576) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 1098966279136378888) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 9002803834970951778346) (lf 679959) (lf 679959)) (lf 1153056760108089528)) (node (node (lf 10551960982613777399830) (lf 7379562412976084877352) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362543145) (lf 140747018305550) (lf 4362543145) (lf 4362543145)) (node (lf 1990885) (lf 855785088431390776) (lf 1990885) (lf 1990885)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 878285499884830736) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 950352988990685192) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691389089) (lf 1062946279820984368) (lf 106115691389089) (lf 106115691389089)) (lf 16040943787)) (node (node (lf 918828891648376964) (lf 123159530725460) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 16040583345) (lf 1098994318964588586) (lf 16040583345) (lf 16040583345)) (node (lf 8634004080183119200394) (lf 801730897652367396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1085498367919587504)) (node (node (lf 12282159251) (lf 1008916277894905880) (lf 12282159251) (lf 12282159251)) (node (lf 7852236851) (lf 7231889363602151653384) (lf 7852236851) (lf 7852236851)) (node (lf 1630359) (lf 140748897353770) (lf 1630359) (lf 1630359)) (lf 17248985325)) (node (node (lf 106113677910169) (lf 1008916279237083180) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638710399019) (lf 1153011674492731412) (lf 34638710399019) (lf 34638710399019)) (node (lf 7047258181) (lf 1044942872669356092) (lf 7047258181) (lf 7047258181)) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 954870333587488792) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289417) (lf 116010289201200) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630403) (lf 1062950677867495480) (lf 1630403) (lf 1630403)) (lf 16175177933)) (node (node (lf 10671480971) (lf 8855148803294062952464) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731336846) (lf 140752455073840) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092016033906830) (lf 1071946878650122276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443547861)) (node (node (lf 88520954912905) (lf 8855211861385427648542) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930791) (lf 1071931485487333384) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777817) (lf 8707691961886615994416) (lf 1777817) (lf 1777817)) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 1008918478931460150) (lf 1466531) (lf 1466531)) (node (lf 4362575931) (lf 9002812830075578630164) (lf 4362575931) (lf 4362575931)) (lf 15369543845) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 7600959383852160712768) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691372703) (lf 1044925284241702948) (lf 106115691372703) (lf 106115691372703)) (lf 13282160193960214593576)) (node (node (lf 110512261243017) (lf 927848737165393964) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350187) (lf 1004399484933111844) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490512007) (lf 1099008062188847212) (lf 13490512007) (lf 13490512007)) (lf 17114734831)) (node (node (lf 11879456905) (lf 8855301925681393827856) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 639585917903945736) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 828753594928267302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248985273)) (node (node (lf 1532059) (lf 9372026940224896368670) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651925158) (lf 7010501416418004992014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2089183) (lf 8707691962986127622194) (lf 2089183) (lf 2089183)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 1080987069293920328) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 855777398426681386) (lf 1581121) (lf 1581121)) (lf 15638012073)) (node (node (lf 1187979) (lf 927848738507571264) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 1044957720237375526) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874296258756) (lf 8707628904894762926116) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7584161841)) (node (node (lf 14295441557) (lf 7822176175558769311768) (lf 14295441557) (lf 14295441557)) (node (lf 133602945163411) (lf 6493992579054663139336) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777875) (lf 8707664936990316838954) (lf 1777875) (lf 1777875)) (lf 2089211)) (node (node (lf 105014166282391) (lf 1008916278968647720) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115288719529) (lf 801728704534691860) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990887) (lf 1071957873766400056) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 878307490117713936) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289447) (lf 122604673794056) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744801) (lf 828760198708920370) (lf 141300197744801) (lf 141300197744801)) (lf 62129722466349)) (node (node (lf 9961593089371192508422) (lf 131956428636227) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040419495) (lf 950360688256548912) (lf 16040419495) (lf 16040419495)) (node (lf 13758980293) (lf 1153019372147982372) (lf 13758980293) (lf 13758980293)) (lf 16846332147)) (node (node (lf 6715326495144419672198) (lf 7822347312344609701912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094107685) (lf 7010555456314998652936) (lf 4094107685) (lf 4094107685)) (node (lf 5973385289) (lf 8707908131370195288106) (lf 5973385289) (lf 5973385289)) (lf 16779215084)) (node (node (lf 12953329817) (lf 1080987067414872108) (lf 12953329817) (lf 12953329817)) (node (lf 94905178124557991190806554) (lf 765693304540315668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852564549) (lf 1062977062656868412) (lf 7852564549) (lf 7852564549)) (lf 3244331))) (node (node (node (lf 79791760605864921497911300) (lf 1080971123154092056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 116010826072120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115941660810297348) (lf 104464342564924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676909)) (node (node (lf 113810124955783) (lf 1008898685171728400) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941055115281) (lf 122607895019576) (lf 26941055115281) (lf 26941055115281)) (node (lf 7583948873) (lf 9002866882067200196644) (lf 7583948873) (lf 7583948873)) (lf 2089207)) (node (node (lf 119309428007061) (lf 8855256897381701435422) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407757334) (lf 1153029265873731592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608356753915930) (lf 1044931877553012784) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249067233)) (node (node (lf 125905692598437) (lf 1080987068085960758) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 9002839851673342902292) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 8855355995265201438784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117023) (lf 792724804620124198) (lf 140200686117023) (lf 140200686117023)) (lf 15638257865)) (node (node (lf 7379454317793297612932) (lf 1144021519279570988) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477723179) (lf 122606552842276) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646665) (lf 6494001601647080685604) (lf 1646665) (lf 1646665)) (lf 16040911055)) (node (node (lf 10134659219) (lf 9371864802941729341456) (lf 10134659219) (lf 10134659219)) (node (lf 16174686377) (lf 765699906710355976) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070630109380) (lf 1044926379994873894) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17248887001)) (node (node (lf 12550627475) (lf 7822194198753371848744) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 747675607495917582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062240) (lf 855781789896507442) (lf 123709958062240) (lf 123709958062240)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 1080987069562355788) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738222010417) (lf 1098971778305130538) (lf 35738222010417) (lf 35738222010417)) (lf 7315742763)) (node (node (lf 13758734475) (lf 1144021520621748288) (lf 13758734475) (lf 13758734475)) (node (lf 11879669927) (lf 950357389318963242) (lf 11879669927) (lf 11879669927)) (node (lf 1044953874296258696) (lf 6789194542823244169252) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 141303419363561)) (node (node (lf 2080579607) (lf 7084369463003828371480) (lf 2080579607) (lf 2080579607)) (node (lf 1089973376418857106) (lf 8707601867903835865096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777815) (lf 9002839863767970807850) (lf 1777815) (lf 1777815)) (lf 17114816755)) (node (node (lf 8191210140627843104910) (lf 1008919577503580200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416639145) (lf 1062937482922655764) (lf 12416639145) (lf 12416639145)) (node (lf 1925315) (lf 1153025970560024632) (lf 1925315) (lf 1925315)) (lf 3178789))) (node (node (node (lf 10134610055) (lf 1080971122617221136) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 140752454795278) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197630113) (lf 1062947379332612146) (lf 141300197630113) (lf 141300197630113)) (lf 16175177963)) (node (node (lf 87420906365067) (lf 7084234350616960499728) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819161231) (lf 950367285326413872) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 8707691955289546227748) (lf 1695823) (lf 1695823)) (lf 9224480056519836713138)) (node (node (lf 10330573011789929414664) (lf 9371900836136794882072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7852204069) (lf 1153018270757289992) (lf 7852204069) (lf 7852204069)) (node (lf 14564368585) (lf 6789203556619568693296) (lf 14564368585) (lf 14564368585)) (lf 14093884496544365527102)) (node (node (lf 15101075617) (lf 1008908583326662710) (lf 15101075617) (lf 15101075617)) (node (lf 102816351084699) (lf 6789194534027151147028) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 1099008059235991612) (lf 16443580645) (lf 16443580645)) (lf 3178801))) (node (node (node (lf 84122371432583) (lf 927848736225869854) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520700901422022666) (lf 116011228725310) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 112713432342661) (lf 130852622024764) (lf 112713432342661) (lf 112713432342661)) (lf 69826572574823)) (node (node (lf 1187857) (lf 8855211853688846254096) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 127558314950716) (lf 62125695672337) (lf 62125695672337)) (node (lf 5167980561) (lf 8707908128071660404772) (lf 5167980561) (lf 5167980561)) (lf 16577880247)) (node (node (lf 6789122479188201341064) (lf 8855274911780210950174) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669491) (lf 738678309348737038) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 140749300006960) (lf 2056403) (lf 2056403)) (lf 2105585)) (node (node (lf 1026913085091496068) (lf 7600923351756606799930) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211743) (lf 1098959680723976212) (lf 35738356211743) (lf 35738356211743)) (lf 16577798375) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 1008918479199895610) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 69823216705567) (lf 765702107344224292) (lf 69823216705567) (lf 69823216705567)) (lf 15503777959)) (node (node (lf 110512261111943) (lf 774711505823563816) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234443) (lf 129757338665068) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 1098982773421408318) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13503584177088541540430)) (node (node (lf 1225005488064806920) (lf 9371765723749927010320) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11215908654132547092496) (lf 17181597756) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 1153055656032239652) (lf 696403) (lf 696403)) (lf 16577896681)) (node (node (lf 7969822190145161560200) (lf 9371810767442782191646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642841255) (lf 828750301896310798) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126021966727823514) (lf 1153029268558086192) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 17248952545))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 1008922877649125440) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325179) (lf 1071947981517602854) (lf 17114325179) (lf 17114325179)) (lf 132506789388457)) (node (node (lf 1171595) (lf 1080971125167358006) (lf 1171595) (lf 1171595)) (node (lf 11068532865974057410596) (lf 140751649669156) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 128106595147973) (lf 6494019616045590200356) (lf 128106595147973) (lf 128106595147973)) (lf 7584211053)) (node (node (lf 1220629) (lf 1144037460319125520) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 855771899257929736) (lf 132503030833321) (lf 132503030833321)) (node (lf 974937) (lf 7010555475006696325162) (lf 974937) (lf 974937)) (lf 1153056760913526968)) (node (node (lf 1319061) (lf 7084387486198430908456) (lf 1319061) (lf 1319061)) (node (lf 35737953558569) (lf 882783596854083598) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 8707718984583891894322) (lf 876647) (lf 876647)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 1144037464882528340) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047669808) (lf 855780696961564720) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906726059)) (node (node (lf 1679493) (lf 123158994116684) (lf 1679493) (lf 1679493)) (node (lf 11879637135) (lf 1044951123436044330) (lf 11879637135) (lf 11879637135)) (node (lf 15772262603) (lf 8707655926492527198244) (lf 15772262603) (lf 15772262603)) (lf 141303419347121)) (node (node (lf 10268893319) (lf 7379562404179991855128) (lf 10268893319) (lf 10268893319)) (node (lf 7852204083) (lf 1153012773199069192) (lf 7852204083) (lf 7852204083)) (node (lf 2023647) (lf 1062942977796046890) (lf 2023647) (lf 2023647)) (lf 17249034485)) (node (node (lf 12953329823) (lf 8855256905078282829868) (lf 12953329823) (lf 12953329823)) (node (lf 864792845495894168) (lf 6789140490831622602772) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1876069) (lf 1062953972912341052) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 7305658333200028598407) (lf 900827138058944536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 122605479100436) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027619828400288) (lf 855785095008075832) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16175177957)) (node (node (lf 10671497359) (lf 7084261372214724771856) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176731369638) (lf 1062972119417978928) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 999912930287337614) (lf 882795691481989156) (lf 999912930287337614) (lf 999912930287337614)) (lf 2007269)) (node (node (lf 84122774184073) (lf 6862945487022662680606) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852040213) (lf 882780298319200264) (lf 7852040213) (lf 7852040213)) (node (lf 15101272217) (lf 828759092486406192) (lf 15101272217) (lf 15101272217)) (lf 9445881521099734106334)) (node (node (lf 1351843) (lf 8855301946572114755638) (lf 1351843) (lf 1351843)) (node (lf 1126004372998013082) (lf 6789203541226405904404) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676901) (lf 8707908145663846449220) (lf 15906676901) (lf 15906676901)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 11342766215) (lf 1080987068354396218) (lf 11342766215) (lf 11342766215)) (node (lf 106115691405471) (lf 90170691387428) (lf 106115691405471) (lf 106115691405471)) (lf 108807456308923179341512744)) (node (node (lf 92919001391241) (lf 123156577935400) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913990596238000266) (lf 950352990869733412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 1071984265401319528) (lf 5302198343) (lf 5302198343)) (lf 140203907735783)) (node (node (lf 88520417992841) (lf 9371783738148436525072) (lf 88520417992841) (lf 88520417992841)) (node (lf 11216124835161333628944) (lf 140753059438696) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1728659) (lf 7010555472807673069606) (lf 1728659) (lf 1728659)) (lf 16577798329)) (node (node (lf 1302683) (lf 1008922875367424030) (lf 1302683) (lf 1302683)) (node (lf 135801968418983) (lf 140748226936846) (lf 135801968418983) (lf 135801968418983)) (node (lf 778271) (lf 9003074054247129382960) (lf 778271) (lf 778271)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 1008918480139419720) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551833759) (lf 801734202898137130) (lf 140200551833759) (lf 140200551833759)) (lf 16175145161)) (node (node (lf 13624270987) (lf 123158390063162) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 1004399485067329574) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 7010528450110397169700) (lf 119310502109321) (lf 119310502109321)) (lf 7584194665)) (node (node (lf 117108257235091) (lf 6346436649659320827928) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 140748226887688) (lf 3959873587) (lf 3959873587)) (node (lf 778263) (lf 1153018273038991402) (lf 778263) (lf 778263)) (lf 1153055660596461752)) (node (node (lf 10551960982613777399822) (lf 7527136365566029725736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543129) (lf 738678309751390228) (lf 4362543129) (lf 4362543129)) (node (lf 1876163) (lf 882806686598266936) (lf 1876163) (lf 1876163)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 878288798419763216) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 950356287525617672) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744825) (lf 1071953479075741744) (lf 141300197744825) (lf 141300197744825)) (lf 15772246187)) (node (node (lf 1171471) (lf 123159530987604) (lf 1171471) (lf 1171471)) (node (lf 16040468623) (lf 140751649718314) (lf 16040468623) (lf 16040468623)) (node (lf 1679437) (lf 8707664933691781955620) (lf 1679437) (lf 1679437)) (lf 1153054011731837104)) (node (node (lf 10671546503) (lf 8855337958876459368472) (lf 10671546503) (lf 10671546503)) (node (lf 3422855189) (lf 8560054936911655288840) (lf 3422855189) (lf 3422855189)) (node (lf 2023575) (lf 8707718980185845383210) (lf 2023575) (lf 2023575)) (lf 140754267570412)) (node (node (lf 123705863954585) (lf 1008918478260371500) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064487979) (lf 6494019607249497178132) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 1062957271447273532) (lf 7047258149) (lf 7047258149)) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 123156242300952) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160329) (lf 122607358967856) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663171) (lf 1071957877122252856) (lf 1663171) (lf 1663171)) (lf 16175177901)) (node (node (lf 113810124955787) (lf 9371657637358869921808) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176328683662) (lf 122607492366386) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5302231113) (lf 1098968476816998436) (lf 5302231113) (lf 5302231113)) (lf 2023543)) (node (node (lf 101715631349909) (lf 6863008537417445982238) (lf 101715631349909) (lf 101715631349909)) (node (lf 93694038668630720082395158) (lf 1098953083654209544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007709) (lf 9002839867066505691184) (lf 1007709) (lf 1007709)) (lf 9408965512754617893054)) (node (node (lf 3020234789) (lf 8855364996966898057270) (lf 3020234789) (lf 3020234789)) (node (lf 35738222026797) (lf 1153019371074240532) (lf 35738222026797) (lf 35738222026797)) (lf 1892455) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 1008916280579260480) (lf 12282290311) (lf 12282290311)) (node (lf 140200686117047) (lf 1062939682751217700) (lf 140200686117047) (lf 140200686117047)) (lf 16175145191)) (node (node (lf 6198790635083801870468) (lf 123156846370860) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416811) (lf 1004400584444756004) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503843527) (lf 140753327358060) (lf 15503843527) (lf 15503843527)) (lf 16175194319)) (node (node (lf 11879587985) (lf 9371810759746200797200) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 666607515668217864) (lf 16174686381) (lf 16174686381)) (node (lf 102762089264516544363790356) (lf 8560118003799113007142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443580633)) (node (node (lf 10671579283) (lf 6715389554328785485864) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 8560027918612425900046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826975) (lf 8781478939281100046386) (lf 1826975) (lf 1826975)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 1144037464077221960) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260921) (lf 1044928582776586282) (lf 35738356260921) (lf 35738356260921)) (lf 8855486620552901755048)) (node (node (lf 11611021451) (lf 123158188548160) (lf 11611021451) (lf 11611021451)) (node (lf 15906250925) (lf 140752454991910) (lf 15906250925) (lf 15906250925)) (node (lf 972888033719779464) (lf 8781415881189735350308) (lf 972888033719779464) (lf 972888033719779464)) (lf 132507192107241)) (node (node (lf 117108257235077) (lf 1008898685708599320) (lf 117108257235077) (lf 117108257235077)) (node (lf 837769598262853778) (lf 738665109706276872) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827033) (lf 9002812842170206535722) (lf 1827033) (lf 1827033)) (lf 2056435)) (node (node (lf 105014166282383) (lf 8855337967672552390696) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288719513) (lf 828750302298963988) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892547) (lf 1098979471933276216) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 123156242235408) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 140752454746120) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115288670369) (lf 97867272781874) (lf 106115288670369) (lf 106115288670369)) (lf 13429734148749317144620)) (node (node (lf 9961593097067841052682) (lf 131956429316208) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12819193999) (lf 1004403883784994864) (lf 12819193999) (lf 12819193999)) (node (lf 15906480331) (lf 828752495416639524) (lf 15906480331) (lf 15906480331)) (lf 16443662515)) (node (node (lf 1253401) (lf 1008919576429838360) (lf 1253401) (lf 1253401)) (node (lf 4094107669) (lf 7231916385199915925512) (lf 4094107669) (lf 4094107669)) (node (lf 5973385241) (lf 8781713122063677227050) (lf 5973385241) (lf 5973385241)) (lf 17181868268)) (node (node (lf 15100813465) (lf 1144037462198173740) (lf 15100813465) (lf 15100813465)) (node (lf 105015911276715) (lf 8707628896098669903892) (lf 105015911276715) (lf 105015911276715)) (node (lf 7852564517) (lf 1071984262045827132) (lf 7852564517) (lf 7852564517)) (lf 3309867))) (node (node (node (lf 79791760605869319544422404) (lf 878294296917508126) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118009301034123400) (lf 122607895838776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681115943859833552900) (lf 107762877497404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906480301)) (node (node (lf 13892706439) (lf 8855193839290336739344) (lf 13892706439) (lf 13892706439)) (node (lf 62125695672361) (lf 1004407182856798264) (lf 62125695672361) (lf 62125695672361)) (node (lf 5302198289) (lf 1153025969217847332) (lf 5302198289) (lf 5302198289)) (lf 2023655)) (node (node (lf 101715631349897) (lf 9371765731446508404766) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091763) (lf 8707908112678497615880) (lf 105015777091763) (lf 105015777091763)) (node (lf 2056415) (lf 1062946276330930224) (lf 2056415) (lf 2056415)) (lf 17249067201)) (node (node (lf 774711505958748292) (lf 1144037462869262390) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244535) (lf 1153022669609173012) (lf 35738356244535) (lf 35738356244535)) (lf 7449927719) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9371864829330008408128) (lf 1384489) (lf 1384489)) (node (lf 12819325111) (lf 801732003874881574) (lf 12819325111) (lf 12819325111)) (lf 15638257833)) (node (node (lf 7379454317793767399558) (lf 927848737836482614) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350181) (lf 1044957720103157796) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 6789149506826970382372) (lf 7047028805) (lf 7047028805)) (lf 17114718415)) (node (node (lf 12013707411) (lf 1008919575892967440) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 792721504474628104) (lf 12953460881) (lf 12953460881)) (node (lf 972894631594852500) (lf 1062940778772791334) (lf 972894631594852500) (lf 972894631594852500)) (lf 17248886969)) (node (node (lf 12550627467) (lf 1008900885805629480) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 765690006005432334) (lf 1515577) (lf 1515577)) (node (lf 1153045214564909216) (lf 1062947375842558002) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 1144037464345657420) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806208975238779568176) (lf 140748898172970) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449960491)) (node (node (lf 1187973) (lf 954873085252239432) (lf 1187973) (lf 1187973)) (node (lf 12819243179) (lf 950360687853895722) (lf 12819243179) (lf 12819243179)) (node (lf 1044953874296242312) (lf 792723698397610020) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507192074417)) (node (node (lf 3691192343) (lf 1008906382290108440) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 1153011673687425032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728711) (lf 1153022671085568042) (lf 1728711) (lf 1728711)) (lf 17114816747)) (node (node (lf 8191210140627843072142) (lf 8855364989270316662824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416639129) (lf 1098966279941685268) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 8707908139066776682552) (lf 1925283) (lf 1925283)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 1144021517400522768) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 950349691261059092) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194036617376) (lf 1071954578587369522) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507057873101)) (node (node (lf 113809185431691) (lf 1008889889078575120) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040583335) (lf 1004410480854859824) (lf 16040583335) (lf 16040583335)) (node (lf 7449731087) (lf 8781478931584518651940) (lf 7449731087) (lf 7449731087)) (lf 2007157)) (node (node (lf 10330573028832560988180) (lf 1080987066072694808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7852204053) (lf 801715504489578504) (lf 7852204053) (lf 7852204053)) (node (lf 1777877) (lf 801737494722134064) (lf 1777877) (lf 1777877)) (lf 14093884494345342271550)) (node (node (lf 8265006124671624741008) (lf 8855274924974350483510) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 138001260109995) (lf 792714902304587796) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 140753326932028) (lf 15638241477) (lf 15638241477)) (lf 3211569))) (node (node (node (lf 92918464454791) (lf 954870333990141982) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380184383522) (lf 122608298491966) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 125908377215173) (lf 134151156957244) (lf 125908377215173) (lf 125908377215173)) (lf 69826572574799)) (node (node (lf 26939175854089) (lf 6863008529720864587792) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 129756532932668) (lf 35737416572945) (lf 35737416572945)) (node (lf 7583932433) (lf 8781695104366632828964) (lf 7583932433) (lf 7583932433)) (lf 17114783975)) (node (node (lf 7969714099905612644488) (lf 9371783745845017919518) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091751) (lf 747685508603494414) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 8707718983484380266544) (lf 1728667) (lf 1728667)) (lf 2105569)) (node (node (lf 1026915284114751620) (lf 1008911882130030650) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956087) (lf 140747420958740) (lf 69823350956087) (lf 69823350956087)) (lf 15638257863) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 8855364999165921312826) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672799) (lf 792723705108496420) (lf 69823216672799) (lf 69823216672799)) (lf 9076870068535266164902)) (node (node (lf 84122371432581) (lf 878296496611885096) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 130856044986478) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 1062957274937262148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13503584176538450182222)) (node (node (lf 9731956873) (lf 7084387473004291375120) (lf 9731956873) (lf 9731956873)) (node (lf 11216124835161333661736) (lf 17180647484) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1745107) (lf 765703200144965670) (lf 1745107) (lf 1745107)) (lf 16577896633)) (node (node (lf 2080595987) (lf 1008916278297559070) (lf 2080595987) (lf 2080595987)) (node (lf 105015642841239) (lf 87970460172302) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241820749) (lf 8707908134668730171440) (lf 6241820749) (lf 6241820749)) (lf 17248952513))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 1080987068757049408) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551866527) (lf 1098969579281874982) (lf 140200551866527) (lf 140200551866527)) (lf 15638241481)) (node (node (lf 1269899) (lf 1144021519950659638) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 140752454975524) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 6567806592340562624548) (lf 110514274869385) (lf 110514274869385)) (lf 7584211049)) (node (node (lf 5704425491) (lf 9372026932528314974224) (lf 5704425491) (lf 5704425491)) (node (lf 132503030800529) (lf 882793497022201864) (lf 132503030800529) (lf 132503030800529)) (node (lf 729111) (lf 8560081977201117233194) (lf 729111) (lf 729111)) (lf 1153056760913395896)) (node (node (lf 10738679956) (lf 1008908582387138600) (lf 10738679956) (lf 10738679956)) (node (lf 35737953558553) (lf 1062927584633257998) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 9003074055346641010738) (lf 1892581) (lf 1892581)) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 1144046261780856944) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187618913452080) (lf 882802294725836848) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16846282987)) (node (node (lf 13758734469) (lf 123159128334414) (lf 13758734469) (lf 13758734469)) (node (lf 16040468647) (lf 1062965521945559082) (lf 16040468647) (lf 16040468647)) (node (lf 15772278987) (lf 1153018272636338212) (lf 15772278987) (lf 15772278987)) (lf 141303419314353)) (node (node (lf 12282175639) (lf 1008911879848329240) (lf 12282175639) (lf 12282175639)) (node (lf 4094058533) (lf 6494019600652427411464) (lf 4094058533) (lf 4094058533)) (node (lf 1826967) (lf 1071950177185005610) (lf 1826967) (lf 1826967)) (lf 17249034477)) (node (node (lf 15100813471) (lf 1008908582655574060) (lf 15100813471) (lf 15100813471)) (node (lf 1531963) (lf 738671706776043540) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 1098982770468175932) (lf 7315726437) (lf 7315726437)) (lf 3211559))) (node (node (node (lf 1122313) (lf 918841536568459288) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 116009483894820) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 882806692772347960) (lf 565315) (lf 565315)) (lf 132507057823949)) (node (node (lf 113810124972175) (lf 7526983229984559317008) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071953479747289230) (lf 1071972721602969648) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1071978770998050958) (lf 1044925280483246116) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2007253)) (node (node (lf 88520954929289) (lf 1008898686111252510) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 1044909887320457224) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 7010591507102250238000) (lf 1777865) (lf 1777865)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 9371810780636921724982) (lf 1368227) (lf 1368227)) (node (lf 1126002723126591642) (lf 801722101559345172) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443547845) (lf 8781713156148537688168) (lf 16443547845) (lf 16443547845)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 1144037463137697850) (lf 15503532199) (lf 15503532199)) (node (lf 140200686117051) (lf 855774099891798052) (lf 140200686117051) (lf 140200686117051)) (lf 13282128667113555558440)) (node (node (lf 110511187435657) (lf 123158389915688) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 1004396186398179364) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 1099005863165591656) (lf 13893181639) (lf 13893181639)) (lf 132507192058063)) (node (node (lf 97316511015049) (lf 7379562399781945344016) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686313) (lf 140753462091886) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 8560081975002093977638) (lf 1744981) (lf 1744981)) (lf 17248985321)) (node (node (lf 1269907) (lf 1080987066475347998) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 6272631653468280750094) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843423) (lf 1153051258790969392) (lf 1843423) (lf 1843423)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 1008919579651063880) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325151) (lf 828755800662409258) (lf 17114325151) (lf 17114325151)) (lf 16175145129)) (node (node (lf 11476885643) (lf 900827140743299136) (lf 11476885643) (lf 11476885643)) (node (lf 15906218155) (lf 1004403883113906214) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 7231889378995314442276) (lf 128106595131529) (lf 128106595131529)) (lf 62129722695729)) (node (node (lf 14295408787) (lf 6715371531134182948888) (lf 14295408787) (lf 14295408787)) (node (lf 102816619585683) (lf 6125057697579801018376) (lf 102816619585683) (lf 102816619585683)) (node (lf 974871) (lf 6789203553321033809962) (lf 974871) (lf 974871)) (lf 2056315)) (node (node (lf 10551960982613777367054) (lf 1008911880922071080) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 3825541145) (lf 747685509006147604) (lf 3825541145) (lf 3825541145)) (node (lf 1876131) (lf 1044936275599523896) (lf 1876131) (lf 1876131)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 878294295977984016) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222823) (lf 1004399483054063624) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691323553) (lf 1098975076840013872) (lf 106115691323553) (lf 106115691323553)) (lf 9224444023324234301610)) (node (node (lf 43432789811215) (lf 131956428636195) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819194023) (lf 140752455024682) (lf 12819194023) (lf 12819194023)) (node (lf 7315497029) (lf 8781451909986754379812) (lf 7315497029) (lf 7315497029)) (lf 1153054011731804336)) (node (node (lf 12282224791) (lf 1008918476918194200) (lf 12282224791) (lf 12282224791)) (node (lf 7852154917) (lf 8707628889501600137224) (lf 7852154917) (lf 7852154917)) (node (lf 9076798002143725928598) (lf 8560172049193664806954) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17181917428)) (node (node (lf 106113677910161) (lf 1008919577772015660) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576115755) (lf 6567806583544469602324) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315693637) (lf 1071964470836232252) (lf 7315693637) (lf 7315693637)) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 123158389784600) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 116010423418930) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 1098979474886524984) (lf 46734412161093) (lf 46734412161093)) (lf 132507057627309)) (node (node (lf 13892706443) (lf 7084306408210998558736) (lf 13892706443) (lf 13892706443)) (node (lf 1450033) (lf 1099000916571226162) (lf 1450033) (lf 1450033)) (node (lf 7583948877) (lf 140748494700580) (lf 7583948877) (lf 7583948877)) (lf 8523800631)) (node (node (lf 101715094446217) (lf 7084369466302363254814) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407855654) (lf 140746615652360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 855780690384879664) (lf 761883) (lf 761883)) (lf 2105599)) (node (node (lf 88255274378863047984037892) (lf 1008922876978036790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124077) (lf 828743699323617300) (lf 4094124077) (lf 4094124077)) (lf 7449944167) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 8855337980866691924032) (lf 15503646887) (lf 15503646887)) (node (lf 12953575583) (lf 1098968479770247204) (lf 12953575583) (lf 12953575583)) (lf 132506789404873)) (node (node (lf 7379382255801213173892) (lf 123158389948460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898341) (lf 1004403882979688484) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165191) (lf 140753461575790) (lf 13893165191) (lf 13893165191)) (lf 17114718443)) (node (node (lf 792721505079378056) (lf 1008916277358034960) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12953460905) (lf 738678308946083848) (lf 12953460905) (lf 12953460905)) (node (lf 102762974726248130400632852) (lf 855775192826740774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443580601)) (node (node (lf 10671579275) (lf 6862963506918730334248) (lf 10671579275) (lf 10671579275)) (node (lf 9076626847213796245654) (lf 8707601871202370748430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441441) (lf 9002839868166017318962) (lf 141302345441441) (lf 141302345441441)) (lf 3211529))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 1008919579919499340) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260913) (lf 1062942981286101034) (lf 35738356260913) (lf 35738356260913)) (lf 1925227)) (node (node (lf 1417355) (lf 123158390112320) (lf 1417355) (lf 1417355)) (node (lf 15906218149) (lf 950356289807319082) (lf 15906218149) (lf 15906218149)) (node (lf 1044945627757707400) (lf 1153014974101405732) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 141303419363565)) (node (node (lf 14295408773) (lf 8855193843688383250456) (lf 14295408773) (lf 14295408773)) (node (lf 1089973376620322978) (lf 7231862342004387381256) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777863) (lf 828755793951522858) (lf 1777863) (lf 1777863)) (lf 2056427)) (node (node (lf 8191075032088930599054) (lf 9371846801737359360040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526455) (lf 87970862825492) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 140749836877880) (lf 1892515) (lf 1892515)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 123154966536208) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 1004384090293698574) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197695665) (lf 855781796473192498) (lf 141300197695665) (lf 141300197695665)) (lf 110016382146554406048989228)) (node (node (lf 9961593097067841052678) (lf 139653010448510) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16040583339) (lf 116010288382000) (lf 16040583339) (lf 16040583339)) (node (lf 15906480325) (lf 7010591500505180471332) (lf 15906480325) (lf 15906480325)) (lf 16577880243)) (node (node (lf 31337759285257) (lf 1008922874964770840) (lf 31337759285257) (lf 31337759285257)) (node (lf 7852236857) (lf 8560081958509419560968) (lf 7852236857) (lf 7852236857)) (node (lf 5973286937) (lf 9003074050948594499626) (lf 5973286937) (lf 5973286937)) (lf 2089087)) (node (node (lf 12953329809) (lf 9372026947921477763116) (lf 12953329809) (lf 12953329809)) (node (lf 105015911211163) (lf 9002776801278559600660) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778560549) (lf 140753058463804) (lf 6778560549) (lf 6778560549)) (lf 3326251))) (node (node (node (lf 79791760605869320014209030) (lf 819744752982736926) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560118009301034107016) (lf 14161281084) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111747322053) (lf 127554087092284) (lf 117111747322053) (lf 117111747322053)) (lf 8855504637150434525356)) (node (node (lf 13892837519) (lf 7379472327789397770256) (lf 13892837519) (lf 13892837519)) (node (lf 35737416605713) (lf 1071979319209607224) (lf 35737416605713) (lf 35737416605713)) (node (lf 7583948817) (lf 8560172045895129923620) (lf 7583948817) (lf 7583948817)) (lf 2023607)) (node (node (lf 119307817394313) (lf 7084387480700872769566) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107957927) (lf 6567707501054132387854) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 1071953475719888944) (lf 1826971) (lf 1826971)) (lf 17249067249)) (node (node (lf 1026915284316102818) (lf 9372026953419035902006) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244511) (lf 855765297222090772) (lf 35738356244511) (lf 35738356244511)) (lf 7986798631) (lf 3473729)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 1008919579114192960) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911309471) (lf 828753601639153702) (lf 105015911309471) (lf 105015911309471)) (lf 128108608430249)) (node (node (lf 7379454317793767399556) (lf 123157517459510) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416805) (lf 1062965521542905892) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899512329) (lf 747687702123823140) (lf 4899512329) (lf 4899512329)) (lf 9372026984762366017742)) (node (node (lf 12013723795) (lf 8855364976076177129488) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 801728703729385480) (lf 16174817457) (lf 16174817457)) (node (lf 1098997070630109332) (lf 140748628918310) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17248755897)) (node (node (lf 10805797013) (lf 9371720700947792756776) (lf 10805797013) (lf 10805797013)) (node (lf 4362543159) (lf 8707628892800135020558) (lf 4362543159) (lf 4362543159)) (node (lf 140752589668512) (lf 1071954575231516722) (lf 140752589668512) (lf 140752589668512)) (lf 3162383))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 31339370061833) (lf 8855392031758801862734) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 801737501433020464) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040960235)) (node (node (lf 1417361) (lf 123158725419080) (lf 1417361) (lf 1417361)) (node (lf 11879669903) (lf 116009885728810) (lf 11879669903) (lf 11879669903)) (node (lf 1663051) (lf 7010555471708161441828) (lf 1663051) (lf 1663051)) (lf 141303419363505)) (node (node (lf 3691241495) (lf 8855256894083166552088) (lf 3691241495) (lf 3691241495)) (node (lf 4094107699) (lf 6494001586253917896712) (lf 4094107699) (lf 4094107699)) (node (lf 2023635) (lf 855777391849996330) (lf 2023635) (lf 2023635)) (lf 17114816699)) (node (node (lf 8191210140077751713934) (lf 1080987067146436648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526441) (lf 140748226986004) (lf 12953526441) (lf 12953526441)) (node (lf 1990851) (lf 9003074058645175894072) (lf 1990851) (lf 1990851)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 878288798956634136) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289445) (lf 1004392886789505044) (lf 128104984289445) (lf 128104984289445)) (node (lf 1153027620231119024) (lf 1098976176351641650) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132507057873069)) (node (node (lf 87420906365063) (lf 8855121781696298680336) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040386703) (lf 1044951123838697520) (lf 16040386703) (lf 16040386703)) (node (lf 131405532717199) (lf 9002839860469435924516) (lf 131405532717199) (lf 131405532717199)) (lf 2007283)) (node (node (lf 84628054252196339615170568) (lf 1144037460855996440) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4093943829) (lf 828737102253850632) (lf 4093943829) (lf 4093943829)) (node (lf 14564368537) (lf 8707664940288851722288) (lf 14564368537) (lf 14564368537)) (lf 115457101795695841518534718)) (node (node (lf 303139) (lf 9371783759039157452854) (lf 303139) (lf 303139)) (node (lf 855786745484361882) (lf 8707655917696434176020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241445) (lf 140753461166140) (lf 15638241445) (lf 15638241445)) (lf 3244337))) (node (node (node (lf 110510650499207) (lf 123156242350110) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736873683535806474) (lf 116011631378500) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 117111478853765) (lf 17181179964) (lf 117111478853765) (lf 117111478853765)) (lf 13503584177088541573222)) (node (node (lf 1140973577) (lf 7527091316375616405520) (lf 1140973577) (lf 1140973577)) (node (lf 62126769446953) (lf 129757338239036) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583899665) (lf 8781713118765142343716) (lf 7583899665) (lf 7583899665)) (lf 17114783927)) (node (node (lf 7969822190145161576596) (lf 7600923336363444011038) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 765699907113009166) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056395) (lf 1153025970023153712) (lf 2056395) (lf 2056395)) (lf 2105537)) (node (node (lf 1368103) (lf 8855301948771138011194) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 1153025968144105492) (lf 69823350956063) (lf 69823350956063)) (lf 15638257831) (lf 3178821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 9371873833230728282170) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691405495) (lf 801730904363253796) (lf 106115691405495) (lf 106115691405495)) (lf 1908841)) (node (node (lf 110511187370117) (lf 864783498371137576) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550758539) (lf 17181696160) (lf 12550758539) (lf 12550758539)) (node (lf 8412670170696942895236) (lf 140750643003460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735787)) (node (node (lf 10805715087) (lf 1008908580776525840) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 17181696060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728707) (lf 6789194543922755797030) (lf 1728707) (lf 1728707)) (lf 17249001705)) (node (node (lf 2080595979) (lf 1008918477320847390) (lf 2080595979) (lf 2080595979)) (node (lf 135802505322675) (lf 1044923084010487822) (lf 135802505322675) (lf 135802505322675)) (node (lf 778319) (lf 8781695110963702595632) (lf 778319) (lf 778319)) (lf 17248821441))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1144037463540351040) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292319) (lf 140748629737510) (lf 12819292319) (lf 12819292319)) (lf 15638241449)) (node (node (lf 1400971) (lf 927848738104918074) (lf 1400971) (lf 1400971)) (node (lf 11879686315) (lf 950352991003951142) (lf 11879686315) (lf 11879686315)) (node (lf 128106595147913) (lf 6789167521225479897124) (lf 128106595147913) (lf 128106595147913)) (lf 62129856913457)) (node (node (lf 5704458261) (lf 1008893188150378520) (lf 5704458261) (lf 5704458261)) (node (lf 8855301943827363070096) (lf 1044923083607834632) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 974931) (lf 8707655929791062081578) (lf 974931) (lf 974931)) (lf 1108019664322756792)) (node (node (lf 1302559) (lf 9371783751342576058408) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 1071934784022216718) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 1153055656971763762) (lf 1925349) (lf 1925349)) (lf 3490065))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 116009215262728) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691389105) (lf 1044931881311469616) (lf 106115691389105) (lf 106115691389105)) (lf 16040943819)) (node (node (lf 1679533) (lf 1144027568137027662) (lf 1679533) (lf 1679533)) (node (lf 12819243151) (lf 1071972721200316458) (lf 12819243151) (lf 12819243151)) (node (lf 13893197963) (lf 6789203550022498926628) (lf 13893197963) (lf 13893197963)) (lf 9445818464107210014896)) (node (node (lf 10671546515) (lf 8855301930079440338968) (lf 10671546515) (lf 10671546515)) (node (lf 4094058517) (lf 765686707470549000) (lf 4094058517) (lf 4094058517)) (node (lf 2023623) (lf 1098971775351881770) (lf 2023623) (lf 2023623)) (lf 16846332141)) (node (node (lf 88521357598865) (lf 1008911881190506540) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638710399027) (lf 9002749779680795328532) (lf 34638710399027) (lf 34638710399027)) (node (lf 7852597349) (lf 140750239547452) (lf 7852597349) (lf 7852597349)) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 927848735823216664) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521225897) (lf 122606553661476) (lf 128105521225897) (lf 128105521225897)) (node (lf 1614019) (lf 1044936279357980728) (lf 1614019) (lf 1614019)) (lf 132507057823917)) (node (node (lf 13892722831) (lf 1008893187613507600) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176731369614) (lf 140751649767472) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1071978770998018190) (lf 1062939679261163556) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16443547861)) (node (node (lf 101715094462601) (lf 1008900885134540830) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772796967) (lf 1062924286098374664) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564270233) (lf 8560118009296671146032) (lf 14564270233) (lf 14564270233)) (lf 9445881521099197104318)) (node (node (lf 1400995) (lf 1008916279908171830) (lf 1400995) (lf 1400995)) (node (lf 9224227823600260169882) (lf 8707664924895688933396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443547813) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 9372026955618059157562) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575607) (lf 882795697656070180) (lf 12953575607) (lf 12953575607)) (lf 13282160193960348811304)) (node (node (lf 110512261177481) (lf 1144021519011135528) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 950356289404665892) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 140753058922600) (lf 15503794375) (lf 15503794375)) (lf 16175194343)) (node (node (lf 10805715081) (lf 1008911879311458320) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 720654014831771656) (lf 12953460909) (lf 12953460909)) (node (lf 64327135043605) (lf 1153018272770555942) (lf 64327135043605) (lf 64327135043605)) (lf 17248985305)) (node (node (lf 1269899) (lf 1144037461258649630) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 738668408241160206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 828760191998033970) (lf 1827023) (lf 1827023)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 1008922878185996360) (lf 57727112241161) (lf 57727112241161)) (node (lf 9371810785588751548574) (lf 93469226270762) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 132506789159081)) (node (node (lf 13624500363) (lf 918841539252813888) (lf 13624500363) (lf 13624500363)) (node (lf 11879686309) (lf 122606687060006) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906121) (lf 8560054952304818077732) (lf 128107668906121) (lf 128107668906121)) (lf 7584194609)) (node (node (lf 10268876933) (lf 7084306412609045069848) (lf 10268876933) (lf 10268876933)) (node (lf 133603213631667) (lf 6272631650169745866760) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038938879508502) (lf 801734196187250730) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523833403)) (node (node (lf 86441664369572064459407374) (lf 8855301938875533361192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953443865) (lf 792721505279934484) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 1062950674377441336) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 878301992559493136) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824393) (lf 116007604027400) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744817) (lf 140749300826160) (lf 141300197744817) (lf 141300197744817)) (lf 1941613)) (node (node (lf 9961376916589078724614) (lf 131956429054064) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11476983951) (lf 950357389721616432) (lf 11476983951) (lf 11476983951)) (node (lf 130305886871749) (lf 9002812838871671652388) (lf 130305886871749) (lf 130305886871749)) (lf 1153054011597586608)) (node (node (lf 12282159239) (lf 8855355973274968883224) (lf 12282159239) (lf 12282159239)) (node (lf 7852154901) (lf 792708305234821128) (lf 7852154901) (lf 7852154901)) (node (lf 1777753) (lf 8707746001783609655338) (lf 1777753) (lf 1777753)) (lf 17181917420)) (node (node (lf 10805780625) (lf 1008922876306948140) (lf 10805780625) (lf 10805780625)) (node (lf 94905178124558541550665754) (lf 6789167512429386874900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 140750642249788) (lf 7315693605) (lf 7315693605)) (lf 3195179))) (node (node (node (lf 79790579942186610048679940) (lf 1080953530968047640) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 122607493185586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 140749837697080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676941)) (node (node (lf 10671480967) (lf 7600815242275805528080) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605737) (lf 116010825252920) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302231057) (lf 8707718976887310499876) (lf 5302231057) (lf 5302231057)) (lf 2023667)) (node (node (lf 119307280490633) (lf 1008906382692761630) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123407855638) (lf 8707745983091911983112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007643) (lf 882802288551755824) (lf 1007643) (lf 1007643)) (lf 17249067249)) (node (node (lf 95119098552453) (lf 8855392018564662329398) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575917) (lf 8707691946493453205524) (lf 4362575917) (lf 4362575917)) (lf 7047274567) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 1008918479602548800) (lf 15503515783) (lf 15503515783)) (node (lf 17114341567) (lf 140748495519780) (lf 17114341567) (lf 17114341567)) (lf 132506789404841)) (node (node (lf 7379454313395251101828) (lf 1080971124496269356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 116009483075620) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503777927) (lf 140753864228980) (lf 15503777927) (lf 15503777927)) (lf 17114718439)) (node (node (lf 1204243) (lf 1008918476381323280) (lf 1204243) (lf 1204243)) (node (lf 11879653521) (lf 747685508200841224) (lf 11879653521) (lf 11879653521)) (node (lf 134704470204565) (lf 882796790993616934) (lf 134704470204565) (lf 134704470204565)) (lf 16443449529)) (node (node (lf 12550660251) (lf 7084324435803647606824) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651826838) (lf 1153011674090078222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668568) (lf 1153022671622438962) (lf 140752589668568) (lf 140752589668568)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1008922878454431820) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356228145) (lf 1071950180540858410) (lf 35738356228145) (lf 35738356228145)) (lf 7449976939)) (node (node (lf 1679499) (lf 1080971125838446656) (lf 1679499) (lf 1679499)) (node (lf 1062946280693907620) (lf 1004399485335765034) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 6567833613938326896676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192107185)) (node (node (lf 954846693886673028) (lf 1008900884731887640) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1089971177395601554) (lf 8560027915313891016712) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023641) (lf 8707691958588081111082) (lf 2023641) (lf 2023641)) (lf 2056379)) (node (node (lf 8191210140627843104918) (lf 1008918477991936040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107875993) (lf 1044923084413141012) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990891) (lf 9002866893062316474424) (lf 1990891) (lf 1990891)) (lf 3522847))) (node (node (node (lf 13355786375) (lf 123158389719056) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 122605076447246) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197695649) (lf 1044932980823097394) (lf 141300197695649) (lf 141300197695649)) (lf 13429720636300764741676)) (node (node (lf 9961593097067773902854) (lf 139653010710654) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040419471) (lf 122607358148656) (lf 16040419471) (lf 16040419471)) (node (lf 129756131049668) (lf 8560118002699601379364) (lf 129756131049668) (lf 129756131049668)) (lf 16846315699)) (node (node (lf 10330428896601853558792) (lf 8855392002071987912728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825508373) (lf 8707655911099364409352) (lf 3825508373) (lf 3825508373)) (node (lf 15101272277) (lf 1153051258388316202) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902398014)) (node (node (lf 15100813457) (lf 7084387493895012302902) (lf 15100813457) (lf 15100813457)) (node (lf 138001528610987) (lf 6567833605142233874452) (lf 138001528610987) (lf 138001528610987)) (node (lf 15906709733) (lf 1071986461069115452) (lf 15906709733) (lf 15906709733)) (lf 3457325))) (node (node (node (lf 79791760605869320014209028) (lf 878301993499017246) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 14966587452) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 129753110380604) (lf 125907840344261) (lf 125907840344261)) (lf 1957999)) (node (node (lf 7600770206283894702214) (lf 1008900884195016720) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446957) (lf 122608700391484) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583932489) (lf 8707745998485074772004) (lf 7583932489) (lf 7583932489)) (lf 17114783987)) (node (node (lf 119309428007049) (lf 1008908581716049950) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107957911) (lf 666610814203101198) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 1098975073886765104) (lf 1728715) (lf 1728715)) (lf 17249067201)) (node (node (lf 8412490009117514285188) (lf 7527136375461634375738) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 1062930883168141332) (lf 69823350956091) (lf 69823350956091)) (lf 16040927463) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 8855365002464456196160) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866551) (lf 91270203015206) (lf 140200551866551) (lf 140200551866551)) (lf 16175145189)) (node (node (lf 1138699) (lf 123158390030390) (lf 1138699) (lf 1138699)) (node (lf 59927477755949) (lf 1062972118612672548) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259970569) (lf 8560036937906308562980) (lf 57729259970569) (lf 57729259970569)) (lf 1974385)) (node (node (lf 12013756563) (lf 1008922874427899920) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 828750301493657608) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 6567833617236861780010) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 15638143161)) (node (node (lf 1319067) (lf 7084369471799921393704) (lf 1319067) (lf 1319067)) (node (lf 3825655849) (lf 6789194530728616263694) (lf 3825655849) (lf 3825655849)) (node (lf 843877) (lf 1098976173398392882) (lf 843877) (lf 843877)) (lf 3211535))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 57728186064937) (lf 1080987069696573518) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187619047702584) (lf 828759099197292592) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16846266603)) (node (node (lf 1679505) (lf 123158725681224) (lf 1679505) (lf 1679505)) (node (lf 16040468651) (lf 122606955495466) (lf 16040468651) (lf 16040468651)) (node (lf 5302231115) (lf 7231916400593078714404) (lf 5302231115) (lf 5302231115)) (lf 141303419347177)) (node (node (lf 10268893331) (lf 1008908581313396760) (lf 10268893331) (lf 10268893331)) (node (lf 3825623077) (lf 747672308961034248) (lf 3825623077) (lf 3825623077)) (node (lf 1728663) (lf 882798990016872490) (lf 1728663) (lf 1728663)) (lf 16846315707)) (node (node (lf 10805829785) (lf 1144037461929738280) (lf 10805829785) (lf 10805829785)) (node (lf 12953526425) (lf 6493992585651732906004) (lf 12953526425) (lf 12953526425)) (node (lf 1597603) (lf 882809985133166652) (lf 1597603) (lf 1597603)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 878294296514854936) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 950352989795991572) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231119008) (lf 140749435043890) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15906726093)) (node (node (lf 9731956871) (lf 6715326490739862650896) (lf 9731956871) (lf 9731956871)) (node (lf 16040583311) (lf 1044957720908464176) (lf 16040583311) (lf 16040583311)) (node (lf 131405532684431) (lf 1153022670682914852) (lf 131405532684431) (lf 131405532684431)) (lf 16443662549)) (node (node (lf 10330573028832560988168) (lf 9372026936926361485336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7852236837) (lf 7010591485112017682440) (lf 7852236837) (lf 7852236837)) (node (lf 15101272265) (lf 9002812845468741419056) (lf 15101272265) (lf 15101272265)) (lf 141304358985975)) (node (node (lf 319523) (lf 7527136373262611120182) (lf 319523) (lf 319523)) (node (lf 1126004372998078634) (lf 9002803822876323872788) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 140753863868476) (lf 16443613413) (lf 16443613413)) (lf 3309873))) (node (node (node (lf 92919001325703) (lf 123158389833758) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736881380117200906) (lf 127557510103144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 125908377247941) (lf 1044939577892864062) (lf 125908377247941) (lf 125908377247941)) (lf 13503521126143666995278)) (node (node (lf 3288473615) (lf 1008906381753237520) (lf 3288473615) (lf 3288473615)) (node (lf 62125695639569) (lf 134155384815676) (lf 62125695639569) (lf 62125695639569)) (node (lf 12396716463577138528272) (lf 9003074047650059616292) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 16577781943)) (node (node (lf 7969822186296669536392) (lf 1008911880250982430) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107859607) (lf 792721504877281294) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 8560172052492199690288) (lf 1663131) (lf 1663131)) (lf 17248952513)) (node (node (lf 10846928731713944436742) (lf 9371810782835944980538) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 34638576148511) (lf 9003074038853966594068) (lf 34638576148511) (lf 34638576148511)) (lf 16040911015) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p25769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bde37b86fb0b813c162b78eda9e0714140988ef58aba1472777c58d0abe165a3fdc34518111fe63fd87f8933701a40af459b93361dec2cd4ee9824e0562208c18b0821265e39b89969db314242c1499788360f841f1832f1db1264e2fe863292c3141477747af814a00923d5c0b11da1166e77487af0f56265c4cd858d0ac21c942cd86f5038a264c77a89609e031bd43924edf8cb21cd43a54df38b26102c6f947b78ff61eda766cc6118f60d6460547af9dd21eba755c35f19a11f9e41a87e6933b20d43d649958de61bbc2e047af9d56265c76f896107363b344ce83fd0f563bfc7818995087e1cbc0c487f1107e1eba77acecd133a1eac78081838e5e3bd40c18eda9e070fa4780c74d0e6e2652757ceaf03513bfe39b874c9da70dbc210832907c13aae3bd899a9be30fec7698ee0907b3aac41e473b8b2605042108df08e731cec39c85c09dfb1ddc3788591082e1a2a77dc7b51d7a110277cc5050a393bde23a85189deb04f47634c6398c610e46214ef38a0a1462778c7310e991dd637885910e621dd2777c1310a393bb631e86b31d45381608d8332813b38140ad409b8136002404e4e818bee175c7404ecd8f563b163988ec18eda1d3275cc32b1b41221634a86970b811dd634887628d0f1dd437885910dba1b8c398868688331bc42c8877708321a2e39887648d0f1d8c343868b0b81220e2b4817c8f571eac4ce86f10b22220c44287310eda1d3c3b1863d0d2e3ad24ccc3a106dd1ebe2c487ae8823164c208814d036d1ebe3d7883d1d8106562b48eb881bb052c06e40d9832a03640da47ab93321eaa28ac3ab0a292666774899707561b944cc8ee9132e3b7c4b083fd0b121b6c28a492b8aa6140c76247ab8f5624aa75ec8190fed203e2c681d31d791eae76681d31335145628185530272049c0ad87a90f5620fc41d87af101e06a42b685149dd7159431587289dd3266c3c3c58d0ac21e1a773c83f10793b9639b8ee38cd21d3a76fcedf038a266a770c5890dda0fec3ab4edf8b263af44cd4edd8262069276dc5890dda10143ab4ed98512170276bc41d029a37ca3c3c1d90f0d3b563ab8ed3907a20fc3f8843e9da304bc09480249d9f16342cd4ecd93363b2e2c68ebc9d93123425c4ec78b160fd40c481a88f0f1e1c2cd4ec58a2a056c761c80f10761eaa760c1a90a5a1d5a75fc4230ec9103639e86f10b221ddc20687649d7b15847584ebb828205f275cc14502f93ade28286e70c8e170275ac6dd0dc61702759c8190f693ac63bd859a9d5f10fc756c7af1d5720fc3f845998b1a16620f6c03303d93aa62ac851a9d4f11d428d47c380e21f0c41b87928c07180c300854c9d4b1cf437e87649c3707943018e1a9d47175c33a4ea18c86029c156828a815b02b42c14e858aca153236ac1e90daa0e2c7428218905707a44154e9f8c763a76050827c9d371bd42b286310e4d3a660f486d3066d3a5e0f486d7066d200e40b88029d2b39943dc4e9389a6160a748c48f09713a3e26885829d1b18e432b4e8b8bf21702744c49100493a1e0f48015066d3a1600a833a9d0715642a64e818d6618ca70dc06104311cae0228e1a8e471c8c29b872a9cff1f7440fc833103d39f60cd8199004939ee3e8878d1c6139e635386089cef20cc4144e759cb20c2a244c46709aa1222739c4650ba2143c2394deb83c637aa267c4cf0b0507e60f185dd03f139c62f18e6f83c607e2736c05d0a9939ae23384889cd3209c41c87da9ccf179c0fac1e303e938ce0f18e329057046c72047918f2220aa732c8370f8507ce0f1828d03e5398e0f180470bd207e2730c1e303e700fc0f947c783c6179c01f81f88f131e243e1478d8f1a1f1a72fc63f0c82160a72ec6d70ea1396e1828e598f8620dc3ec4e578fb20c1a0fdc1e30bce1b4c0fd800d066d39563e287cf90721f3a729c19107c139462f38e4d83c63932727c1e303f5393601f81fa9c97119c02385e90909392623380470bd2121a100c1df0401391e0f185dd03e91f3641b87cc9c8b156428e4e4390662002720c6d3067138fe12c8e3d83c607ca71dc1e3008e17a40fb47bd90661ef271cc64b015e0a2a3c4c7891036182271bc6551c6b1f3441b88249c670ccc19a800d0b5207ea2ccc5570b3138c60f0804d040538be41f87ae9c5b17843a54e2b83d206340c883389c53012c2f882029c4f02bc2c1468d8b821a3433a4e258b1a157c2cc40dd81ba3882711c229043a2cda710c18b036936ee2c78e0e9ad335a435886af1b7535a66b386ab1ad1387e3a0873f0b8138766ff81bd0977065401244b5897614d425a4e1b88ce145c2f284889c33078c2f481fa8c8f191c3228582898b13142c1864509d1385e2b3817e8c2306340c780248c1f18442cf860e8a5714b429587569c2b163c24684c109c5384e39b8e1185020f8a707c48d09cd383639e87669c1716342cb4e098e6e1d42703c15f1c0b1ebc41f87a89c070eec2b48180908b162c0c4872f03560f7e3ab81838f6a20644224179830614e40bc43dd87be16041ee4e018bda18ec33f4dff828e064c0de4dfd83e218a41364dfb817e37e605e86749bef197c33785c09beb198433885c09be7065c0db415d8276049c0ae4df1837e37b26f7c6a50d4637426f6c18b036d02a609e81a8814b029405485829bd7010c0fd4de982360cda6f3c1dd03d9) (q (ReplayFast.packedGroup 6 0x3f8e1da89c09fc30ef42cd4fdf88922d427eec6310e513f6e14483e29fb30c5422e4f9983123e627ebc40f08b93f564e78553126d3f4e0ea88f69fa320143e04fcf8c5a1c8a7e6c5e109093f2e09e8f869f931bb429788429f8f17942404fc58286025a7e1c1310a393f0639e876a9f7f151c25c4fbd828a06027ddc48d09c13ee602084829f6f01042f284869f6b15a431683c10e51038607080249f6706f47d8c0e901de00927d7c61103493eb634984e69f57082c03140d98282036406e8ed09f531db439886f10ec53e9e19786d89f4b189c2e04fa38ad20f040bf4fa18bd239aa7a8c54b03011a5e0a18f508d2b1a5c34a8eb49f3f18f433a4f9d8a8e13a20dbc42b036d3e6e2be87509f33100c7984f97808212127cac69309c120d641a827481e303c47104f93814603227c8c18b1f1f053421381b69f1b05347104f8b807602527c4c1910e6e3df27c3c1891e653e1602880949f071cf43b24f81824e24aa7bfcf2d0b053df63a7874d0b06177c32086749ef7151c3944ec39d86055a7bcc4271c453dde2b785889eeb0a1c1f14f73814a03227b8ce2f1dce3c1678280a8938f165c4e34f6f8aae382a40ac6370b8a182c32a881510393db601b80949ed700d4064801301293da66858f2d0e993d9e01d84829ecb130c2c14149829e05223c1c5610f06382a7b1c08f0aca18c47644f61828e00927afc42d16a13d7629c8e209eb717942424f5989821382799c72f07fe0f7a774c5cb1bcd3ade0c881a49d3b051c0904e298e621d9a711c209072d387639887649c33156c3918ef31df2189c422c045090920ee104838e907326747744837891a12c241ac0370076146a419c14f1063015c2a6447f88fe3bca0a4c14900491b7e36f8eb688f7141423d468d8c7a1a32417c5931c3914562c58514898b163c262482d807e38620aec55302b9209e201884490470d84799416185de05820f6c5d503d920660ef8e9c902f089c7114757845e38a20d5c58b035507fe0ef81fe8407077c101420783be081a13ec1e104f909e60f0827884f7078413d427f83c209fa237c46508dd11c6232847088e7119423945898b121d5a0d7c58b035d06b62c581ac8eb316243ac475d8b121d723c5c8190f151e9e40c87a6800f20cc003479790661e5a3ffc8390ffd1eee41c87ba902b20e441347d790621f5a3d2c8310f4914be41a852e8ae320ec2b847ef8fde20ba409c7ef1045202e3f7880a900b1fbc4024809902e20223d1c8170f451e6640b8798902320dc416479d906e1e722b8c8150ae114be408852e8f17204c29740078f16001a789c72f03123c4a102c1df04093d5e09e81a98b1606a27aac01b06713aa60c581bf028206da3adc5890eb5383e2b48e0e838f159c0e3419587760652702c1e91c091b562828ea88c03180436a4e73806239ca74fc1e11d3d3a6e1dc8e9a81bb164c06e4e218b263882720c1e91c8138362c88e0c8903119c240448788ce121a36cc5090db10486285812083ef078c0fb421983ca08622cec58d0b39148628285208a37141428d451f8a0a147a264c46b0991120e2338482890b119c24244e38b1e138a145c1e7051513962c784e489c3163c27044e78b1e139a274c58f09d11dae2c8876a8ec716443b147678b221d9a19cc1e906710cee0f4833a866f07a419b433383d20cca19ac1e9066937a60f48de89c07051470141bb8b2606ea6f6c5931bd906d62c981b4836f164c0db41b98b2606e23b2c5910ec91da62c887689e2b107478a4411838610425a8c73116a13a860f38ea09c73079c71c4dff8b2637fa7a9c1cf017602c47a8c0251da204fc0bd45978ac216343bd85969e9f00ec0494f4d8ac23d2e0eb8eb09e93053421381bd8b2606f27a3c139024e056a7a2c48f0a993d0e00a81369e3b3cb478e84849e8315943bc862b0e413cfe07181970842164c0e081b89e7b08543024f3b806a024a79cc1a5026a04b479bc0b100493cd62c7848d0a993cce1ad836319a53afe2c886f11d7d03662c980d89cef129c2a648019cee200275fc73d1d7d3cc62c5813903513ac62c68eb09e5f1fc42204f2d8e6a1ccc2e04f2b878636d275ec6631e551eb63d688350fe610fa3dac7b51d7a10ea795c6590b81071e0a081c7011a05ea794c4eb13951dbe398842d0edd1dd63bc87749def1cbc2c484010dda1d5a707c6f507761ca228cc59301ea383a289c5030a2511ee28c8ef708f619d2787c58b1e1d1bde31e86f68a3b156c28e4f278e5217ec2a6478f800e205c3c74f258272056a77ac21d187d3a962828ef48153162c20280a88a4b1644752416185fa0bec47c415782c214940ab476f8b221dba791c15b1e4326743f9451d8a0a147277bc5051ded3a9e2828ea68edf1dbc34887669e3f14e42a587249e3b19a43a54d0b8de6184c3904b518b221db437887648a3b1b9428e483f96a2342c1108cbc8fc71f8c41f8f1b8fe2110a78cc7791dc53abe2c58eae9e2f0fd409c8ead887e3ab47634f1388060f7e2c483de9dab162476a441388263c4a78ac593029a065c0de43918982160a1c7c38f0a960e421efc3df03513c4e37e868b8b221dcc3454ed78b263b5a788c0df02293a9620f8ea49e1f06a475684429e1b20f42204f0b810a01e40124e458a0a39123f5c83b0fd51446281846d0a213c2601a80c89e0f20fc3f146fb8d2a) (ReplayFast.packedGroup 6 0x29ea860c2550d9107fe74a81fea17f062479850bb8bba42ea85ec7490e4d42ee131803903ed42d612b90b4a14b16bc33a42858d820c9a141c2850506085c8528218a17317fc10c42178b66085c01250b78bfa0862855c05500a20b922b6c2830ad92ab647583f512152aae2c8859321562aac4ba898393fe260a555d0ab0b22164c4b689e513af100c4eb4a8995122b4c548821f15552a2685b8a8904622ab285bc225043a2a5285ac5fd2167015410c50b18c7209f2857c6370ca92ac626d8e008dab00dc04b43098daa0c2254dd0af15362a2411a8ab0953708a410e8a9aa15f2a4456f822315553f2e3768fcaa15b10cc539420d841a09b2855c593215625ae1fe83fb07ee25aa855c5910b2642ac4ee83f512e542ae2c8859307e60fe44bd50a98aea15cc2c885931fe210ba853ca7714d610e453950a5803217024bac405080225d2851c04b211d27fe1ff89fea143028413e509f8096081284dc58f0b26028c84d509d8c7609f284dc10520fd426635390978bda182a84ac101060d269e026908e934701340ff49639346258c1fe89a6a127013410150918bee163c2c8863d0d661a72847c5f3040542360509078a117028c07b5089809a17c410150878f2e1f72842c2032107182c840c8130f9541fe02880f68ac7158c767507d8ad21ca21b6c35306ae33aa1b5c36d0a5a0daa83dc02b1bcd41e631d83070daa09f283bc3071cb2080a83ac59f0b4619525f1d07517c60d746635075868e0d145e141cd882a073480d507381ea3c52838c4ed09e228aa837c55b0dca3bca836c4ad0bb600ec243506b8bae177c39050698262157428d8ef90bca02ec05f80b1090a0234833c69702f5419601d85db095a1212665c1310a352cf62f085e50ea52cb659e8235045209045964b3d999608ec1118b3c9997332c5984d259a4a3504672828f1ae134966928291053632ba692ccc1052a3492831c10909c538b61118229197532f66918cbd052a35b26aec8d3117e13c44624d1f8dd238b47794ccb845e326265bc25b1c7932966528cb71aba0a3c6654cb785260a5c65b4ca59a62347c14e8ca498bf317c8318ccf06b62f02831c35906ae2fa262fcd9517c60d8c66347738ee6317a830c5e303e9417e2ab8ecea0bb10540e18460a0b70b3c13750598086011c28d50578ab23b2230bc6170d1e1b3282acdf50e9d414e31784b8a0a3185c827c20d0c0941366ff904d037a20bc2bf849509c541362a4814b09c6412e26380249d4f156475350498c821322823c5590971400e09080249e7300f4020851a8ecf184479c44bba05e06ec0dc814b09751ce601f90028df71ce43b286fb0ecd41162d48334a087182c820c8130f8140fe61e8c41079630a281ec197037140ee29c8549096d403e047900e9e6f02ec79b50398dda0dba7e8cfd108dd3a760c98e9ca06f34bc81ac28f1ab540ce0a38df2a063070c808502f828e37b2816c1d51d6d40ae339874ea053182c813c071204b1e644105023801a3a62810c28107b9407e1948ffaa03b15f43b34f6182963d8280dc0e303714066204846092571b6c49550178b6e19d280aceb30fd13cce3768f32a02706340d250118316069204ec13d013a3d5a807c62f09694036147829d0536350a805c295052e35ca7a1c0091e85402602190078bce393a802c00b003604da7fac66b056d17ee09c809d1e6117e62fd85f90a993aae27182df09c1270e2ec89c283c3078414781ec9b4f0a5414d8d2a9a07340c6d38eab1b41369e1a4834d19d9340e6818da71bbd2bb65768ff49fe719a433580c895db2bb41a48ff2a007178c15a8e4ea00304ec0ad4ff598f63fd462e4fff823604da7fec03d026d3fee39b83e08a2711b42894ff98da637a27fbc0a104f13fd61a28c149fe70d7c6034aed98a60d346054aa195262bfc54c834d15d52a4e5508aed06be2a4a550c349068a2a826d3c3451b4d3fc614083e48dab1f3c3ed447d88fa04d436a4fef8f2219527f6c06702ad3fae33484d69fb303d470a4fd58aca18ac25843b187623f62780c3b51e013f4e203845c9387175c3a9468781ea13a220bc9c703b2105c34389c69073270c3a946878d0e104c0e18fd50efa0ed437a89d1126e273c7e9896713a63bac4b4813913922714034883892d30ed43be8fe28d0f07540e18687126e259c09c89d31382273c7ea8969138a3e643d9899d024e0e840ad4fe986de3f9e78387a89fcb015479d49c38d821c8a4b4c77d1dfe1b6c7f289c312d13f963be8eff0dba1cdc0c88f1913aa10241f049d5866e006c00680c89387275405489c29de311ac2c146879de222544e888930d0d38363488e0c9fc70c747f0c40908b9105e4e381d9138e105c7e984fd139120e67cc88390f653f7e313861b1e593e1e2fb87389afb152c0de456d8426009220bc5651faa271c6be8417126e273c4e981c312ce04e42b689c11f0e27140c484030e5e0f7c375877d0e52103c6dc8631075a166a7c3c893112a064439b840707c61df437a874d0e9e1ca432186191d6915b60e1896702721bb47c389c50e6e1df43a686db015304e409383a102b624ac3d4856d1c5e02a2782c7e90fce3acc37bc8431e091a2e104826c882f225444984171de21cc43b9874f0bbe1a2c37b87669de31dcc7784d7d8892114c22b8fdf1fa6274c0e189671fc610146be82ff1fc1))) (q (q (ReplayFast.packedGroup 6 0x2e7620d8b9ca3530bbc47850f98aba43e28d1ce4b23461212325c64b09911f5e3eb87f486ef0ddc2a64e0d884638328d3c5571df146962af848d09653a262348e88a347178415b51a18e6e0f8c70982890ce9467e2f085d7096146763f98442a3371a4c3645199851e33b28cbc4bf00ed465635a82e4a3270ff41fc89f28f1f00a43c7519185f626fa8c7c2ef0889463605880bb02911e3e3c787c8a317106c1745189811e12e28c3c6e1110946168c289fb07fa28328c2c3f50806289a8c1cdb306ba33725f1cbe319a6363c1a58beca303180c10c4833831e15ec0a2910b222a20cc768517f855240228bec25b22a145ee0a283969f43011c7d0517989061204725803b0bb609d28bbc06916551e060ec878108c545d60218e6ea2ab1cdc0c8840722aa3ff28b9cf05080a0dba8b8cd6b06be32e28b7c155165145b60219140a2d7046c19c51698a4239148a38f96a2cf1bfc37c8df4a2cb16b42dd8674a2c71cd414551618342160a80bc5a9202d457e14d8d00a2bb190c145515b868a33728acd15908060ffc4f95159941a10144ec5157868e365a6f5c5e91bd5455608d83e09207064439e83e291f7240c201840511f5454e0288092a2a3179c15781f4a29f084c1cb514d854e03828a5c5e5070f01047354385870e0e142a651498a66160a8a3c5df0bc214828a2c31d08c5450e24884b8a283178c727409d880a0272070c0a70191036e06d80e0a27f179c737512d9c8a44b237bc7b30ded44f66a48d2b053632d2224c44918f944ee3f68ceca2730a04171513781e6009232ec65d0b8115b6174856d05cd1dfe18e8460838f1dfc77f40d981b2071a0a5c18b1bda06e4051814aa26b093c899c055012d44be2c18647225d389e2c8873d1c4e0f8a898c30f08b944be34d84c8a25b392c290512b8312276a87bc40f21ed44a62489104a1ef075487b447b8ea2156423d51279bd23a642d485b70cea1d424eec5370a723e924bdc1391e2525ce1fc83f513b925ae4b5897312f544962af8ec8a247058417a859aa2430bf417b859a9e2f0fa478b511f87de0bd42224ff183221cdc7f84edb87fa3abc2b78ed4813b04ec0ad809d0f5215bc7738edaa23b0fac78b4f0f83120fd4787511b825a04d401251198322106c7094e1d8ee238727fecffd0349349e661900b1a4d368e211873d173b06447084b95974a2e5414a8b9c9a6334c46a58da30796370a698d1191a860f1c6985119879a0f246cd51178516169c727511588d2141c2a65113858a0b043b54961999615747ad89608d2f14e434b511181be084c883510f85760ae41cb4d81827e048265fcd6f197e0a846c04217842e0862886c14300c53eae2488faaa21707a40f28394a21335bc6bb850f17b5441e248806292e70fd44b95105897212cc881c5db1cd544060288035012d388e27d84ed123501de28185850ae101d603a800100ed21de21486fd028a0edc711487590ea21dc01250ff87ea0fe447d50fd828602040bd50fb850e0a0406450f9999625843748f96a07b108481e50e98d2636ea866c2f507d610f2289c5850a25052e0a58119004925ce1f983f712e541a60e7906881b3070406c421783ca085a4bac3fb12e90db61ad836ca0170a3c805415d87420572243c5e5090d32de12790cc8fdb00e465b41b7829a06da0f6c1dd03d907260a081c88ac7074c2b140dd838203721e7c3cf0fda1fac759884121d106ae77d81aaa097139c2728495209537ce0c581bf034907260e48df29d0714147414ebb83ae3892631c1bf1d7510d66318433086a30fa80dc1c10316406a0e6c18b039943de18d845aa1eb154c46550f38efa1d3a878c1d50efa0c6c2314cff99fe43c41aa835f19b143c66d78dd906b2339a67fcdbd19fe0d446ec50ef811618ca876c55b1de543ae233846b09ad225e2ab8ef29123224444c867b112d1dde1df86f10eee41f27eac58f21bd37ee62f8bf1067e2f1a5a0c25b03ed2cb62dc85ab1bf5205e5968fd5102e327c1198b408e2f119c2348567096d1c1628384690e2e1c142a650e98312439e201858921cb14b40d443d587aa160a871c40f08c1438639b874ea06b40d46644cdb8dfa336a86fc46b0a0e43760c887370b053fae233846b1fd5332e2ae8ccaa1b71cc42c8846b0a0e062c2c150c588ce11a4046856709653f565968b55198208846864db188ce11a47ea4d9d84ba391a6c9c5690a0e11a437a8cdb828a1532530d0c307c9297652e8a6306a22982666cccd1b26336c1a28db09b270cfc19e8ce8999b33346c983511b390c8672783211cdd131e26384e29f4b082420d8396890f145c2434ab78dca3bfa548c61b1f4919162fb86450b812a365488ab7157e0a6c5464ab785224312548cad715220a5455b50c388123a82571c0090026032254fd0c3153e0a6c1508ae2953f2a4414f8a9e891301042f08488a1b3243c50b90d789f2284a86acaa5160e0a6c57450d38d1e1a242e04aff84120e52541ca6b14ee0a7c5414af794c62bfc2878af692172b3414a8b069207242c1ff8902a15b42b453b50d194ee2a0c1508a66a19f07a40f383e48c9b19342e0507794d629dc14d8a668eaf013483b41df83be1d5a866c1111fc9432e02a8092a19315d42b983e1059a0f92863c1e7051616e401250c5851e2a62861cafd15ae0a7454c50bd8a8614cc85e50ada15a) (ReplayFast.packedGroup 6 0x9940869152a51b0ed437a8392829700f40a55155a2aa3ada945c40725131df422f4a6183221df439b90e11dfe1b746f48a6107c1451e8a383e48eff10543bf43cf8e5e062420183cea50f1df41878462a4ff065c93f5285827a3fc41949172a507106c6e352819eca170293fc4211c2549f60e28ed69d9f15843bd8ecea4f71cbc9354ecf838a3b3a756c3e91d5949e62168ea89eef148c7bb5277883a3aa293ac3ef1db549b639b819124d949ce21083e0923f165c48f5253884e494a938c4151d5149be3be8da119da0cfc1df8db4a4db3a4c870526b874a37c2934cddb19da474e14b8d489eaf06447094d7d9afa1daa3dac39d0f6a3d5a8e8c6650b8103162eb8722817302e40628024886b474421a91d318c1451e204828a9cf739ec40c4521a28e148477c84d50ab23e5a326c5070a1215dc2bc864ca4cf499c5da8c7b06b63182933d26717660d545dd526786a60d8463650a18c724282932c4cd093a11ba931c28d0ce913fe35184db09fd29ee29c837f21ad29e653d8a790a99498692f8c71078e0f3461743878bb60e1a83ed07d1cdd497e1e383cb1861435e70d821900be15326cfc5f3043a1d5a675d0d7121d333e50984f314392fa66678d9f24be0d7c1a28be8999f49846678ceb069e3322667c34706c2333a930cbc1178a0d245e3525f9b3e2f941a68bf89b3f0d8c1ae834b1b3d004e009800b0125497635190aea4b7454c0288ea901ed1f4e0508e9f01a21e8c3e952598f961f5492bc203000a09f2800c3a52001266e2aa899aa4ab159c7448025010212ca0dac1930369494e0a680f51d87062c0de45139d86144a7e2c17d1f8a05e2928c4271d5145ce37691729d1b0a5c7464d0f844208cc6874bc9a4a2494c5e4834719a1494e1ae834517d549466768bfb06963682927cb6d093e373a926c01f0022032200ec01d001e0322925c5e51f2d48de7318e6f0bba12da91ad235246d09e613c8e55040146f60f191bd1cdd0ffe3698334835f062409e83ff035d052e0d1814aa49317142f884a10d56182a923c5c903be491623792438ffe1f128adc173012536ce605828f185d36566d98ccf1b3e0d446ca4db3a2b633ac19f8db2a2b70cf48ad522183a20efc8a24a6183222982190c1e324420c82920c3ed065607ac664523f8dea0ee47d2520d8de61bbc2e08eb5241948f62b08e0aa47715a43925239807207e266bc0550492026265cccb919ae08a464d5237980a302411f8c1097872f0c1a78cdc8373062c0dc5235a46a08d41188c66a46b311c11c8c3e86e31bb41b850338316102c8198eb71ffa04d40a552018dfa1daa885c1c51bd941f60068009066e16c410c4fab893e11ba155c2ab22812fc650984fd14492fb65f68bf106be2f0a510c3bf20f9281e0a286f5140d10ee1ce843a940f0eec88549f988522d42373c6e708060fd451046e793f20ff4503447f8dce156c23f4f1781063eaa4b9c3ab1e2d25ae4b9896a833306649004fa78df23e9a289c5510a2544060829100a1fb159c87e428383ca0a0a3b3c0bb0ecd02a62a980a88ed33e743b452338c321c82873c55b21cd48c61de8315245f1df422e447588ea41ba873c77d0dca3c027bdc5351ef53f5e1da8fd6a19f06247738e2f0e5e439a6fbc1910e6e433c29e85430de61bbc2c190df1bee130c75a8750a45b1bc4915c69b0eb548a61ce8edaa313159431587210e4646241e150e588462d427e0c55b0a991d6e2118fc08adf38bc77387590eb615bc8725227873a37c2912c6f30e51488e0118011026d488600885c0a43f40248b68750a43b1cdc749521b8a16142419b52198746110a78cc7371e31485e70a82cb23e948561f18583057a0afc29d84e8a427156c77c52118c5612d2907cad90b05483630f8722a41704e40d65209812248228fdc41b23f6265a30ac6210c2946be01f91aea413159c81d817e8c2b18542e04ef18a0e3bc2903cdd91a8e0a4c6bb5205828a0edc57f5203876e3e92900c32d1b0146ee3398750a21b13048dd84e88417082c8864f2187d63c828ffc2f505f6166a8fec4c109c90e462c78390a26f134c27040ed81da44da8fdc21505d147e6305846f23ef1ffc40e51f589823eea1d8c40f07613b662e08e1f1db1405680a81aca39312348e451f3865a0482788c3171e2147c62149113072d47be29f81430f5d47b6249854c9ea314dc7a851eb879630ca7bace7d1eea00928f4c5e11cd5479e0c890ce93ff275c4ff89e4a3cb0a5c61751e39c7a398c09a8520a3c3305c10e8c2698df4784637518b8412462a243c045090d449e08d9126a3c3313c21c8c7ca3bf0fbc21f51dd8fde1f2a7adc51b1eb63be28edc0431c79476609e83f9035925ce1fe8972a3af089c85151d5a2420bbc4de51d3886610dc6205107a2363912107c20f220d474621a8c70a22301f40a79110a39f07a40f383dca39b2cf473551cb808644fa8e4c0e71f59471e17391c580b608628e1c5e10bbe3bca8c4c5470a6e18bc8c451c18476305a8dfc051004946f62d58024a2470c04220416182c2448c89088f29e430bd42204efb9e421112264c0a5099106a677d81a89edb3d0c7b651bb8a76160a4ebc40513ad46e63b88562a36f11b44f651b585ea274a8d9c6ff1e8946c617d89bca35f0aa407051ad851a3dca20fc6fd083e3f02240c5e1090146ae665846720d1)) (q (ReplayFast.packedGroup 6 0x1e1c4624c35986a461a975c6f50b26053488a46838af215cc2a646818d02168c34152e987ea283a32ec6670cb94b9e3f787d4a5cb0b4c22e52e3854a2d02970c25f227d1a1631d8684a5bf19dc27252dd96322c741e58b20a5b333441a88d969ed33da4233906e9ed3156c7b45045a08a39ba8cecb33044e32724b8c59713a625c48ce85970dda100477b88430fce228c96c52db9dee210c3f3840125a946768ce859713894b664cc89369a171de468552d79dee210c3f392d58dda26624b8c59712e227023fbc13b0fed3dd62f882788fef01a42aa83a50fee057a23cc4b9096a11e4744451380d2144a6b3c21f1acd33368f38f749123224466651f18dea18b41dc87289f7b10b480d499982760cac4cc4f0587663ef237ec6fd23e10dc609e8f0506e13c6e1fd8f71074a3c6a797d0cf1e5d3a5674a90a2a1ef0ed487b52cb82824a8a81ec0f520793de616582c903713c3678687589d2b3a5483d4f67829a1bd47bc45138756144a7a3c3ab1e8d05e69658f6702f14b4e82c90068d8f07940f1826c8d133ed43168319241a196434486c69f571bcc30987289f0f075423147fb98a21fec630439386720e4a01bc03722a51d962ec87649c5300b47d54d138032008c0a891149a0f344c11a8d068ecb1bc47148f870ec94b46600823518414b3e28585050af63ff2966c037026d4b2e02284828a27049c28952c9891e4b2475b8173229612da964c16d0e5612da78ec141037e3884880817a9a17156c83786e50a3a342c39085db1e8204d478e52c7980a4b161a28c3c9ed341bc3728b3d1ed1406618e9018a58741847338752a3c7399c8f145298aa614a2794cf2913914b060268e31019e4afe3d187c89fbf18f435b86749c7f3f7c71f864f230d420e2ed8f968f1317c41168788964b05545924e3fa10638fc14c828d105a31ca763c5ed0c163b1c40d4e8f80823a3c7b952bd851a4aa295dc8110cfd4ae62ae8ef2a56b00d408880a322020b2c90191f50191420e71f829305323f7c327918718824ad410d825b04ba09145908c752106307a95bc8210c19420e2f8849f005a173492381df0ca2420a95ac64f1fbe07cc8c352ad851a38f271fcfdf051a300c9568c2d185e00fc14f8e3f18514ab67ef8c0323ca4ab461752b3851a20b2956c35518714aa62ee8e4ca5430a3401c8e3ca433014c0b38092a4070b1c92d5085844617c402690848f1301343c4499384a2264a8f2c28d1ca1461e6018c130532302a895c50f190d407602084851c8a39aa61acc351fbf0a848f24c35986a0a5463b4ea38d823a8a7eec5f10f112d0601c8b409f1b00ec7e64f838c1a40940394f7d8f263b1e73281de9d1b47dc3074e1d9c3a36ce74692a1052236ca746ce1d1852300c14d8c2e9c3b1ce44fac9f51c3a30d41488c769c3b0a7c1498c2e9a3f1b5c19c49f59852312414c8c409203022c48049f185f64862420c5cf1c6a3a323d8c66b21c1037606e8f368a3f38ec28f4725828a480a294c3f503121c92293c96109050f7e294852707bd14ae42087b10e5e14ac76349ef8aca1bd41dc8fdc93d70ff42b78f1a93c700d404a49dba23614724b8c0e31f1924f67b0854c920315a41e08180914705040df80e31c41228603e8f36904f1bc47c14769a03a1da234ac6312551155e2fc8632898b1a547d4419d8aae1bc44fa8e1d12e24ab44f183fd13e21314765819d0a3a347c4f744c5904e032c4f885570a8e3d3448080cd13d614f426286eb1142228c407877b0de624f475a81391dfe3c4c4ed482793e24ab44f183fd0aae1bac2a1853d1142228c7ef81d3127a04e40d687b7108e209c2c4872d0ef61bcc377874f1bea3df2413c5570dd6209c6fb89da9fbf3b2c4f84e1d9d9e27c23b1c14125460b1c75445578aae27c2392c3ab0bf7049c2fd45578ef63b3c4b892ad13c61d8c4fa83fd1a3e27bc2ab880f1142228c37287250e9a1c847ef83c29a3f4ab44f1880f127a0eac28a81270aa61b6c2fd81890ef63bfc4ed4763a55a278c407893d1d9e25c41d58e1d0ee20fc43b189ef0a2a049c2a986db0bf63bfc89547638ee21cc43b188a11146155c3a68d1f230d4ac61e08696a33b038c81e47f7933a46723d3c7a70fed4abe2b28f348d2f15a405880bb0d2e01e47858ed1027e220a34bc69703014ab63c389f0a557151c25952a98aca12e21c7c1e903ca0e3a7d5c5c91f55495e2f9863b24ad4a9e73287cd1c62168c40c52a58a8214d42a4853b0bf209a42538632a54706fc71047898f12080a950cc2918820a546024425884a2d42886c58f22194a7e21680f50ed615f42c084e90a9206f2078c14301e102b671c8643015a0a2a1f3c1e903ce0f9a94ec509067106de0c581b690b3015436a42f385ea21620b0c161138e0bcc4d782f911d90bce17882f31221336e2c88cdaa537050c41852998992160a94bc21902ce180a8f7c1e503ce0b92897c13f23dd1d862c88761225d460e2aa90009d0b18cc37a8e849ba737bc6e986ab1bad402e8c1900d201634828c1ccbb19ce0a4c6544a6194c23ada703cdb519da087c68e4bed80ce154c70390be90472fb44119182998f0d7c6635295869236526c7cd8f06860d646644d8f99a60d346c75293823637a42038338a16f095485b44718052171c24f850f08e247dc306528f82da4a3a948c02b213e3a546f3528f806e) (ReplayFast.packedGroup 6 0x141429d853d1c762b0428789310456090c5538ac30bba0b0c2fe82c52226193456384e912b2255c33d895095e7179c39347ed94c62a2c3f68a63055e2a2a575c03b23d12b2e2e582230be2182a326c6c10d761932531ca6306be2af2543c16d2599226e24f889a94c72b245318abb0e222b2a53dc04901f601c2531c3511579295601a85070a16028c8df4a2194422a7414c8a8a94430a8414a8ac493f314c48a4480781fa133440349d78be6269c465d1dd0cfd231e02684db118b269c3e487a301a115462f6802b047612848218de68a23154428848b98ace02447644823945613ec48a436d904622e41b68bc506b22fe22b8c5711b1e36522b8d2950ae122e6411836d06a20d545e343d587ae0f52403c891093a390c40384fe91631c343a848af8df23a2a456c49b109d229e0f589bc914b152c53d489b805a491a41cc7791071213e019884e91331de47b4420b80fe082a448c5cd24c911ce2ea8472911f0a4c85040f1837e03c2444c03919ad083e0a7820e910300e4970487b855e3672325c2b520c102be057864a90eb47bc8fd456da3de15b2419c575106521ce09e91728337066c713407b80f63c42107c083041d219e1fe89d688e700cc239485f842a0e5a42ec73f1f4d216e0aa80728a3f399c28f484f8baa3f440f641ff800a000c0ff8de6909b010424484d5208e3f32425c5cf1bcd1e164258785197208941168cc09097212c683823104723432425cc9b193208fc64f4785843a088c6b3477f91b6256c27d894c8eef173c83d47698a7e160a0bdc567010e05ea182c3051cb208023afcc950d46324a0e6c42d0d3603d43b4929f0ebe35f20e5c1cd109905062cb81411156072c46b842303962d4446b41cb839622d43bb887f0ac214340a088ab10ce007c00c90df0efe21b49118127205a03dc42b80cd14a91dfe3be8a8683971ddc43f814111560ff43bf85610396437c28681910862008c43692231ffa049c0ed8a63017a0fbc44a477f832210c400885bd004616ac39b90df066e0f841f290a905762254727907707de2a6457581a30696298a0e5c6f50836364c39283bb03962bca3bbcecf0282231c455471782722fb225fc1c30efd106678389988827436c46b437d8ab23bca0e6c1cd10bd0c866a48d790526376a0e6c06900ce22220a0c37d0de216440e683210b2e050443388b508261064689856509e622fa245cc7124be31521bec023078a16f419c85970642235c00885610a1a04dc190859710da049c2a98141116a073407c8867003e006481880f710fe062420180cd0bf62dd419e8b76839b0df40e6848b1dfa216a245c37d039a3bf487883c5002216f401185ab076a0ef419d88a5111e39bc05e924111310f7e66e8c5f06860d345e1437d839a050442888b9017e05041be88ad10ce13ac457437d86421594378859116a2436c2148d12839b165c0a088b50022008c00f801907be0df424581cd21ee21d2245c84f0822212a1bed2db06f90f7e1be81890272122c79983de89170ed42cb90f110ad0df6190859710d90c8624581d1077e0c843c291448643122c2cb837d097e0c841df83c5004616f41b2833b06561c5c2b8cd950ae2331c6c74717802216ac73783931ab915c66ca83551b1d0c860e883bf078a008c2de8365067616e42d985ab0e1a118c190852b86564b6493744bf891612fc2a5877d144112fe245877d097e1bac51044bf891649c42b483bf03a206042dc87770b660df425f869d078a008c2de83650676165c2d5877d08c60c3c18a8b41112214ac09e8f1311ad14ae1e280230b7a0d9419d924110e512fe3c292208917165c0a088b486fb165c0a0837d11690e4e04886310e2d0df61df83c50b7a008c1c9837d07bf165c44f43938b2e103c44f437d828a1bd41c9415188ce41bc43d41418b2e05041ef815110ce21b4245837d11ae11a4283856919b6227c1e280230b7a0cec3ba8b510eda3ea446982c9073a0cac6cb8d6107820bf4446437d8ac21cbc25f81890b0e16141be448b9186122c7f588d289170544436814107be06241fa83c50916227c09e83e9073a3aba245c69f0ad2219c2dc85bd0a0e008c23485b319b6364c1dd86f511ae1a7433d833915ea48140e5c3a9111905060a888670396122c2c98d931d9e227c46983c5004616f419d8141002216ac75492a305a60b1c195852b118619a406388951c9e3292295cecf02824a8c07184ef10ad072e0a881cb09173b3c43641cb90ce072c0a092a301c613d442b43df90fe0544407885c86fb0fdc29583df0ae105460a88973091621fc1fb80110046007c00c837d25ae21d21bec77b08ce41bc43d81530022008c6fd81370756049c5fe837d17e5122e0a8888108ce41bc4338ecf21ea161c2b088bf0a06122c44d889f1f2207042798856913704ec7e48ef691033b3c1fb856525d64b5c44f415192e605444408ecf11ad21e61dc8f668ac3119c83788ca82a3436c3788153004600644fc81510ac225cc43f442b88562d42433c8c50b1a229c44d8867230e22c4778897310f13bc676788c49bf71bd42b048c78e6e37ea44dc8c52372226c88a88791de2231c2c68fcb114d46e6462858d1b25229e86f88a6a22b23140e5c1cb1d953bc68dc88c49bf7164c0cb8ef099bb317c6fd8341069633722b0c58d0ac24452543c1d1150d48e61319238a30f)))) (q (q (ReplayFast.packedGroup 6 0x28496050338b96421240ac5ed102940a674484b893af136c4eb47619ec20f9a292c5250ec2107a806c12b03313d6e0918f5a9f9b163c37f91ec8d0f16ac2de86869dbf0c0479744e988d211ac27441a987ea06a2331c6e50a3a1de476f87370cc61d2a344c7790d113d061408f409e033f34780500b885e25ac6e35001865248123adc8850eb51fe63fc91229fdb4afc1034fb3860246c21f3c19708420f9c7d94f659c3e4a02791c6f3132a387c7b24ed587221d0470f899523d914b676a843f0a5a148c7914fd5875e463a769c7f11e0e3b4a7e8c4e302813f361d283af13413f2630986cc9f4f0a5c6ed4f9d865221ca7cac46d1b9d3cbe1fe8f2e9f230fec1fe896e9b8b151c6e24f83873a0ea44d04f7587f60fdc4ec4687998e11ac343814080eb183c81280749ed3274c17789be9ecf1bd43924f5581ea47f2708c197084238422edc5db0c653d4e6d784371b853d068e391389df7371c21b8db48c470e9477d900086470c8c3114f338bc212d2794cdff066d3c7e398876a9e273064623822f16353c460fc82b69e1b0e7449d4f0192760e8c49948858d36050444247b586020bf447847ad87f21ed23b2c5911c1e281c6c984290eca3952333c3a50f5a4002311c6670c461b3a778c3fb0fed1e9e1d78067088a1e9c0814ecd8e5e3c32757c0cb25bd06060a181809d2f0eb47f64e8b876a4a2a73fc57d0afe0f8273cc57d0e9939666da8bfb14be0d6c7208dde9cab0eec37a923a907b20f47704e27861e389a64dc77d081e326a046c08d21dd389e3be8fd69bf7115c6384deb8cb647426e2c0910d292bce2ee8af289d313a40a04da789821a6c7ce875a9b33074463e4d97837e31f251bc597146d36560a283bb221d363e05e8e469ad719ac704468987821a2241ad0591069102e819840b239d07e601f81f89ab307a40f18be8933f3ad43a9492d933e0eac1ce892c933f267c1d0892e97b32f646b5834f1ab130e661c8c15051e31325f5c0bb011a159c7a991ab2251297e5f5833d14bd2fae6d0835317d5198e331866920de26540228f411f9935f68a090070ea5359e02585f120512d165a782951689358673a9088869735841a590369ac32f6c1478bd09abb0a5414d835d1795349e39b83e4998739fc18545a18b3e168433f4cb1a27a32c48cc8d789963369c1488cc489c311a423584e10281328e8058d2719460a4414f8cb09947330c14c8ca29a4f402c80682a11a4d34e61308e469a6711a42358f95028134b60538d139d42458c3a74d0d814e0a2a683ccc70d9914462c2851099bb1ccc370874c99af3ca44e645779cea15da663c6930282434a2c3c587232d32e68f08c4e994b15a47d58eb5241a48ea64fc0392281326e2b48f01028a0654415928c9933029c86344bb9f6212ea64ac55d17ab20b464a4bcf8072092471e4bcd979a2f3c69c834f1a592f365e68bd5068234ca5e6c35b06862f3264ad2d31de532163098eb498bf3d541454c5d9912126c6424c5586ea0f72603c1911d252ff60c883e29763417c2b1813696ff1fec5bf8bc310562f1a5bfcb7f0ff71fec5fe8c5317620d441aa8c07239631725fec33f06860cf41a08c7b1816472c5da47fb98c231443fd834706922ecc8e58c6c97633144629835317612fe61ee8e9707c52fd67fb8e5513452fb60ff8f74978f2f1c6308c0b06ae2ed25e3cbc718120d745d94bc786a20d4c5d54bc39d9a2f0c1af835518112f0e636835118292dfe55c92671c82003489f4ab9808645ac2d48e6e8917122c9308ab9079230aa5bbcda919c22ddc1ac83571b8a20ac5fa4b779b52338419f8d9896eb1cc43b6874e961f1a8c3548c4895eb05342138fb2912f225c42291a695931a8485748158d422052563cac701fe04045874ac7963603f45bf4ac58b9608ec6f34ac38b4a429236cc6dd0db12b062b284b28df7050437d869c957b012c0ef84a100521f0a55dc36d22d615c255cd26118a52ad66e38da1079a3522553ca07113905ae2b8816b17d1298e29c8a631e3d2a2e006809694c717643944a5f86822fea524c04303f1256619f8c5292a3178c2ef836c9263053407181bc90b7142c94e47ed9faa05023c2c229211109b613687850b351206282853b0a6247a4240803b097119362f685c7047e39e22bbc5f3040111c601c825f22b50c168fb860a8217042c8a9422b957a15ec2bc85090a1611c41f183e5066e0d941c18373154e08ac55a8abb087208945318a8b0e722b1414f857724722b0c35685f1060915de5318a8b007e2aec282850b0aee04dc1a98a5e8aef14fc298817f03460602238c5090a160ce455c8abd14c62a2c282803f067a0d1c2388abb14be0f0409b447194c62a2c1a3834914be472c564422b94c62a2c1578a63151608ac73387ed1492298c545822b2012297c014821b048a096412e8aa715762b0c02585f108e22b0424f885b0f263994102836506ce07ec55c447194c620b4545422b8fda298c5458ac9045611c410d824504b209745538abb1586171c6f58ac30be229240258ac1005a127c306881b104239943cc8205074201ca238ca6323b62a2a115ca63151608ac55d82591cc108ae3f68a4914be00a45318a8b0a0a14fc298839b02aa05fc115821b048a09745538ac3009617c42e384711582392424c8f8284571fb4524815514c62a2c0f185790aee) (q (ReplayFast.packedGroup 6 0x384a20cd193144e10144f040d782b20c3c1408d490a2213641468191078a0b1c16482c1175237742728d1d01423fdc2f9863b0afa01343ba87d10faa39ec1f280d70f1a1fbc19482070d0a0e7c439415996062c1c7c4408d811a10640ac468b9cca395a0acc08d036202340ac876f097e1a2c2138dc724a61fe43d3890707ee248a3d3c4271b8e3aa425f9253029a062c0de87f9101a032c3d38d7905f621e44df83f713491e9e1768319108e0fdc3d389a4908f1e9c4df480d927e0fdc4ae47f9942e243c3acc4ef14391a2e3b7808d02b2211c34587591b8e1fe4345880d120e23fc491927b11b520365d4880d01fe35e2345cc7d03861a2a423cd97011920d614680c8901b0c7418c8313106a0b1c6e38ea90eb2203241ac31306320c74965880d03b33c04795406d83b2026c5b6806d0763019c1d8480d921e26b44a2806716da004c78447f9836631f23dbc03522a507c60f882b68edf02343b7815883b3026c49981d916d91dfe48b891b09d624523bac63b0f421e7c3c687cf211e09f410d8589851a0c9a28cd24f1ba9056604681590833071463e41cda0e228b427b8a3482b3056428881b10119056604681590363070463e415982b207340d88a25141629141fb8dc7084e282c522872f144a489c0ce41b18832494c0d844198eea26420d8c1cd02b216243ac8dc701ea4b2c63e81b10efe2c0c28c856505923cd46bc84190602241a3bac4f710451bae27b89168b13285c27d890e88331bac20c872f24d6162447f87f9108d106637589f31246448c20c87f08eb33dd450683f313e51a2e4fd89e1128a4b6c51341cd83160732288c511147224842778a3e8a23388c86f4159838631f2046c08d02b248f4288467991b2250c035892e8a2331f43ac81cf0f6e1dd433c9185063e371c6bc880d0a221a2c41a89a48d171bd418f862d077247c47e786c70d1614e42f38aff0da6341a41ac9731265144637a85111b6a3bac11e822504622222406c945101a27bc1dc8fc71f9d20368c28dc7135a14441d68db48f6f25fc4bb89270eea19e44c7831f07ee35e46e390f5075e14446da4759a14a15a43ba86791caa383c8f8862b1f8e1d6447889b709f226c23acc3bb075236d233cd00b0cf225fa319ca171f2a284a288c37b0eca3472224cfb91b9d056677e808d0c660c7463e81d103aa3f5c6bc878722b2114422487590c5a3f3c36d87b721e236648678fcb0f5220344f489e711fe24ec288855500d204e44f681590ab620d47ad47b79dd61bac8788d991f9625ec49d47598eb23bac31586eb1baa08fc4d2893312f626fa319c78712ee263c18e87b703a2249c4ff845d081e18ca4ffc3b5089210044b747b7a1c6118c4b783bf25b6249a3b2c229043a089c6ea90a119d901b648a806d11e11d6604d8b6d047a23c449983b180d226c20ecc8db00d62522046c08d03b248f41d8467b833e160a33cc42f13fe371a0d4c18903510ec685280f907621d948c28dc7085e0d9433d875912e6283450586791af20bf46fc89a48eb346146e380f9144a27ec51390bf0e5e19e43db8d79108e1aa43ac4fc79426285c3728fc71f2b3e54511467b8eca46146e3842f06ca429407c894512b6257433c8d7905ee02f449b467985920aec16382c11bba35245d48d1d0cf219ec02680a11fda03423b2d0a501f2249c4bf8977131a263c1fb8dc7085e0d943b28d7905fa43d64b28df987720eac6da476585920aec16382c11bba35245d48d1d0cf219ec02680a11fda034a1d8d0a50e623ea45ba874d0c7a1b8c6fc41d983b23bf404683b10eca2914505906b931a3f2c0ce43b1881e0ec41da8dc71b6a41ac87a8403127e0eb44d250f592ba0eb44df506b924e0eb44b2476598fa07543b2915908a2366483590f1927e0e844ec506b9f9627a427d88fe9b3325741d089f28ecb249c4bb898f0c674b6c4b74563858a3472046c5630eca36645818b070ad202348c28dc7085e05145038d930dea395470783bb0a9a1b7437185f91d6a3cb43a78e5f031e38ac90283950c66084c2538ed11c2d02362b48b03160e25fc4bb898f07ee371c21781451caa383c83586e30bf202340e78e02a0d7261c4c684fb11cd1d962b185691f521bc4398874f0e9a41ac36e8765110a0ffc4548eb9113943be0e78c7ca1bf245c86dc4f51469264648b84fd145526061fb88e092f325e486d92e9145125e64c0899107ee25e286dc3fd080627f2444cb6d19da222468e41d983b231f2869c1d518f942be1628e06a14b076c63e483b935e20ec0ce4dfb851a43846ed8d2d23a5366e1468e090ea2458c6514ca19c7e31da4d4c2271941217e37f885e921b339c19f8d9a88a31144224cdfb08961122228cc611b6a11446d448ed935223b4036890c935301a403389a89bf737ec6e34fd993923f644e650a1a4722db2844c44b089e358a33ec63b009617cc10191dd0cf90dc62028370a10b17cc33f440b84424a420e4c1c9081505be0b6816ea09713848254d958dea3652564c5c51591201e01688068a3f476c28f4ab18d4a2ac2452c53f11492b1611792488d0f11a43434a6380562b1236cc6ef0db124c621389308a97152c5314891805a224282fc5672591411e2c79214821b04349014ec7845e3b1a2fdc5530bf51a5e0e78696a0871514897440b8386102a419c779241905be0b78832a06f) (ReplayFast.packedGroup 6 0x373c10d849d03f637543588e8d1c5107ee016821b1a72092c6da8d1d009601c43c987951cca1ffc237859f0ba2427c6ef836506ce07ec6d044ff874e18cc27f8d788b9b385416d86fa89ff2db4080806d0996135415a864b1b9e127427f84b5017e23d227fc02d0436092c68e804b00e21e4c3ca8e650ffe11bc2cf8202874f376c3198b6d1af2246c1468321074e0b4468e92a91baa077c8408ac4874f2db408086af00da132c6ee86370b9a38ec10d86871baa1714250855510362084732880923ae13fc1d346878436040469c824b1a3a475c3438e6509b61f645d4830b05a63bea2e6cdcf0b9a2db403684cb255237541208943a49e38a48fb85549237376c5b68d7900da1abc080891b11f21b3c954863292670b7c5d448f9817e23e2497cd791df611744e3465d849607e2319cb6d00da19746bc8ced046600ac26584d51b9e04042ea849d109e11bc65888050f3629ec0388ba9009618ca32ecd791bb633b414e865d16d9246e063806c8a332ac428c43a7874e347246cc6b11ac1211e6bc8d4919624232416c2350ff3172c2f88acb1036207473287bb040600046f341e183c21ee473287cd24ae3a7c68e8ba904ae44023dac02d0b921ec653d902521311e9e6998c851dfd1dfe1c0854c806311bc0188bfa8edf13344274765843638f239fd0e11a591bde2f8860b10264962343d1d723ba421232ec2330eee1eec3ed86af212918ce1678d1c8c3f03ec18345558d42425a155c039055514be2f182b1168114661618ba8897f0a348a04449893611ba1d3c2cf175107c61658ba8836317847cb4179821e31f20acc70b21ad042e1b489a281af398c6e7406da47a01b2046c81f0c1d022e12d825d0a3101b604581b10216022c046819101ae49dc20e814d1e2a10448e790730d0e1fe40ac806d02f207c46bc83a3a3fe46a447b41f1a39e0d941e28b03160e0b0c15e8d1d1a921bd431585650e4237548d98e67132e33b42e185df04463e9c5f64179883a473c3438f1505020f7419680c11f610566839841d06ca1a7c10d8319041235e468e815902f212643178dd50be208043e588131596182c67685c903b320b46e7417999ae0bd43bf41598632473c3438e11050244e439f868f198e19740f840d78216022c0468421097e3aa406b83a7097e108475481d901af10848e786871d5212fc18c8159121e27844a280d702962fec1d081271b6a288c3da855b01d23ce406440d7942e243c06b875882b30c646bc84211b8e38343d8815907f623fc17a89c082b346d4491410b811602340858ed7038241cc288410b811a022c79f81590a22035e0c8842101ea0a046ff8bf88117023406b810b0746383418f8d7902f2022c20d8dc71df60ee422483fd017a3da2224c41b1df62594177876512ce34741408c54811705e408584490a5e022c2aa8db50ad70eac78645558a5e022c7068419073610fc3f887f3133a2adc2aa856b1ee227b449d85ef8aa63d1a2b5c9f312ba28cc521812723051556807914b231114be87781d88893042c18f8d791c1a21fc43e898f12de1ec44b382ef12ca022c49383a5027637c42b58eff0cc61b6c7c0898a8117073c04583c11ea23ed20bcc10b12fe11240bc89ad23e214e491f41798dea106c0c8831f1af205e43b28d1d06ea3fea224c191063e11244a28e0d144e35e407c869f16022c144f0813d0dda0e9c10d862d061637543ee881f0c1e12642aa861f0dee392c2978ced0bde172c30443a793c225144d683a71e55112645a88b3039e3b745f5876f0891187e24d8dce82f336d47758179075a25120bcc1cf1dba05e431943a3811a035c869810b83222c1c08590a50746106c8e783bb0ad2383c6c98fab0c3e265a1d1c10b214a1e9c1d183c11f6a36d46e290f922f2373c3b7839d13d246dc4f343a38f4e35e40858847214a383446c88ff1246243c478813d0dda0e8c76d48d98ad2383446c891b1b6a3eac4978f83135924be112823d1a3a42cc5b6491b8736246c4d689a1027a1bb476d491b85f61d941b889e091b346445134889827a1bb4914484782161e9c6bc88e712fe0bd43d88966821738343d38d7908123f8c80c8dc7108e25a40e883bd00da18ac6ea810b11fe1014491410b81fe2ea444484051276042c4d0488992ba26fc085c067046a2db467680390215211e4b4901903a2249c4738fe30f4e35e41de896500da1d94033862b1a3a2db402a90b90d991ed66bc8ba901f62db401a825321f60b823d3c19116062c1c706831d214a1e9c4238dc7239e10640a28d950dea0eec2b48e0f1b261ed2423c69f078a0b1c16482bb05822ea46ee8d491a3a028431d85f304fe20363ea87ef09b619fa3d3c31d214a0c641898e0d03222c0c583887f10fa25fc4c789650f4e106c0a28d950dea0eec2b48e0f0f6b0f8c793861f1c3d1e9e176819116062c1c4b78f910746371c21e82bb0fe23b9c770872d1dfe349c8118f7281af02340ac80bd01ad1dbe50b8a2308da284a06bc08d02b2368c06b8d790ede42943ba87a70f6a371c7b384188f6b35e43ba821b011a05641408d490a221364146841b0f6a2ea416f82d91bba347431d85f324b21fbc35490848f6b35e43ba80ff11fe243c1e0839d1b691e9e4c688e7060225fa3bac7751f66289417f89ac8eeb24843da890e8edf0564342c4091ead035e0ac819101ae))) (q (q (ReplayFast.packedGroup 6 0x17241828e28854b00c408680d7048a192a0f0c031021a035c1588d9c81af04346ee806d19da07846ea80d71a3a135412b8dcf10061a9424d88211595095e2e584cb09aa373c019844881af37740f08dd519da172c086803100da132c06b8d4909aa373c019849b08de1ff4408851883c333b40f0810d1bba00c403684cb0d82175c1818d1d04ae13546e7846516da4a9413481111eb20a941428e07256a0bac5d4844d09b616744dc44658baa00cc110804b093a491484743a79d420d9e39b8c068607175c3608ddd09962c0c58382c304a217f44c98ba909320ae46a480a109aa373c26d80330baa11bc3fe879d05562db495290b5196e051474242ab809203f406842a582220c9c95a844705d5095e086806d16062c1c12b41259c8607742328473000e143408b8125150e2fea12bd26d1d41078608682b3006104360188ddb021a0a340f081fb1a920a5c89d41fb851a1cfa0f0c10d051a37746ed803100da132c5b681fb007e21ec6ea85c50d42095c3b281e084af21ec6ea8e3b048a3474101c4a11d8d07ee6768dfb021907865b689431b9d04366ee8ddb0c6e00c403684cb03c237542f686a11592209441487cd1022390c0fd820316da096c01c82571a923a7c84e867f1752027c26c810c84af096c97182a50bce17a46ef8dcf1ce6476c5fd420383f6377403684cb159220a472188251cca38a46e7820303be3472101c031048a0abc71d41fb9bba01b42658ac9104a1f34732803119da07ec6a48e9f17520b0c68e822324ad07ee03684cb159220a43de8ced14c62db440f88251cca1a8401881e701ae34741118acb1096269c0f68499005e2ea46e78111014e2fec02884671da23e2a0f0c1e110f600c20f0cddb1bba00c403681e116da09a467685cf099607ec6a482030b9e440424c84ad1b9e4974019880108dd080e5d48e9f1c6a49720fdcced0b9e18dc26582bd05722ea468e85f30d46497426d92bb1049078667685cf1bba00c403681fb1a92078426582c31752210474f41fb8b9e035c0f0cd1d04423a5206bc2b9006307846ea80d7006207ec0368d790d62132c26a864b1b9e086c12485c909363474000c5f10c16206c40e8e650ffe080c000846e83c3167c06bc0d7006235e40368ced03c23754358825719620b4416b84d51a3a2ea46e7849b2065095e6768d7903c2375411a803100da132c1b341e199da00c406b863d00da2c0c58385d70bee1acc0f08cb105ae134c75081e707aa1cdc37d874d09c611a475a41e180da07ec01880d703c235246bc82571a3a087435984cb09aa00d46e781ed109e1ee43dd8499254e1f6c7408ba904d604147c285691c160b7c22e8efb17e20c0a12bc6b30bee175c31e81e504ae3a0416e85cc83c3035c01881fb00da079c35985f70bae18f45818b0709a63a8415683d505ae1bec4978e1504d63a0206bc03103f601b427080d7051a327c6ee8d7909962c0c5838ced196213546e780330baa07846ea8235093611bc8fb909883c3134c75083d503ce00d40f082e900a239f490e41e18bae079c02a90b5059e078206bcd791bba1aa401881fb00da035c2cf8dd50556352431d84d50c96373c10d82490936172437b8d1c8557035c01882ab03f5035e0188d7900da132c67680d71baa08d41b3c4d5115a373a06bcced1af2377435480d7175203fc1b38d9f1a390d9e6bc8ced01ae2ea407f80310bae377435481fb216a0d9c42382e704620dec6da436783f601540f284e10062078601a8ea11cfa21d206bcd791bba00c40fd806d0996035c68e821d09aa0d9c6e78d49109e12640f04367855a166c169826b125d035e270803103f601b45818b0704ae42d42fe81e50bae00d405191010292129c2578e850a9a196c37c86148063376c3048dd50b8a35e435683a703f601b4265803101ae347411485f106ce0a3419082d717520b5407f87850f96399440987d90c160c2c24d8efb1b9e097c71d43678ba218ca06bcddb1af20b745d482d11a920c8427f40318c121b3c6bc8ddb1baa1ab41d381fb1bba138431b8031051a0c840538bcf1a3a08a44eb8ba9020a014406b82d304be11c4230816081af36d401c81e31af2014497282d3004a371c77d8369033a20ec19691168063376c6ee86370c121b3c6bc8dd50d5a07ec1d3806d09960d9c5648105104a1e4440887e1006234741149085102a13cc183403180a2377401c84cb0492025c8a9849901ae171440a8ac9047e20a46da8e4302da00c2304c3a70b3f48e40fd43a799da35e41d38dd5046a376c357829d0b9e01b426586091a3a17c42cf85d11bba18ce5d482d71a9218e47f792588c1333b46bc83a71baa08d43678ddb0d5e07ec036829d0c120b4415b859b11f2094c07f8933125d18266bc8dd5046a1abc14e85cf00da132c6ee925d0bda20a440f8608874f376c6bc86af00da33b414e85cf09960e9c68e821d0b3e37742e88ba905ae352431c8655104a20a43e687bd2162000c42545d18d5e03fc3ab83071cd241d22cfc21d053a173c92e8825105239943de908f0002212a1d3cddb1af21abc676829d0b9e07ec03684cb04ae0e9c16e82d11752352427fc6391c6e223a1d3c1fb1bb635e4357806d006a33b414e86cb06ce028c082910105b247d492d436780da2ea407f80c711f107ee6bc806d16da18cc1d384ff051a040426584d50c96) (ReplayFast.packedGroup 6 0x1fa43f3858700ee3acc4218953097a06bc757875c8a0725744df871714850f468ac8a09141a269449f89d908a202a403381390aa61bb41a48fe902bd013e2c5891f11f6140c48b89071246236c47f81890e5e04e42a986ed07a226643f287e90fce161c759878b108606bc0278bbc88fb0d746024131826211f45a143d18e5e0cac37683d113312d0e87e861086673814809833290531ac463a47eb905241121e8c7e50fd60f42489c91317d62c541208c1096772eb41148bb693532cec5ac8d0f13512cee5ac8b3b043a2d0a5accb591a1e331201bcb59006e2f825f6c229162d2fae489823504662c9a5f2c3370ae12f3e30c8726951720ac7208a8b02fd2ef63e9875c951700545454ba9881244c25d0c3b51fa52d8e8448db496831c6c40b4b058e0e39da25dc41509752c0601c91bc95931bcc7a24ac59a5a32c249ec5050721238e49e88e284071a94101471f84521c7a3fcc2230ff1056612a8158905b0a3c4164abd851a4752516c0bf145913ae418904c839b0734275464581f21912402c10f1009210628588408dcf0d443734125848204922aac5c50aa9136612484d88f6f04143db48a58a8a22920d8c4d503611b6639986d894c7163c76a48758a7a3c8a274c4e910e915b6274856c869735741a54a3d845e359a516d0c517d5289e3bc8ca4944708bc55e49ff95221c9a4f7c0f502823ec23a0c7411fb5100e200840312dd27961e78329240a0e8a4f0c5ff0d99268e16382df0d91264e17a8920932338fc649472984ca1ca24c1cf151e5126067f3899892ff1cbc296497d977a44ac64b497ba1022b2a4b5c5291479219e4b5886692eb0fdc766496d8dea48124b4c699209d250e19483ce92272c6c623823b1809219e433898313c9241648988e3920a238a433c867128512ee81784ba928b032c6d3494392ea25b249ec3fd130124ce7b887f0911322240ce490588062412497cb1b188a127c623491b838a442c29c8eb091f307147ae8eb091eb2a3472f48cb816a18440d190028eff0dfc3bf48b7818a265477548ad9f46076a40fc81f142d212e02a8569252d211e156882289d728c451c84eb147d21060c685829077047419941b5807239ba02bc09b1e76159402b84b0828f051c0da483188d211ac7e84829801a0cca412c3d505d1208e0538f08904318b43158096903f284c2758a1c903b003c0108136860b0c1430248158e8e1322404d1f501ed03162ef80c48ba302dc7688fae83e317440f88d08900b05cc7f2425784ae32ec5a7823b1ae1173e27f85cf169d20069738ab08fff39d48eb47e182aa2fda158c2b118811dde3bb904115891f6e1638dc28f9b044c63b405380a620c238fce5b0f091c4e01c913e8e07043c63b44ad8e061c4c256470b8e161c7c90c84ad9cee12b22e8c1f10ba232ea3dacfa905922d423cacd351b5e0a5c669464589fa208a116c645045a36b410f8ce48ecb33a414b8d448e7f1cfc6e484a116c51cfe24d849d16c91a1e3438dd08df72ccc5b38297168d1be63738cc906822f12373c33f06ae2f92116c22d0c891ace69e8ce1052e370a116c22d0446334a350c5372555185630a8d1a8d0f339414b8d408cff2e3c14b8b9a8cab14147e046459a32327411c8d108c6708844eb4615993a0a5c68246098e66270c32245db833e191c26445d184422d3a2e7c0fd174117360ba81650a99167e373897c8ac7164c49e452f9ec2388228ccf6103791326264867a89ff040407f8b1085630ac45c2433b87b61b5c19d44d98072432a224c0f7089239b2179c2f3116d12b604b809b0ad24a6a239c63713ad112602c80f6860b14d439043038f9a495a158c0fb164105662fe871f02b10a9614e8dd084af095c599824119c9095e11a823316c907c68ce8233043a2cfa0f0c17318ed076624c8484824b127c3da410d893212748418dca81af02bc33d408b8be6232c851406d83ce387c8b140318062035c092810d0a5e0ac45b68d9d1baa01b4117856280db00c4092810d00da14bc5b684cb09aa21ec3258dcf1baa091404585c91c52347440185f1256d043606b8031024a1adc5818b0719da043410d90af03b22db41628d1d044637542eb92a51d0212bc385854d006a044490c41d999da08842b1410d824a035c018806d021a2db40f08d49058a347467684d3056604441658ba903b237542f88257248638c20ecc63d0d6e175c2fb8269050a4a9477e84e30d39043667680d700620494036810d1a3a012c01584cb09aa373c2ea849d08de20143cd807101fa07c2092c0d7006201b46ed81251baa0a94676803f055e1d941528ced057e352431c84cb03b22db41628d1d0be20abc12d8e3b1b9e45f46ef82c51a3a0afc6a492b505922ea40508e310f8a1f3c3ff827f1ce60f1455a8ab917f507661528ced055e132c1628d1d158a20743ff8e2903b10a961628d1d04460b1468e85f1057e352414b86391cf607c2092c0d7006201b408681251a39078601882bf01ad04962fb86bb1bb6132c43d8ced057e352431c8297054a086c857822116da0b2c5d4804d014220643e8812503c2373a092c03302490a9643d8ced057e352414b85f70d760b2c5d492a70f721ddc0f68b6d1b9e09a40f0c4ad0bb5043606b82c50061035e018806d1bba043406b852f16da07846ea82a51a3a08bc2f68b6d099613546e7924f0d4a)) (q (ReplayFast.packedGroup 6 0x2740e881c312ce3bf44e98fcb081e270204ec09d0156104420789668157270404e893700ee271496d832b06661dcc4e9409d80ee27141df809d025e0a143be83331afa14ac4e0409d877e0654441813f10761df42424077813a24dc1b280768153030c2e84077813a24dc4498895138e02a44b38077015627041ce90e513a63dc43f889f10886166c180868913a102ae03b809d126e271c07c81450dea0eec7d2841b0b360e8c1d48db91aca1de419340778152259c4e3809d126e03e41f883fd07f2274c4e0873d0de2107c0a283bb1ece48ac37e83970b360e8c4e682dd075201da054c09d0e7624da04ec0ab013a10344e9409d82a6105c4b38139081e270420283a11ee221cc1b884510f5207f41a38349133602740ab8e97015227242a780650b360e541de863117aa09c220bc895039102ae0a989c7075e259c055842513a502ae07c8153138e0ebc4b380ab138204ec2b58893112a1cdc20b89cb086227443318779072a3bfc0938585125510c61fd86ed03220c047698442882f054c4e383af12ce03e405589c11e32274418084f51de23f62055c153006f02ac01b8394815724dc21880ab1e2a271201bc411126e271c1d58411126e271c0c58417138a107478a873707c6049c43c8411126e23dc4e3859b0746019c92982bd139a00dc27a877913a102ae49b814d0b26224c44a8431138a1bd432a805d0a0a437405589da886310444e383ab082f10ac4e99251126e0fdc39783e90a5a0ede09181270a3a0e521d7c937075e25cc22d89c4875f0ebc4e98475082d0ebe4e98497138a1cdc0c883af07fa24dc09c8893112a27041d286ed06e221cc7b88edb03fa0ca43f88d2708860bb414484750db20e5454885050ab6198c5ea86e520de2a4c1378e0908f6133c7c643af926e10c42cd83af08ea0e542ad83b70a3e1b941e189c11f3a15c224bc973126d11d649b855307fa0eac4b981270bde14544e2809d0f52267436d8737138238bc2b787f30e9a482c33b84430ef2032c17689d12316448222dc76d16a23bfc55b83f10db614541ca4417876e0e52207c3b70862105c1da8475081e116c18a8b7e88eb0edc218841722a90ede49b83b721ce271a1ffccd506be36da1dbc55b0dea224c44a8973138a064468586e51c121cdc4e891c30836468423a893d139213c44e643b39dfa274a1cac597139d0d960e885fa850b07443224279877e1a5a136c6b104f108561908291053e355a108d2690422340414c8cb484230a541508d5683ff13d42798a1482670f8c1b98d26825704ac37f855d0dca1baa095c13306ca0e54108855d0b6204ac8b58f1d076504ae2da85b10b4a04ac136821103fe0c9c66382150dfe16cc0998737201a106c66684970c0a1b14142874e876716d42d885a5025609b410881ff064e331c10a83950aba14140a28fcd0b5e45ac19c8ea5002a006c54580f705160dcc175439587761bfc0a2867284db08440ff812b0dfe16c409981450aba0ecc1ca844d04da3c141ff8fc4872b0ecc0a2885e84db11349498fc4842316c41db86ff028a08441ca872522d614720ffc5b50b6641a2095c6ff0b6216bc09981450aba14140ff8c95077608541cb83950e3e46cc2fc854d04da125c09583d318bd04ae2da85b30aba141465181b12572146c3a3812b0f5d1c7e37f8145042a0e541cb8a890e3e166c30d826c8e3f2a7c54683d31d4107fe37f85b50b6616940a2855d0a0a07fc3728ea525721d4409585730d0646cc24b80b9108919ce10a839486cb031c4b0427d84fa36143518d8684fb1aac3528d8884f31aa43578de483ff0ad433986ff0266157415681ff25721bac8d141ff8ce604cc0a2855d02a614143a481ff236625820ffc2ad051a17ac1b28b07154a2ba456681ff161a18ec13c85fd156608741008e7b0f8a1f2452c87bb0f9e1e6484d81ed04fa294c5848003000a468c24c807284f3150437f8f3c83ff2ba455285eb212217fc5858a9b1566172c20581ff14a609e484d8a5907d21ac438f46eb87762f3a099c1330a391b9e14c8b8c8d0b1a1414d82a118911a16602829f1825155e3be8ba0897730fc1208b1e87ff21641ca430f8e32155a0d7c58b122a1bac490404f97c61b9c1a9833d1781010e3be804f061e11741f881af1c4e1a1402183ff034612ea021c68503a21df4027830f08ba0fc40d78e270ea61d3433986610e660cd439185710976078c0218e71152218c470c9222890b396452f84848ebb3cb482a47178aba398c82c913f25711a1602792868c8b3a2c64d45fb9d1629822c5c645146213e451c413182623b722c3c6ab1ae1140e2b88e0506d912f630d92248977297c2288485a2ae2fca201c46908ce12c21e8c0832285060603f8180835f013c5d4415d8aca2b220a8cb050aad01de0668b9e809f02f4027877d018201dc1df818b2062070c3728ffd2446008425d40778ea60acc82e404f877e1a1477e83b5077a1e1c3be80c7009e0574286855b0dca41bc28e8cdd02a21d4c59e8045090a21f403b415d92ee263c493896511ce25bc4c5840300ce1bb44c0815c809f0ef4063877d0f0e0ed477e83bf0d0a0e6c146804f0dca41bc28e8e631c0a340a03bc6611bea2654919404f809e45641e881890a0601dc7cc87b30fce17ec96a89ec80ef1cbc0c491590b1625344aa893b027a1bb4195836f0fca) (ReplayFast.packedGroup 6 0xd360f181e91ab632ec1a68d76872b078c0f48aec8727078c0f382b707261d246ac439383c607a45e44365809e1be219ec3ab140e21aa195c021001e06943a48bb0856f0adc651803680470cac0f381e303d20e4c176844f088e0d940118351067a33421c9c043006e079c0f18ca31962078c0f4844b07250dc639b91e686cb010c01b81e703c607a46768da11a9232c419f828f088e2d8a195c32b03ce07a41ee878711510cae021803703ce078c0f483ed06560d941b88cc9052e34c455a845507271d242b8437186ca010c01b83ed03ce07a41ee81e3079a2ddc22a8dc686cb010c01b83ed03ce078c0f48d2f19520cfc69a845515690cae021803707da079c0f181e919460cac6978ca906960d340d18d470e921182195c1e703c60cac1e68cbd051e3382195c1e303d240d2179c6e305e502d605a80368643071480843118fe626743f88ee71c5e3cc47bb8f2485e71d1c7498674850b02f401b427180224ac20e5c82b1cba45aa0a0c0110d2d03260088fa90de21db43988569017a13143a58721017e3bb2011c043006e337c5b182951a75007e1088ca308b230d200cc311006d0046064846b08d205048318011019234cc5964011819202f40a0858f002211ac2838023003e00640e590dd218d072e01b80c913ea041c41840c983963fac0e58db105e622fc14288c3019209c445a85130ac10bce3c181ca850b072c3c188568193072c064878310d9072e17980c9050a072c063886483970324179886d0ef63bbc06482f308ce41bc434828504e2218443888490602004400c809510c611b45b88d8300d60c340e542f38b2e234c42b8271116a0c040a0858f08d6141c179889f06424374455432182760e9478783f310fe110c3f88ee71dee104a179c271116a0bcc975887f0fda25cc45542f390ae15941388bf111a609c406482f303b6004401185bf13de20c2179c5650ab60bcc27e88ba85e7032400880190aca0254179870f22ee22fa179c0c90ab6488c06480110032159404a846712fa1c7417983ab17650bce179850f164a3192179d16f18d90a1601b81410b7211a42d582f30cea44dc4188677059609c41428597116a1fb445583eb1af225d43b688d685e743ac926427985423312138c0430022008c00f80190efa1fb4863827104f2010c3f680370e722b1213cc77d008600dc3a98e51194509c618a8043249a0064011801f00221fb4863877d006e3984108814108d244dc165883083a7368c01b40c98282163c6c985bd00460cdc0648feb0282163c235850721ba15a406481d3018e00442de85bf0b56393c179832104e222147d442718b56032406380111c9e00640118c9904f2050401b82710b1e364c235846906561df4755845e8657219c2178c71181a0a5461843218282163c6c985b300320f041df87050e2a2234193821902ce205a179c5ab0192031c0088e4f0032008c64c8279028215a40e982710b1e364c28385b305e606841c887310ae20f041df816d111a0c9c10c816110ce10bc41f42f38b560044727803707be0f041df832702c230e461e834f175d09e60a080c90b1e364c13c428585e60be417b8850842b08541908d2b0532363213cc50708d605042c7867b0346031c00885ab1c9e16f4011833717d21d0c5e441d383a63ac2064c27101921382138c011004616fc4f792ca81930324418416382c631841a48c6c82c70cf41a18c7a8193007c00880c90086050434d880f05be1a4c2b4858f1b261fb44338163078206bc0a0858f08ce0044283846908061c2c25941638b7a05042c78d9300460cdc2b484670022141c2348271035e100c2598393095a058c91c804f16ed09c62de81410b1e364c01183370022007c00c8571237a0e4c0d741fd885e219c62140d9877203620ccc569028a0eec0cc841b02fe00d466640a9a1fa02a20e4c6e51d8906e68b58aec83573bfc55d416f83221cdc74740e595da0dcc6068c7106be320a06fc11b15d9036642e89dd13fd02ae20d885f132d02763f681c8806f165c01b4077a05e27bc0dc403780ee02744b383af138e0ecc03b89370156270401b88f7013a259c1d789c703aa4b6c2fd89c4815701dc04e8967075e103c4e3409d806e23dc0e08fbd12e101de01b88f71126225403b80bf01b24b2c0728cd680ef259c03b8129006e23dc0e78893112a02fc05881a11e6e3c2c0a182790d2e240470189c723b6166c4e0809d13a6060c4e2873701560f8469382bb059a2d044d440ab8e6e3a6489387791dfd027601b88f700ee04a444988951e6e037c01b88f700ee04a4058803711ee073c44988951e161ed408a4077806e23dc0e78893112a02c405d856920ce224c44a803711ee073c05890131e1500de055816f013a271c03b89c507e20fcc7548037138102ae04e89c700ee27141f480ab126e00dc2b589c1087e1fc478389990a460edc33340ab82de49e4055416f813a271c03b89c512ce0fa40b789c100ee271404e89c707ea06241d780ab01f210a443b83a3035603344e6869b0e6248020b7c077138a02744e383f5027a0e7475640ab93a601dc4e280ab138202744e381578e5e0fa491340ab82ae02ac4b380370dea0654701816f1f1d00de04e89c701f20ebc01b896682af03e40558967037e00da055c9d3013a271c03b89c5075e03e437a83e913ca3cba04ec077138a))))) (q (q (q (ReplayFast.packedGroup 6 0x263439b8191008600dc2038bfd02060c5415e82bf0b66229c8868a3f019a1df45cb41038aae019a074c067008600dc18a82bd0b66229c5c8406780ce29143988ec100ce2914467842481930e9494240678192256c0338a0b144a0fa496d819d12e626341fb872f075614b4093842b1481019e51280c912b60eac03380370206263407492850339051e5ce80368207019c077d27f006d032630880c9033a26340778a0b144a0e740339285006d03be83580c9819203a603380cba23200da064c98d144a282c1f483bb019226f41d48c611e5e073c3ba40c98dea282c2fc898c80cf019c4c680c9144a233c06580e912b625cc50580ef08b648fa077c0c900ce263451283ef01d2256c4b98a0b083606441d5828d119e26f44538fd50fe626742f78a410a0a478c6698ced19c21c4437a83fd10ba29143ad819b08fe1492074c0cb144a0fbc064828d119e073c13883bb032a26f445391db0752334a065ca2507de019c4c680c912420bd406580e9144a248417a83ef051a0c9c4538e61197503a643b8a451e5e3d9c50540cb944a019c49082f507de0324146895b03b60eac6308c4107720c9a033c0c924a2062c4988427029a3b0c0658921144a0bd44ad83ab223e1fd43d2810300ce21e44de40c9944a0fbc06440e38fc60fec81c40c9944a03244c680e314161084754895b2036248417a819d02760e940c584450fe23c1c7af8a25148a0fec376901f06dd038e064898d119e03a406ec0e30382051c06e40e9833a28941f580e912b60e941f980c9131a0a3449082f50fee43343f88ee71dee29142168da91ada0c9c1338265049a09646e08b611a2a33844bd81de81d303244c68a251d524b2c07488a3058e264c6bc40c9833a0324512895b074a03bc88e8a0a81df28944ad83a5027a03bc52286ed24e903be51280ef05de06441d283f9119a234439e842307c20ca48ef83a5027a0fe43f887f31c5e3c1c4ce91d91e620dac1b78187030a17d402685232126056c3c7815e81df289478d90e5148903260ce813d144a03bc51f80c9035a02fc49081a90c8a282c3f88e2f1ee247644a28a44819303bc51f819d027a28941fc8a390192248417a81a9141610ec22087f11ee248b4522443b87de28920d4c2f507d606a20d6ca2505ea02fc49040ef833a04f451283f901de248417a80cd035a38bc3f8843a8c8b28941fc843b87de10ea077c0c9017e28e2064c19d144a073c4678271137a2af4265828d07de07ac0648a0b0e6e3adc730912701dd032651288cf03060324522442b88561474522812312fd184696588cf025d182620d914e8bf3250c902455d81861572097cdf3025e04a44f740e98ef603a44c640ef8322349c7fd82bb197503a696580e901de00842098df28ba3141c39345c184561704148828f152d170656a8295151d16fe6cd80a7056d16f60cc8c41180a3a8414a8c288b7300f40d08e931ee516d614c8d228b67010c73045ab8e6e010c8a38ffa8607399418141998d0a31dc605829d1881004600881988153004405440d980220362055c0110155037600880dc82630044098459b80221d822b7c0110eb903b600880ec8173004405c456b8022232a2b1c0110c11158600888b68abb00442e8406d802201b22adc0110ac514be008852e8a33004428c454f80223d92295c01110e9147e0088a628a3700444cf4515802237aa289c011144d141e008899489e3004457a44e1802222ba267c0111d79036e00880da898b004445044ad80223d8224bc01113b51216008910688f70044821447580223332236c01124a911ae008883288d3004479b446780223b6222dc011231911660089166829700440a544518022446a0a4c0110291112e0088a90888f00447bf4431802239f2214c0110ecd109600884c4883f00447d7441780223cb2209c0111da110460088eb4881f004436f440380221a321ffc0110c210fd60088e1e87e3004441743e7802237d21efc0110b8100960088024879b00443d543bd8ff62f0c7fc8bc6876f0edc67c82951aa10ede1508299195d0a961db8ce5054a35c21dbc3b705360a846c243b799f20a7c66043b385222cba1d6d1711ac50a061408036873f24b41cf83a9075a24e21d7cb7707fe0d541a88cf087472fc448743978ad21c9a1cac53d0a863a4a1c9c0111ec237b21a7c043006e0d3663e833d982e0a5461d432b86560cf46c8834f1b790cf6195835b06823692195cbff17ce0d0c5f7415d8022057475a41c98cd600da063cff5006d008e063803680430cac010873123ce22a4011839303d21db40e4886b1d722a9a0e4c0210eda078c0f48153039220745e4432b80420c363b8923c8047008c459923d004600843b888b28043165c01040bd861a00da010c0110046008400788b311aa02f41fe83fb07ee21f444e88a9029a1cdc1f340bd804622cc19588d5017a0bb41a68393067a20f421e433d804622cc46a833d07270fa41b888a8867b0cf41a6c72d0e5e479c454433d86562a9c435852d0246049c28e88c886570e7419e889c817b0cac0f381e307260adc01188b303ce078c0f281e90342349c45483e9072a1d241a680bd006e0bd417782f710a6222c46786b50d7e47bc082826e817b079c0f180bc872b079c0f18cb11af200dc05ecff5017a233c18088528657078c0f382b70726068c0d0832b0729) (q (ReplayFast.packedGroup 6 0x14c04946e78a46160a1c7c53f0a76142c1c740638a6a14e403146c3981231a41508c608d671b0c359467f972a19fc15086e68dfb2cbc14c8b388dcf1b9c5ca4239806608e437e485d98660a543258c108d0f354c6eb829519f916ae3208e790bbe498a1dbc3b70d0d071e4fc8e0a8017003400586590322071c74c85aa8037006c0068834906720cc14d82910e72300a419cc29052a1ce4602482f90ba32c2361c6c305320a5467746c399560a846a545bd986a16f4361834c8e5f2c6414a8b148c2720cc39786130d1e20bc18248338dba1b8c4198cc71f91217639c82148b6f16bc2db485987762142397c74d0e5e1d4a42bcc7d19260a8460b485385a20ada428c5690ef2144c7d585a70b6f16dc419484b815e412415b4849880e0662422c05113c5210e0d2803d01c120fe321926283df1cc43b681ee84fb0a0413e483d8d1a3cea402c51d145d1bf635286fc888f169c22343058de60c122e8c0210ba104ce39b81328f8b08a446c45438776150a212c02d084918260a7860887cf010c1f343cd83ca1f12197c2531009021620d91cf07ea0f843a0832f07bd01e60e7808500f20ffc1e681a483d307a436983de90770ffc2c146f784521bda2b5c0c10ad51c2e135870a8a87094c425452b8a8614aa397c733099d14b61fb872f0756049c1f4852c9067133c20b874e90632d1459847e58fca2d4a3b0c7611d4d0e3e031802484fb106c1c7860904fa0f72417c5fd13c1208e24d84a116920a5459a481d87de19e647686788f2b1e5440e8ca7054234da40ec2950532336240bc817151e2a7414f8a96902f205c14d82a115c1205e57d829d15a91fde510822b15f60a5c54b47f5862619ea3f6cc49099a31123f4c7ed0fea1fa459847f5853a0a7c59947ed96ae2ce414d8b668fd30a845a747e7853633d23f2c29b166917762f185dc8fc70a9c25f85dc84ff18ec050827e8f8b028c02d80248f7700b437e47b380961f0c8eb443188620f921d0c19d074202723d7ca4d1496160a3d5cadb241d1e9656e8adf0b051e3e12f92a0872f1bd41cb478b809a2312389d1cb0e2605fa3b9c3c1072d1dc60a6883a8133126404c47678ad2318a3b0c0b708a10b9617282e68ebb0dec1e1473d8eb61cf41d1475b921e1d2e27d80668e7b019c50b91f50e5b287427a890e85cb0dec17247278d861b04707472582420092391c73717f916d632481948987130c2da8d7b0522352a2dac29f0b69130e6e18d3d052635b213ec32d0049065e0cb84211ff509b6136827c888f16bc26184468cab141c32a45dd8bba1b2238ed2b309ad1bf62e4849b0bda47e2212c5c9093e28f204ec09d12be1db4398886f03df10943a6409d8e4a1bf40f78727125202744a3872311111bf63aa871d12961bf44a784f901911bf60f78737013a1bf44a3471d813a251c1f7871d050a237238ec72d0e4e027407c8eef03b507be4a0809d128e1c9c49483fd0eaa21bc7e590cf033a1fc438e86f50a1a019c064877b1e420fa479783cf087e0bec194839b067e297c49a8ced200a2bfc0f781488e5b3b2c03347279d9e019a392c77b00cd1c8e1fe80670ef64a0a38fc05d00491c763828957051a019a382c80f00cd1bbe37786f3055f105c15787508dff3fe420646fd87de19c237cc3ef00610a363bd8f6e82bf0a340af45b9851a16e2378c28d1a251bae1468d0c82df0a340b742f3851a0bca01bd021006d02e605c80368087010c01b46df851a3e4a34bc28d158915ae2b580368d1b0a345714689851a208a036c28d00d91a166b580368ceb3d0401b46739e2200da191c323006d19c681580368cdb0a3469c466b851a34b2333c28d158502b614680ac82c30a340b04663851a4572330c28d23b5191614692c28c230a3475145f9851a3e7a2fac28d1fbd15be14692b48adb0a347474557851a3672292c28d1c99148e1469162803b0a3400e447f851a487a22dc28d200d11661469126888b0a348b6443b851a405a216c28d22c9038614680e0885715b401b442388b200da206cff1006d101e1469116880b0a3485d4403851a391a1f3d0a9006d0a0e141803687230a34830436f851a40221b5c28d13a90c9e1468f6a862b0a3471d4313851a38e215ac28d08050ace1468e32855f0f9c01b42ad8cc200da154c2b5006d07be0f78036854f0a34727428b855200da138c2af006d07de159803683eb0ab401b40c1818200da0efc2a7006d070614681f4835b0a340fb41a9862600da0cdc66d006d0656146828a830f19c401b41859bfa00da059c0b3006d03a68dd803681b715bc01b40c9813a019c7a680c8819b036c82540c9901e033449288dd01d2067409d86ed12220eac76788e91db603241f7803681d3244446e83ab24fa23a41fe80e90622048c093851d123d03a6488927d11d20ff41d5843f07de032a066c9111212203c76788dd12e623a204ec78700cf233c0338043013a03340af803701d21cdc87085fb17fa1ce42268cb081d30334074415f9a5a438477f8ac3202e190c09ec5df07bd040e18a85b281d3282c0338043006e0fb401840cd8efa019a04ec067008600dc04e8a0b07da1df4018409d80ce1024033840d148a02744c68103033a101409e86ed017e248439b819107c22ff4194921b072228fc06680e902be0dbc1cd922e82bf101409e90148207019c05f8921013a) (ReplayFast.packedGroup 6 0x3ada042c1910042068c01e80850282158455b8ffe810b06440d4856f10860a1c333843b018a1584042836a889b147c204844d2511147e26080b7017e00842c7856f0a3e068c0c092cf21b9147e0c880210a46438429a85490a76254428f45238982438489b8eab057e1c8a226c4c1033e113439b904687f3209c91e83f90e790d6e05383130a4619ea1a1c19f07c21fd21a0c34306b60d046af434397be0d0c5eb45b58ade1dcc0ed45ad824e1072095c6e90dc204ac1ef42e180a2015417085b505d115be0d485888a2b15a41e084bc8987219c21784c2839738240e5451383c6079c15b4287986a02f20ffcc7119020a84606413583fe287c27e8a108023106c39182870e6e1bd41dd860908260042004c009026a1002098cf03199604c492544f18b2e243a235c6ff1d6d10060d28f3907fd00660ca8018863342ac04941fb974a13345d141a9863206a40f981fa873303b48254337831613c218fc03f0dbd0c76343839f05320a8465941fb8ef207ea182c567096a12e42a0856c85d7238c556890483f707ec182872705d50c1623581fb1b2a0bae3c1831f03520c743bc830503b6215c18e8783063e0c140ed81a905d63a8419b819110850cde175833705721b043bc831d0f060c7c18281db099613546438c8f1656226c61343378d820c7c0d483190a250bae35b81fb063a1e0c18f830503b606a418c82ed066e32dc2b782eb083616f219bc33709aa1b043bc831d0f060c7c18281db18fa06a439784b507310cde18c831d03520c7c3c18779060a076c360833718fa0074346883d0e5e0e6425a8481109a01042a0848f07fe105c2b64399863e06a418e831910390cde42e8c7d0cca178441e872f096a12848e089b0860b07ec0c581a9029a10043bc82110b260534213831d0f06100476185ad1f1e0c640d4856f05960b0c92987790d821bd41cc83371cbe178c39083050aca132436b83df0a2a170c40f83ef1bba34746ea820316d9132672f8e9309910cde19b885a8bc7164c72f8669102916b60518779063e06a40078ff30421146e39b8522899f1bec37e82a1052a2d320fdc1fb0ef216942d485ad099e169c28d45b799e6371c1508de08ac33fec15d8d268a2720f426a805688d708440d4440185760af476141fb863a0c640fd83c303520704200846b03521de467681eb0a26165c3da831905da26fc4d0876307f62594499843c8a27165c18e8319135911ae010831d063207ec1e1877903520fb41f7831f0b6e165c44c877913f63c648708eff142e1b04208905f19d510061cd81fa873f1d9434341fb804206a418c839f0ef2191420081fb0f29118687086f0880320e436e86e3198e0c640d4839f0ef211843da831f063a1b0432c84cf1ef6165c289846b0ac236d430283ef05720b04391840087f30fec1fc898e8b573e444f9446383b61b0a230c6691dca1d4c8a8866b0f291006675846113be286c20089f688c3026c33c8b5e873f0c7418c8851073d117e0de89830ee10d961b28be288bb0d1c1a28a5a88af09a43944455883a04e409d88de889f192431e82b6883b165c46d439d86520e7443943e580a200921d9c57b00a60ffa074c00b21c102e62cb8854808f03a402383e5076614147d085790e1a19c2023c0e9076614147d081e30a1614c402380b907a21f1a023c3b3008e14147d081e3062a142c29880b707a20092074c3b3256614147d0857901d10f9695983b287c7092c20143b5816a009219bc57b0af2142428583e307ca107419b43b3807e14ec29883b3096e18c491b43b38a7614c491c84b0869b1f543c88652867b10245fe431b95462a942c1400d86da046c2b8400b80160c6c006415f896a12244268491085100360af800d00161154018803d229a114c39c833d008506ae59b82951695057e006800b08aa114c0218eb71d421ce41a6400b8016068c021877d08c200c48618832809f20c414d804e8017003402181ab03ce3a840538eb7205a115c41a815f076a002a1a7caa305362b9a15ac375216506ae39c80430356003422b8cb08357010c39c8db2809f0ecc598400d8e72003415a90c30efa32c4021400d80860ad4027800d089e10ec01086670e9a105c2f1844f03550ad60068043009e199c010877d0e9a117c20b81a312a1013e3be804f1fc63a82027c739001a0db40d1834e801b010c2ef87490e8e17d42318f8708ba1e040e1819f218616ac43f804f11060032027c01d0a12331a006c87f0086177c3a487470bea3e1c231819f08ba430c00e81a30bb646b415a800d007e1b4c0188d27009d21fe3a485f508ba430c02184630386067c7c3801d0bbe1d1c3c085ab10fe220c8d6803f1961220e39c8a8c90ff14f429d85090b82133c828864a8b571a342fc85ab10c6422c36f858f007e17042c145f58e8e1d2402185f50226067c00e831d02be1ce42d5887d0b061e1e3c38b02809f3904027478784560a5455145f58bbe010c2fa831d24c517d63a4845f0bbe010c2fa865906360b1c3c3886290fb163c2c6851084e70f34139471d897e1c7243ac19f1c3921c672f926310df1d14749486d981631e411c8c7290bb217463a486b950229941508a748abb00842ae4869896609a42584181882615a40c0486596e62d9414c8b4a8f771a943dd48638a2236ec0d7486180ce26dc27d88f081e7125407984e290bf))) (q (q (ReplayFast.packedGroup 6 0x1b3c364877d05ba17fc85c82db05a21a4445283751b860fc41ee8d3112c5017e3818425045e02fc07c806100be2d9c57e85ba823f1c0c5b38425045e0c2c05f80f915f62bf408f806100be16ee2078ce70b760ada207ce4b1f420314741411f823e42e4364411f8082079473182b7014e00940a4800d0e56492c8a583650ab2047c3648603081d10963158644864b08f41198daf19ce19b414587d31a8508be68d849f064a089c1178d730c823742192c30b084a0c9424c849d1b9619142508dd08c8b02fc8414425805a00ac322432580960c2c34f80f900e21e6c40983251ba2109456586459b96398c6734325864a19063628dda864b03e46b987b30c810c2e185862d1ba10c2e381830a84a7094c68d430b8c0e0c9418582b719ce03e42dd8b6686170a14185849f8e062d9a185c6451ba21a7c07c830b1b96109424f8d1a861719643228325017e1a7c07c8e4b093202366e88d7304360c2c04687dc893f00b43228dd1093e19641928d7304361a7c07c86c90c7e0b745d246598c8a0c946b9869f01f2194c68d82471b5e10dc6e182db0d91194e6e884252566372a324c5c71bb119161928d73043602fc07c862f080a092c8418b671a36372c025802d1bb61ae46eb91d7093a1f0a320cdd70d72376a31fc30b210e29ea31ec10718ed189e03787930f3239943ce88110fbe269c06986810616346c1fe82cd1b8516ee015869f1ba21b2425085cb147a16ea304cd1b0d16475a2bbc22506d215da302c2cf1a3516ee1688d1a839b15042c78695039914962ef85250b76178e1a092628b771d1c1b784d3034611122d6ca8d0b8216e2292c52506de1d240f38cb08a4b14941b78749196114962928643082114963a4868f1f91071e2ce819f038d0d062cb8340898b042408880628683197c320863d0cb216b47dd85110cb20ab432f86410c7a16b47dd85a70a4a178c3218db30cb20ab432f86410b5a169c29285bb0c0a06340d084c5017618fc058832d068214748e68ac08c0b1964156865f0c8218f42d68fbb0b4e14942f185bb145a4b3c05d863f01620cb432189f9034a397c546811109661cac1a0874c8bc7190c0cf85110226170447a45ad8cbe16ec32c863d0c7e19042d68841019b033405d81ae819b073406681ae8b5b16342c781cc86830a1405f87490c8210b421d8111022602c405d815f0e361c641969105090a04b48888be4865b15044208e88854f00fc2038163a3ca382203dc03f255a086c95992bd23ca1ce40f18e1d014e0a9c63a8c7318ee01ec2668025065a1e3c93381630236314a196c0f9022a2c8416b82cf06821eec61142a7807e0a9c70e80a7080e1ce48f285ad0b524ab40f185e300f600941a48361187a0cb45d745e3807e0a9c70e80a7080e1ce48f285ad0b524ab40f1829f00f600941a4836118b22ee4196c32d1bd116b663d8c91053e31322aec3150969156e2ec806d03d20f8229bcd1f17d1118e0d48d7288670efc1e0856e883f06a42df440186b606621fcc5ad123d0f9616e8c2687af00d405183e487ab04442b743a790023a7a184c309111d06d612f81b4837b164c0c5876903790b8604e819d07f20fec1f98a0e818b14dc7df4085818a021211ccbdd17b60a845df40d98dea0362108c0b508a210020ffc2110085035601a80a701aa06940c8877d03fe0aec750884883ff00d405381a50322079c20f82e10ade096c1328bc681ab1a24265877d01aa15bc15f825b04ca09a40ff90bd09aa0e9c5428a7f14e229f411c8a6483ff029c01a81e70efa068406a82bb072615bc134826504b60afc34483d508c607fc0d4851b10d64344265856d0e7a10cc4368c7486270c4c37343d59c4a16647b640d581aa0f5c541819906de03541eb81a10ab6029c7cd83d50dcd0f5e34484d31d420f5c39c8445a0ee45845328a69053629d206ac035014e06840f380d5004a142c08d85e3088a3fec7504445814e2a0c28d916081ab1a2406a874909a613540d0874513f23bcc7a140d58332111406a455b8ab629a206ac0a705c20dbc70440d381a6001406a407f80fe15722fac6e10dd20f7a2f1ce7f062516f62d381c08b5f0a7c14c8bca8b5716bc2d5444981461122148cbd305222f722c3c6af0b0d16de6b98dd10d4e375a2d5d2070b56362a2d7d207053e0a446aa45ab853234a22c4c3491899156e540829f14e9152e35586b11ae514ae4dc84f500cd148e75083db1d250f663a28582815b16042ba857b07b202b228fc11b1ff90cae1b0836319cd0a1e143832a897f00e425f412d825a484a25ec759142d115e3968066872f0eec1cb444d90f215ba1fcc9fd25b628a2143c28705262f32151c2a30fae10f21a9c2650add0d06025849f005a3df403842f38d8a099c2c4428786822f62074ce9d0a321c7c2ad40c583520d9406180b706da031428580bf004603a4226856f050e48f42b78ebf035206441b2811d23e6142c1b686d3034a008417985a70bbe189c2f2869d04220af415d8dff0b6e076c90483a307f216aa179c52b0a9e14cc2c9845711590a1e0c885af097a438429982f281d3021405b80c3032206a420492890e82068c1b2836d018a142c01890e105e629741a9835d1529031601080251d321bd4304408581d20644010808506ca0db436980c5003615bc74c923f083627742a58741097a0f7a062c0850226) (ReplayFast.packedGroup 6 0x1dfc246907e81a307e40034073811a0f54138406f82e636ba032c67b07b60d6a017c0410dbd001e0038ce70cee017c0328b6700a201bc03980d3011a4a3c13280d106a62fdc6e88dd3005e172c2f68ee90f82204c30584990936025c01d8dca81a7001c0328b6700de034c129800700ca2d9c037867700e635cc35482b7021a339c6e885cb0a260f5c01a80a300a2017c57d8afd03c23e1424c87f9106a0ffc26591f506260b4c000907f1b96052c74e83db0ad9043613580d383c21eda039cce700e635cc15b821d0c0901ce67380d11ba2088c03940d180be2bec57e80350e1501ce1618d1a80df001c0328b671b5e339c486835700422fdc08d83d680cb001c6738afb15fa01946b9806f01a20b0c0398d1b1b5e17cc06985d50ba6372c6ec890d06ae1b4c5fb882b0e56121c6f4811b008a145c25484a3070a04dc6fb917a81a7102c1b487da81a319dc6e88dd30b961542039c06f00ca35cc0038ce70586346c03982bd1a8501ce11083030f7241ec2e987151bb101be0328d73000e034415e8ce7000e0b0c68d82210056017c6a1804b022e36bc133811e8097428c3e487990c76012c039806f09e613f404540d180ca35cc673805f1ba2172c046856f0406346c1268daf06ae034a032c065000e339c33b805f05da04043548233056e0344364905b11e5034600382ed056e1814068800705da028c15b8ce7046604040158afb15fa1ecc24e810d1b96134463b851b0cf5034617682b719ce08cc3548101000e0b3c304400799ce2e940038d73056e03445b3802b0466136c35481250c3e1f743ec87bd1022168483d41259ae61aa45d280fb014e19dc57d8afd02a6045c6d781251a361ecc4eb84a1093a18d46e88dcb032a04342688824824b35cc3548ba509b603ec33b805f15f62bf40ea84e709ca47f424a857d0afe210c16683430ada0dd46e590b7024a37420eac91d218223ba0a9c6a909b603ec0248626822f0554069cbf7034631da068c0d1006a001c33b805f0d9220845d280071ae603fc33b8ce7056e034436480d323fa017c26d80551a36087431688ee81a71a7c02f868901a601546cf8d1a81a700d402f882081a300d40038d73174a19dc02f80ff09b61aa448e8dbb09ce47f40d78495101e0252003c00716ce03440ef8d43174a3a7c3ea87ef156237443e8878d006a339c02f8afb15fa376c06990b5226a32dc0a284af1609034e5d28d1b134e087c0ce40d18cee001c5b3808d174a339c1ea821b049e09a46e98d1b1ba201342e58fdc800f019400340b989b60aaa003cba5011a2d9c07e8ce700562e94024805f03aa08bc2b7821b000e136c024805f0572346c4d387c90f321e8c03780d302a6069c0ed8c76800f2e946a184db0142086c02f80b919ce00ac02481dd0f16034468d87a10f3e093400387cf1b5e045c13f890d19fe0f1472041d58092017c0ea856f045f077c6a184db0fa5075602f880f083a31dc0d18bf702aa36bc133824d1ba2288c68d411f8ade02363be8dda80bf1f340468dd71ae61aa408f82b7011a375c6b9863d174a017c117870316ce0c2c08a84db03aa0c9412a8a1f1b7647f40868a14864b047c117830b19ce1c0c5b3802b043602346eb8d7301f2346c3d980bf0219095616682551ea50c2e08f8ce7045e1c0c5b3802b043602346eb8d730c7a2e946e885cb09421ec2117c11f19ce02346eb8d730c7a2e9402f822f1ba208d426d89bb1b76139c4d9853509422d9c033810f1d6108be046822f0e062d9c6eb863d174a017c26d89bb1b7647f408689b2845f047c6738d730466127a08fcd73023e346c117822704522d9c91c8dd0845f35cc0468dd70d5208ba16ac403051508be31e8ba5011a375c4d385f31ae603e43ab8e650fb21c0c117866d1b5e0c2c63b422f96ce03e4117419d8e3636ba08fcd73023e37440ce8241093d0676046811f0b6e374431e8ba51ae6375c02f80f905aa0c942318b67024a372c18a8247041236bc03ac19d094201d2231c05f049226cc18a849b1b950c96046811f0b6e375c31e8ba500be36ec19284db13750c9624c808d0b6e37446b9805f01f2023c123820916ce36bc0ce807580ea183c1d28cc285ab02346eb8d730c7a2e9407c828b211a350a08fc24b1b1d023608f8d1b05aa19746e88d73023e346c16a8c77021e2d9c120805f05b6370c35884a1011a10dc6d7824713661574142408d9ba231dc0878b67094235cc358824103aa017c07c808d135d0b5608f88531a35047e63b8285023e17dc19282b7089e1bac05382d5065606442ad432b9bb20cac212c1a317ed0fc62ec81e8864b4af408f430b821e2d9c02f81cf03461f8404e411f8c7a2e946b980f91ba21e142f882290f96399440987d9023e0adc63b810f16ce288c25086b117ee182c183836f0c9108be6b98dd10452194c183411f98ee374408f810f16cd047e6b9863d174a1e143e58813045217c407c8a230d6212845fb90330c16339c2e3917f1bb1017e231870316ce017c6e5849d005a08bc18580f90c7a2e94192811f1bb50c965b3804905da372c24e802d0d3e374425a86c9048229ec16d82d10d221e4c6e18d43136a1e74050863f07fa033a08fc0490d3e1ae46eb84db064a29ec3cd880b0a01018612082331ba2100c673405f835210946e880410e062d9c11781e5061635cc120811f00be)) (q (ReplayFast.packedGroup 6 0x34606485810e6e1d1c399845303720692064d0f30046134c064877d019f15d4485831a81930cf401184d3108203243be874d019e39041b2878722c1033e22980cf22c20efc96740cf9c821df45e440c989a6008c2e0867b1c3902b601187b5056e17042c8873110ea3a4a046c02103dd01d663d8bb506c6302a039c37b07060d92026c05f19623a8486a804d00de1b34349807280cb068c0328be880e702bc86e405f99623a8432181e70f4d01360cd8cb11d42134c86a804d0cca196c0f3805e809b066c65890d500de0134056852280bf185c02f406f869e2c0a02fc19108cd01361c88d030a4a2f22014c0ff0f89001e7168d71043a3392001c4131b0100062cb808d18ee000c02f84f11bb61db401480011ae60bdc6ed80030ef20322000c0291bb6000c0008dd700be15bc1648dc3057e001c0d381db034e13c403a8877120643fa003c0011bae017c1658ba5057e350c05082c51a3601342b7821b000640dc06785f10f4237443c682f3000d00a600180011bae017c01481a700de35cc16482cb058a0afc6e18ba51a36350c02680a1019e1e843cf878d0f9e20647fb85a3040e0fcc278406f805206fc037821b1bb6008c0398dd10e1a03445b3823d033903466ec800300be026c8328dcb06fa247c287842480e7017c11a824104522d9c68d84d919cd00a60378ddb0002375c02f81db00e61af435c8d7300523742039c05f03b601bc00180011bae01cc278870505fa35cc16482bf1b8601d639182ea80e7008c0008dd700be1a6c288406f80be01bc0ed802300e606bc43085110c6222e2039c7791bb501be0df800300be068c5fb851d07f101860d785110e124aba014c241047e01bc5b34007821636ba001c08d000635cc28980011bae017c57d8afd01fe04045d28b6718ee028c01a82df1b86001c407819f038a3e143db864720fe157c16b869909ba137c349869b056e098c6e884b10a9617a42338978800f000c6b9808d000e0be418084fb0046285a003c0011bae000c6b980ff174a04045b38c7705be014402f800708e2009e16b82b6800f36bc0018d7318ee376c07f8ba50a2604045b3808d0002375c02f8afb15fa370c21b80070d72374411f8693199e0b7424c8d1b06d217c410087cb1026183a003c19f0c8e014422b83a30eb6137450c84d70cf61d8483684ab08ee1d0c2e84003811a000c5b380011bae0b2c07e8ba4800b203c04e40039bb631dc0018d1b000a09c40008dd7057e350c16582c9174a370c00387110655001e6738daf043e0da45fa8cff06ae24341e2882b17ed00160008dd70006346c02f856f05920d4c165821b04b609a46e18daf174a339c6e88369009a172c2f882050f96204c00284fd0c1900166e885cb1a361e246d7400380020b146eb400180be001c0028001000600a4013400380020014003805f000600a6122811e800700a40018d728053000400280070cee0f8c36440038d520004030800700be23cc1248247049608245b38daf00ea3742000c00500c2001c68d80291ae61aa4000802700e62d9c3ff80031b8610dc6d782610ca5000e0018d1b005235cc354802700c201cc5b38005000e19dc1698d430cfa1d54064803f0fc5000e0398b671a3600a40138d730d5200140308ba513ae231c31d8003024a350a039cd1b005200046b98005000e00e4202825f1ba236bc03980d3174901fe21b857680e7014433b8005000e10143648039004e35cc354805f01460c7c03f8911086e370c63b81b301ee130438e40279ae60014003867700be03fc08082f5007e2e945b38c7701460c7c028840500fe1b2439e880f038a20247c24001805235cc354800500c2001c02f83151b96009c07f8101174a2d9c0e0831f2202100c2e184cb093200046e84027800e001418a8dcb005235cc35480610cee017c47986c90bba10140d68b67004e12743d94029800a017c08f8005000e00a40398b6704ba37bc329402980e62d9c0028061000e017c07e8ba518ee02340d1856f057a2fdc12c8d43005236bc025c155009501ce002800700be01ca002c061000e09c41458d731a861aa40028ba501fe4232002c00704e235cc1458d430c761aa401f80610cee017c0028b6701a2374436485ed022e092468d830324b21f6440d87ef060e3804279860e822f454c011880f10c10346003826301a1001600382711ae60a2c6a186a900c2040483c8307000600143ee87d90f2e0c0c0388d1b094219746e8410d8b92000203fc0430072078c051831f00fe47d483f841503860e4a03fd1011f0a074403f40d3800e1e143e588130c9a116c6ec407384b6047a030c00700c2086c02f810c80c3086c0038d7300e62d9c12080611ba20a2c3394073800e00fc6b9821b0cee017c03984d91a3608a46e882d5063101ce003821b00e607cc145407381a636bc0bb821b00be001c01f92191ae601cc33b8afb15fa045c6e882291a3601541729180822f034c6d7805f000e00fc57d8afd0e15034e003803f1ae601cc10d867700be2bec57e823f047a08946e88b671a360b5426c90b522660b9c2b38145094e0e342a64073800e01cc5b3821b00be034c6b9810d823e09c2069c21b048207e46e84073800e086c0398d730146078c1eb80d301a23742069c05f043600e48a9813f00a2025c2b38afb15fa08fc1148daf1a360b640b99181205e) (ReplayFast.packedGroup 6 0x239c4b983cf20021072072cfcb11cd01162cb88fe803f007c2cb88ff025a165c1328157120d007e00f92510296007c02280e5123d0116010804481cb099420e812d0b2e14b4483401f8296165c13c80e5123e007c0d6c1c7045903968378fc31cc6076c07281ac803f1a7c13c814b025a165c132850d11e20ea417e801f077610741fc852d08860c44470401f8dea06b40a28569072e39541608d9505d6007c1d782c9058e218a175d239149205fa160c56915a60eb45688af32472292470b830e845b165c033414b80420bac20e814510b215a41dd87130e0a4944132859711e20ea42cb826504f223c417e890707d2052c6da8d630e1a0b0411642eb8b2e241c372891f025a14b4132412d8b2e248a022d06f0a3a04b4022833685cb020c02e42e3891a0172170c55f00b90b7e69f849d09362d1c6a084050d7e0a8a155c55f09610a8e08882b6852306a48cd400b8016436213fc00b089904d6005813484f3002c1754265801613c212cc00b08ad0956005875c84a7002c39e4161801605820fec00b03f9093e0058978849b002c3ba424980161062122c00b155508be00589ac8443002c443420f801615ba0edc00b03b5082600589aa840f002c50b4203801628720f7c00b135d04860f48120832f13540d492b3032e0644092405f8d7e017a0cbd2b3032e13540d482b7039f029c28d419780161354268804113f2065c29d850b0a0a07ac40b87f7039e079c053841f0ade00947db808320a5073e0cb81cf03d714140238e48839f135440b811310d5065e26a84d10b064acc0d48a9e80eb01d40cb8c1506c22eaa0cbc35f06ba2eea03dce1d033201ec8d7404f809e060e25a805c829b002c261414188221d3209dcc8f0936321a091c09100b903c67dd805c81d7075c407841c81c70eac7c0405d8b2e017206ed2cb01e237cc075841280f30dbc0cc405d8016284c02e8a01039e048c4c28a3303221cec21089492036245407781970e460bd4194807913ce05347a4923f108a0af41d883ef169d01e61fd83a50276038a02ec8bd03de22f402e891500f203744c240798016284c0a0800b1426017448a88bd030601e44f3405d8016284c0f583e9040626140c183cf13ce0ca44b6805c840707ac45e812e80bb002c0f583bb028a1bd450983e90ad203e41fb89b105f60ea4577843d15e215343f890cf130a4b2c0df876700ba1b5470141eb8016284c4a483f70406261496d81eb13cd080e0058973142507ae005894901f2284c43c842701360ec41f48b60828325cc4a441238282048c4a4414194660ff445e8203122a02fc0e38285028228ac03383ef07360f0417b8651136207ac1514203840622f4008840d073a279a101c3fd117a0bd41f784410fe23dc4101420581820ed2101c01113cd048e51981390246279c1d286ed10e63b6c19483ef0819048e51980cb07fa0eac1f7843f0622048c093880483df07bc51941cf917a07ba03cc1cf00f2380a097c12f2595080629f8817057a3c5a0ffc0a5014e011c3fb41e18d7e06e20efcb4f093a35ba0eec0071a1208d464e41d58dae1b445f4404f9a4a1284027873e83a31bac15b41c78ef2069a0e1c3751d0e08620d9c1b305c506e66e7849d16d906b600581db16fd069e01081a90c25062e0c58518833b0ffc392419b801612f2042c71b0109065600583c28303409c2aa414b87d20ea46d4410383c6079c056408593861c5430c84170e99010e02680f280171df404280430302002a021c5fb0205002e08181910086114c658806f21aa068c079800b0a462f22079c19501e6052c67640f381e6457a0cacd7901e63632042c77d02063f84081804308124a243be8181034602120c0c1810b65064e32589f4830348c4204810282a7112c283877282970a74000410380861df4335877d020602b400581fe8207040c3be8043105e1df43358042824b0adc40b8a9f0801045e08b800117a20a4c5ed411f9a6a0a4c6b141178b5e0a42085c5bd0dd503ce14f827881a7142c0c98870819f033c6a7829519ed033e1508299195902b605f801f803e008401180ad01a61d3c77184d3016e030c06781c71082009407986f908ad034e2cb8737015a007c011803107de0fb44fd40ad804602b43a280d3151a1704269867b1b65034e06980ad0e8a1d24337865f003e008c26984d50b2e41bc179856f004210cc1dc8507021600f409b811b15422102085cbe92436042c75b8332821719ec2c985b481a7008c05687490e8a0db42d680ad0e920db42b8811b003e008c2b7802109aa00f405b81a320de060409b40ad803e008c15b80ad076e0bcc08587511c12034a085c023015a1c341db40ad856e06a415b801f015a0084011810b022e130407a8f5509ae0b2402084ea822f0adc08b86a50d560c7400082c907de246c3964117856e15bc382811f022e1acc43c82e0822f0adc16388f900cd042e15b8023003e02b40859217022e1c1405682b70046007c90b856f0042027408f89790d660b1c164842f0cfe0c7410784db0ec2287c502896b1311047e39b8bfd1c12106c38883a10f29045e15b86a50d560c7400082c907de1acc27884f50e46167a085c023003e042c38286ab00020fbc40783a28217165c0ed8c3481a3124c4b440c989a6071a00fc023003e008c06487370e8a1a5c06480d10e6e1d1c069c7331575)))) (q (q (ReplayFast.packedGroup 6 0x2b542b2819f01d600442e780611d92028c26a801e80e709dc05481a30176053c325807315ae2b5465d812101d604ac074903b09aa04b2095c56501d503a605480eb033e397c0f280e9092212dc2a685e10a0d03a630180bb015203ac0a7819f1cbe07940d19181025605447a484270146018406284d5008212242f080e903d245a20a8c01103b6449484585ce825707940d1817f06ea0d2c2b541218c9602ec0a78cbb0152068c5ed832f06ae358a039c0a904ee048405d80551e7605940df8175006a44cc0d1819f0c96004407f815100e6135401180b7106e0a3c07b8b8e80e7015479d880f006a44cc0a7864b025612c42468e1b0a22422c35a807305cd04ae02a81e509022bac8c08e5f025645a20a8d09b14ad04860f280a90346067c05d801101d6040427f8061149e2944051805b09aa010442684890bc2397c0128549091e04848b4412d891204163a4916881d706c403040a98176053c0088c410152040459040d982320812054c0bb029e310453a80110152036407f8b8481b31afc01a815122a502a63258c0b0176053c620801118ea04e406c8499015207940f38221183e30bc180882c81b302ec06c80e500b902a605d80d918e6192c6058c750b96053c6208139093202a401181ed0f82204c84c8c790d6a02ec7128860815300d40a78193014e211c06a80a9025211b206ccc75006a192c605814f1882004426a81b115d6211c24c8c2f105220b407f8c1f170a07940989152817700ac05f828502be043c0c981e70176066406c802b050a057c087817b01760664620813910520414072805d1d7604b407581ee81770a1405d92ac8327064c6d9415f805605ec142815f034e36cc15b8a8d0b82067c72f8021035d069e18a806082bf00ac0bd82850176057c95681a682bf079c32181af00c2057c0d841af817e068c030884d0362122424785f522d1069e14280bf0332068c030851d229616fa0bdc285080605ec0c0c285080602fc0c0818f8e1a16fa0c0c6bf0bae20fa0bdcdb3056e2a342e0819f0d7e175c43841798d5e1a8c6ba416b9a7e201c5cd41538c96095c38d815302d62d3c11b8cba82d708f41188b3282a72d7466982331ac5052e3258c0b047608dc63a871b18c100ae0898109170a044459080bf050a06a4015887b1816054c0008ca1057e0ae463c8c1f0c6e1a8c319402b850a044c0888b2102122e1402480f900c231d418a814b094230d46058001057e08ec015818118f1056e14e8157893a338a0a9c3410c21001e00381dd1a3105462eb91010ace426c0a88021027e0f5a0a7c20f03ed052e2f084d5028f178c142414181a6060a09ccc0b046a31d2096c179020a043c1428ebb05de2af4075cb850d6a43a463c84db13710396639849b18e9038e6b8849b1add03660d88aeb00fa10a2069c1e10e7d02160d2818f007e06442034079817e01ec1424061896a1cfc02e401f856e212c1ec401180c2007c008880f03220694069808500f2008c2358e09030e07d444b851f1a4d021603080111c49018600f80790e6e051c03c801f0022036470481f70d0a3bfc011826501c60394042854500c2429a072c01f00f2036434280230aca06ba042c079003e00441b88191034a036470481f51a4e046c1028737055a008c0719299092a061c28382a900a615340a18f4320de3e5c4268695010a0ef2071c079003e0364704819103ea486c69340d980f2007c206801f032200440d28ff901a7007c39b814700f3007c0c88011034a00f439b80d300f2083c2b0811b1ff2106c23a814f247d01e600f819101a600440d2852500f1034e00f80111c120d040c881a50e6e0dc406980d90b7214f428492cf08961dca06cc01f1c12004477f877901a61cdc0c881a508fe0d0401e83710a8241dc2b080d90236116405680b709aa0af4012906f04163d0a069c01f0e6e064400881a508fe083c2d6884309a61112008c01f04ca038c0728e091dfe1de42cb87370322034c21d8011084249cc22f80f50a21004600f80e51dfe1de4704826501c610ec39c859706e2076c008836b02d5034e0d1801f01ca3824290891f0682122477f877904ca038c39b83710322134c06180b70cde034c07583ef0b622bdc23340d38b26034c2cd40eb803e0394704866f0346148448f834109123bfc3bc826501c6165c1b881db0e0a054c1f782f7041e4422072c26501c6479400f80e521c21c343bc86dd04ca038c2cb819101d61584096836b015a0aec15e82bf08be076c38283ef1ba504b613280e30b2e007c1b8827f0022076a075c26501c6007c07290e10ef2068c388870d06e20adc1448411041a058411c82a50dca0fbc1fc854b0e090396371801f04ca038c39b81910e921ce40d3834124c6039486a806f1d25039600f81910ac20994071820f0e92069c39c86e30dba165c39b837124c60504056851505760af422f81da81c7008c00f80e5061a0714075877b051a3bfc48f86db025a23ac48c81390b0a038a096c01f0e6e051c075801f051a247c2a9877b1dfe1b6c0e2880f004611541d583f91f02056c2c287a911fa3dc447240e5803e03bc473801f03a6032c2068923073a23fa046c1a521fa05ec1ff4045a3ca1d4200fc08d0b2e241c0968597003e011420e92db11fd011600f8021025a165c09780e50089007e37a812d003e165c13283e910f2) (q (ReplayFast.packedGroup 6 0x172038cc4f0d62323a034c341056d019624e8cbf053e32fc14d8cf6809b0134250849b166a0a845b7404d80960a8467a8cfb166e201c5c9404b96e612746f140498942126c5b78299169100f615f8c34805b126c02e402b8dca3822003cc411642090463a4005800e0014015887b00c100ae003802b057e012435d803d099e0014000802d093a01746508113041e18a4003802b057e1aec056803d003a17dc20b8751008f1c343a7403d8bae011a016cce3052e34fa015c00500c200b405381e7000e00ac107826700962ccc5ae835706b20cfc5898b6b16b600f42ec8ff9105606840a480aa8097001c015802d000a06a41078251057a004402680010c86175c93184cb01fa2e3c0258ba6809b193c07e8b8f174e07ec025cba308ca2e62018c5d7009500b6016800500c2175c018804b815a178a016c02d073e000414b8007000a133c69f84cd02d60b0c2328614805b33a40028ce3005a001c59980011122201c3fe8b8f1cca0424161820f0c2a086c8514049800a0182016c00519c62ccc0038061005a32a424e8049171e0424161820f0436099c6058cd30346012a024c049014203f405c80110f42044c3cb80710436052c6764047815a17e2018c005000e1b0403040058056011c003804100ca06a426892b300fe00c402e804d0042001405b81a3033e27e405682b905760af41c781bd0cf6076c2a2843302fd0016010858d000a029c15c82bd071e19ea002c011099e01a427e8004806300c4026c1cf009a0192018c03100ff001c015801100fe0af459080fd170901fe0238ca08063011c015806509a24acc010807f000e00c402080b7033e02b415c82bb057a0e3c0de81db11620c1203fd2b300ca134400380410056083c023858d1c4a01fc0ff867b0a161fdc10081e7004901fe0158065000e00c423b820f1c4a008403f861d082d01fe2ca8e91082d0196959804100561b7c0708011008e133c07e867e8057001c18b802a80972f14654804b1939018e012806308f1013695980ac808f13542f080070352178a003c04700ca13542f085e3036212242ac850500421ce402686bf000e1d143a4884d07a21504052848480db12dc02e4065808e019403680790bae018203cc0bf028d01b602380d324220172032c061008e175c00880650062011c03c810115ae2b540368c4080f3011c5278a51164201b60cf887080cb004402386bf1af204045b64047808e00442e7800100ca205c54f87e9056e049408082d7197605e46ba82cf0c6e07c4684808b09de11940b78d6e80cb4acc0324047808e02fc0718e4b00cb4af40304047817e019401880bb1d7607347b1851300ca00c4516806d013a02c405d807f008e01e40d180a301d2146c06b40e9800203ac08b8155023d028e959826100c101fe40b82b71096146c33d819880db000401880bb0c62161a032c065032e01b40dc804301d20172036c065032e018405d900f0145019603f80650d961b2431780ba80cb041415b80a7153e205c03f8513089e1bac16b811523921a3c057806500c2188403685da80cb064403285e508cd041603f92b301d103ae5a78293168d03a6030900f080501fe02e80e31c9601fc0dc40e380ba1fa407184a121060a9203dc0bf00f5038e3f4800102b6077a051c05d0002077c14e80a3257a2cca051c00100ba077c14e92bd02ad01fe34f805d0176086c07c800100c21ae40ef829d05260b7c051849d1b9a338c31b866d049636ac68b807f13ae36fc1698ba281470a7410d8b330496028c0838b20818b146c3a840a98526171437b40a3967e2da42398b108027004c590409b97020d245c44013963a0d2459440078ef602a400386bf0026175c0cf80bb029e004404d8ad510e2008c430858b02a612bc25381048137001c35f80bb0499004e05d814f0022164c2c68ad703b61c1417f812a800f02ec0a7864b0022001c009858d15322b5c57c8abf046a07d400fc2f5045d004e00380a9033e02ec0a78013003e026c051802302c22b5443740a3829e192c4238d211a8232a411a88608137007c00980bb029e054c03084d510c1007e05481a30176053c00883210b2a007c07585cf018a44940398448803f203c79d809b09220aac8cf801e8027004c35a8007015202ec0a7864b002203ac0a085cf09aa010442686df090214d42a4848d092207d48458ca901d206ca009c0a90176068c325801302e61d241b640738a76141424484b0802700d40098ff2800f02a405d80a3000e05d42b2809a800f028c05d814f00e609dc0039101232a028c05d80070136203c0d8805d029e09340714105806a04843a48745004246b40c386ee800f02a40d18007091a467c258801f89aa1d2480e40078176053c3258073000e041409580a3006a09dc008801f09aa008c25885c10a8e14ac407885e803f02ec0a7864b00e6001c082812b014609dc054819f025a203c79d801309220aac240801e825b02ec288412b802216342c7852a820b126403980bb029e192c34f810515322b5c57c882d155d041605180350152068c0cf864b0176041425888370a8e14ec24784c910be397c0ea8173004204f41b64105814602a40d184d5020a2baa090c5cd10bd028e13b80a9033e02ec0a7864b002203ac090812b09fe018425c8ec9014613542408541003d048605d80a901d6053c325827715ae) (ReplayFast.packedGroup 6 0x14142402b802a14da00dc37906ed00667c684a500762bac83286e50032006c03e8021000a02d424b401b8042001400d8423039221f474180b50291006e2ac8ef9004200140e48187055a0654047808310fa036432a4019800a061c2ac82ad0031002e83280050bd23e84725855900160ab40da80198dca1742005cfa10dca392c2f48fa103d6078c0028751225a15cc20b81a30de615640f180530421001601580050032002c01a8513003600bc01685bf102e0adc0c787430e1e1b7438887010dc61a24053805307660c4c223856d0a9e083402b809708f60572016c00b16ea00642898005080a47943a88e09039e00b41cb812f029900b600c800b23ca1d440e78e09000a00d400d802d256620d4193883d20de3a6c12f82b3200a0a1a016c00b23ca1d440f980050016006401881a30a26006c015877b005a058c01a80b7095a1ccc3a1825f006a144c01e8095002a0ce4143403d81063a6c159819c8063002c024402d807a00b2017c00b00322a7c0058573008900b60ed89f480570064015800b800a006c00c800b03ce211c75086430cd219bc2698191005a1014017803108ce43742fe85f714aa2b5417483d314d22b3c0d1845c806316342c78ad707de0962017c005005a006c0058ea1108e134c33786690c86079c00882f5005e16348488252805f006c0b081910c36119a016c0050036002c0538ea10322211c28d839509a627e426a866f0cd2190c0f38011005a0bd40b0802f08ce43740688073026900be2a0858f096204d2016c0050036002c0538ea10322211c269851b13f2135400c87ab0f4a00bc86e8541096200b2017c073005e0172005c005001612fc056402f8af615e456c849b0f49002e00d8005006a20d400c8047097e0016005877b0009002e021801901e6010c00c8697000a002c39b874d0bbe03242f140058086002c00c8005196219ac079806f21aa1cdc3a685df06ce178a002c0430016001400d801900621cdc020804b009a132c081866f09aa134c017804f00be42441f7825280bf119c43885fd0bee186c0b08a8f0f5e1eac554846515c9013e0c88030809b178c2eb85e1005d012e00585a70cbe178a020c04300322a7c40b80310e6e006c45881910ada00ba018c043003200c439a874503a100c6021800b0032049475080310086006c00c8ea1151a02b42e091ad0082013a021c0430e72479400c85ab000a0d8408b81a31c39010e053851b0e720112005c01900161de4015c74f0e6a1cdc37582148017165c00283ef0e7219a400d801900861afc008800b033612d482b8488803700ac39c801b005600642eb805f00f1006e015801b021e012c0d884d5091201042f0884d09021504246848f0042156420b80a520524124420404b8036043c01580190e7200be25a805d000a00bc025849d16aa0a6c59b404b8fce35fa017c4b500ba126c25087e5000900ae025802b0036043c058801900ba013495982a7005d01363f484a10549012e015805d0036006408780bf000a420c95e80650fd100ae0158019257a0adc0798631030100ae00d8019021e02fc25a92b30b7e0494015914a8037006400d807a809300644fa4047951a170405287451961006e05880470cc63adc28d8341017e071c93185e10bae1ce400c8445015e006c02e80e50092126c622829b181d0126608829b188d011e39c80191b6500f60ed80d4803b0ce45f4401b81ce022200cc5970036017400c801109fa06a40334019803606a405f801d085a00f4321804701620afc28d801905720aec75b8e53023611a406684c51e95011e0888005017e06a400d805d03ae019c27b83ef040d00f601e801d0036017402385d70bc2044400280490096127467a82951a99012e0d580048093208c0024047803a06a403c403d862e0e4400ec0bf0036017400e803d1c96155c088802e807b01741518005099e127425083b72106033a017c00500922194025849d0532353200ec01d0162146c3a885e7062e070200ec0bf003601740888109014e0afc002851b0ea2492c026851b008d006e00e803d013a006c2b284b08037006c00e802f015a079c061820f007a027425a808307fe018c05b851b0a82123c74984470822031204ec631041d018e298853b10d100f600d801d005e02b40f380c3016e083c26a803d0a160804012403d8036007401780ad032e0af415d82b9016e135423080c509a20afc8fa851b03ce083c38680b70186062c196803d0a66163425c82590e2202440ed90ac807b030c05b88411076020c031402fa566027200ec0bf0037006c00881a9022200741a0802e803b006c00881110142001408481131d7606a400e803d1b75028643d92b3096900be93186111e65007600e83ef00ce13b4103401d87de080a00dc0f90352006c2cb8510803703e400d801d014603e4050848d035202ac36f802f05960b1c07a80350d421c8c3598f1f049d006e0d4801b041d007605180f90352083c00d801c811312346dd85f90aca467a00dc42d091a006c2f185d70bc212d404483d7098e20d200ec4fb01f20284246801b003a02ac01783d705960b1c00291a504a61c8c1f58a0281571fdc2c780f909c619fc2be80fd235a00d426740a3857a0afc6dd40a1891a163c107809d04b6097420785391d910276107825b04ba12d2045cc05162a03ec5bc407f8ace))) (q (q (ReplayFast.packedGroup 6 0x1c007821b0bfa0b648e280b900d20dd401bc3f117850066109800505a20b340fa82cf006a10ac003821b0d961c34006837517d205b404c804d009e02ba008cac70021003e0028281001e086c5bf400f8436001c16785fd001e00641ba8219002a3a6419d803703ea1d4201bc2f10021006600382cd0bfa079400c8e5307ea175c0cc82808033003c166821b059e3a840cc802d01160ac411980371645003e10d80a7000e0b3c2fe81e5216a015415a82d1006a0ffc0128003001e026402584e8800f086c0408019000e244c09c808525a2079402a806d056e066401a82cd014e02c4012850b013e0dd414082450159027e15b8199007101b600c8007010a4b444898081043601b40c9809f046a299c53280ad806a01540f2802d040a0ffc049816d1b0205dc0b383752301027e003821b0326244c00c808525a201540f28139010230cc04f80b901620f24102809d02363ada04fc37b05b642cc64582d90bd618ec3548b87101a3a7a042c229043a3042036c00503e900e61408037813a0f1c059400780da00e401b80190102086c145800680db086c3308085032500e60408019006e01b444080ad0072027c1a48c56813f08a41a48c1a806f0064040821b013e01b44408037015b30941148c8c813f0dd404f907c806f086c0408e63003200fc73785a5006e027c036c06d04822fb204fc5a90b4a070a036cc21044e2c9a01bc6db0032020410d8037056a2cec1b08039983e08a463a4037823643b454340198102086c62380371e2630641118c05110200e462685c700324a847318e711892027c614806d0c720f1413d87d50f221fb432b409f989a31041408ab906c22eba00cc081188e00dc7898c1904463014440801880db310404e87eb07920dcc621403794d229ac040821b013e00dc1ba8e1b1cc606542a18569125e01b201bc037175e31041a38c3c813f00dc5d7847d188100de040821b006e244c0b681950436020401b8c0518820dd496240379882198404f837506f630f462180370159027e8ba85a51cc6386c8598195125e05c403640818102311c61f8243013e2c6a040c21b246a192c040409fa46a086c04f808125420aa204fd2350072086c6208c3f227e0d546264081843602dc061823f04521ab460e809f01760b7416d82d1170610d40408c2c813f48d410d80c3047e12ec01c8229183a01545388a73016e1ab42e280bd053e024c037807f018a16942d885ff0c0631ac0a2813f0c6e085c141809f185a0d3484e40c58436030c11f9235097608a460e80550072024c037807f043205140be85130119030e05e80b7246a319c11e8225164e308402a803901860864062809300de051403f817d23960d5464640c580720a7c05d82db05a231fc05c8c3307920e2c1c4808904fa0272061c5ff017502fe09f8204816f31a411f8c88800f01ac05c8193016e027420d83e703ca001c02a8035086215e42a18254817709b405d4007800e244c01f913f0026090462b8349191901ae05c8193016e027420d83e7216a1fec0358a4702b101ae05f806b05fe017c11640bf832600b205bc0b9078a02dc1bd87fa817b318411f8c74816f02e416c80b7013a02f45c283cb16f902f605b80b903260f9c04e903f017a4b7411e8241017e30cc1158159185902fe1e58c6114ea056463a40bd813a42d405e91eb18e902f611a90b505b6064c04e80bd07960e9c63c40bd980630dc32586a701771b2411640b78172064c04e903f18560b6405b8b808173122c1ee809c816f02dc58e8055216a42e462b83a718b502de5378a6d047a0904628815918ad02ce16781e501660154007c035001e3a8405380250332000c049802c81672e0461e8b1d01f6003c7508199005902c663f8c0d046a310a057c38106ea0dec1bf868314f202bc3bf857b14ea29b41f080ac815f432453b8a6f015b0f1c04ec597013902ae033800b00b902a6027854c814b0b84758408d825205a42098205014e023470e40a385c63eb2050c1a90459027604b81c7005e1d2c5014097800a00b204ac05d22060192037c0f900dd024e07c8092812303e407b408f81f2076a046c0f9041d004608a801080af015c008408981660042043c6ad0151000e0c68002810708ec3bb408185260c22007c10b05150026007800880fb0014063407b800a03ba03cc005016901ce00281c880df126404b405d89720172033c4b100b90196259805c80c718bc02e405f8c56017202bc08f00b9014e30c805c809f129c02e404d895e0172025c62500b90126255805c808f020402e4045810e0172021c55900b90106248805c807b159402e403b800a036a018c005019500be0028022805b0a14008402b8c62017200ec005055d006e2c38000803330f42c48c408017002c00c8fa11c96024438b4019801600ec002852701020064094802107690066005803b0a4e00640b981670042023200cc01922960db200ccfc30017006401d802b1cd6179424184a5095647340058751003604dc08c86831c121bd438485028037006401d802b1cd6179424184a5095600840058005016a00740418025000a1d442b985791c1216a45f4811d066a1a0c00d838b017a061200ec019007600ac73585e5005a38242d4800b1e9e005400e402b8dca00b400c800b0ea238240178e4500563e2a017c0190346072c0058aec805b) (ReplayFast.packedGroup 6 0x3c2000c1ad09fa00f40d6802f09f613f40528207060200840008a370006005c53a8009129a154c29481270a5a261c3118a3b036e27a2004c1ad005e13ec103830109fa004417180dd130e3b7c0c48a3b0f5a336c4f44003835a00bc27d84fd014a004417180210002000c4a6802f00f202ac00c8387025200340324003805e06b427d84fd014a0044001801f130d000e0d6802f09f613f4052820707560c040008a370bde26743f9800f003609242214001805e06b427e84fb0b32010c0088013040e00241088131002a25341d5800100060e6200bc69f002d004e34f801280231a7c0084023878a1dc200fd03d0139006e018809c80333adc04e4007800e023a00bc74b07d2081a009c74b11810046116874b21b50036022800c801f074c04e400d808e0092005c07b0139001e0a180be8007081c17686771ef21a6c01c89868003030401180a50006001c00080170031001e001800d014a008c003822d0e962304103800f0602097c602884f00163112000c0210006018c00680a50182001c007820507fe097c008807d00e60694009800102364b1a008c25f040a006c06f8074801f008c06080a5001a000c00c80b50022007c0318183001e14d41718211012212244d18076801f060c007884d048e009c05d401f80460304052800d0006006405a822d0e9613d41038a3506020b8c00f8183188e21343558c48803f0ffc0038261180a213c0d28c4508a2440a00cc01500820b94008805b001e018c11684f50e9603b451a400f80ba060c13780431f41000e0528023000e26dc0038023014a222c00680c109de26e4171800307fe00f41088095012605b40d24003814a001c27789b90e96008c001800d0182003c38d801f00a2028a006c00d005600340528023000e26dc02f874a801b0064014802d004200f41028183004608448a58fa1001900b606080930042023403f8037040900a600c800300460304020801f001600f4033401f808200546238a6b0022060c58d83cd00b2213460c840f1892020c60240198182006400a82e504e6004200cc0190d8e008c00f8fa10086084200fc0190552029401181830246007c116874b1ad2081c1d5894c803f1de400740198d8e029413a82e5040a00646088c050d6208b4006801b002601f200dc023009208448a5401981821b1c13a82e507fe081400c81a518c2046c4ac4019834a0d441a2811b18a1003e2ce801b189e00140018097020203fc5958b8b006a008c00f8c8f00e2003c11681f505520c8c3668c3b182e006441683e4803f313c0808b2b000e098c1359065182e31bc64381ed0baa00cc3df8803003e11bc031874a803f13e4103401b803e00a40d4822d003600b2014c0a1000a0bb42ce84f509f600bc4608207146a007c3af8c930cee1aac6478271016a030460b802905960b14134852f184e26dc4c3821f0d3600e64f58a3a80532cac07e82cb1715007e00281f680371d7c15f89908033076409d4013800a07d4007800300ae00bc3bc822d060200f403382e30335000660580010ede31ca007c0710d9e08b2001c005000e008c0018597136d000e01684f9000e025c00780230006004c11680a5136e13bc02f82911371004e0038097014a004a001c007012e0294001822d00270c041174003801e07d4001807c801f025c00380a5003d000e003864b0006003c0008c690872004c052822e8027004c016802309f20822009c64b08060c5462e400f800e003c009802d08060c5414f80e480271abc27c822d00260bd40118783136d004e2cb822e801f000c003800f002602940fc8c67087208ba009c1f918e9003e003864b0c0e1ab405d800f002600b40c9831505a20a7c6398c1f099a0432009c0070c96181c05d80030026064c168829f05ae0bd460f80291709004e1458c2f185a10e408080ff045e2c6400d8b7c801f001c32586070176000c1498013005a003c00c8c1d0872040407f822f162e2dec00dc80f0f6d006605a802d007e0b7400880551602024c3e3812924cd003e60f80ff05ba2e12001c03f00064ab4737828b0b52003a009c639010d003e71581a51c5637a4099916a800700fc89f864b00060004648834918b1000e01f913f001e0a7c05a802d03c6040407f80130006026a007c1f9000e192c01f81e314ee29d463a801b1cc64ab4072806118e600b405a80ad099a03fc001810d16f5000e1eb87b700a2000a003c007043600640c986730436192c00780070e36013a007c039001e01ac60e40198032001c02680690e3601ae01c8ef5181101a600c804f801e32e2026c019001e32e400380190072003c38d8c1c8073003c01c8c190462300201cc225043e301201bc13f02f90066003821b05a9003e003800f043607e2007c0070bfa079410d800f14d629a46028037187e08dc58d90b500aa00640c982b700d2175c01a83df09c200e4027808900de0134054404f804a09f4198903f013900e601a81450292024c0444019801e001c6028037187e08dc58d90b5000a0b4462581f500322c3c1164037801e310400385fd0436229401b82cf000a0b3462181bb00720dd416882190cea005430081fd06761daa01bc00f14d229ac003803706ea056201bc007001e29a453580b906f60562007c007001e013c00890b5006e0dd41bd80b8806f001c2fe800f043601a401b806a809f)) (q (ReplayFast.packedGroup 1 0x44009858f05c6002405580030e1a1c1c029804b003a142436c854d000e008c00540038006270c36e8053007500260d684fd0079000e73c874d0ac6) (ReplayFast.packedGroup 0 0x4b80050b2e06b4017800109fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25769 : (runProg 6 (evenMask 217) (s25769,get4 s25769 0) p25769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h40 h48 h64 h70 h78 h87 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u23 := (R u87 Z1148 87)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z958 u23 23),(R Z5720 u48 48),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1585,(R Z7293 u16 16),Z1585,Z1585⟩,(R u113 Z2616 113)⟩,⟨⟨Z176,Z4252,Z176,Z176⟩,⟨(R u87 Z1070 87),(R Z6278 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1778,(R Z7373 u16 16),Z1778,Z1778⟩,(R Z2811 u23 23)⟩,⟨⟨(R u40 Z372 40),Z4845,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1221,(R (R Z6597 u64 64) u94 94),Z1221,Z1221⟩,⟨(R (R u40 Z2074 40) u48 48),(R Z7485 u64 64),(R (R u40 Z2074 40) u48 48),(R (R u40 Z2074 40) u48 48)⟩,(R u124 Z3079 124)⟩,⟨⟨Z616,Z5273,Z616,Z616⟩,⟨Z1395,(R Z7057 u16 16),Z1395,Z1395⟩,⟨(R u109 Z2327 109),Z7669,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z5773,Z992,Z992⟩,⟨(R u87 Z1612 87),(R Z7315 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2666⟩,⟨⟨(R u1 Z206 1),Z4498,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1113,Z6344,Z1113,Z1113⟩,⟨(R u40 Z1856 40),(R Z7410 u64 64),(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2841⟩,⟨⟨Z455,(R Z4894 u48 48),Z455,Z455⟩,⟨Z1238,(R (R Z6770 u16 16) u94 94),Z1238,Z1238⟩,⟨(R Z2206 u110 110),(R Z7569 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5358 u48 48),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u26 Z1416 26),(R Z7109 u94 94),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u49 Z2491 49),(R (R Z7704 u64 64) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3882,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1008,(R Z5853 u48 48),Z1008,Z1008⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7334 u16 16) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4630 u48 48),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1179 87),Z6422,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1918 109),Z7429,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2879⟩,⟨⟨(R u107 Z545 107),Z5008,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1310 26),Z6801,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2235 107),(R Z7600 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 Z805 78),(R Z5449 u48 48),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u124 Z1459 124),Z7191,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2521 113),(R Z7771 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z6196,Z1030,Z1030⟩,⟨(R Z1675 u94 94),(R (R Z7353 u16 16) u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u126 Z2769 126)⟩,⟨⟨Z333,Z4773,Z333,Z333⟩,⟨(R u87 Z1195 87),Z6478,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2043 u104 104),(R Z7453 u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z591 u16 16),Z5193,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1326 26),(R Z6848 u94 94),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7642 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3239⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5667 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1515 u94 94),(R Z7237 u64 64),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2554 113),(R Z7814 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z967 87),(R Z5738 u48 48),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1600 87),(R Z7297 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2650 u60 60)⟩,⟨⟨Z183,Z4280,Z183,Z183⟩,⟨(R u87 Z1083 87),Z6296,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1782,(R Z7388 u16 16),Z1782,Z1782⟩,(R u87 Z2817 87)⟩,⟨⟨(R u70 Z382 70),Z4855,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1225 u23 23),(R Z6652 u64 64),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7503 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u45 Z634 45),Z5294,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1400,(R Z7066 u16 16),Z1400,Z1400⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7682,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z996,Z5785,Z996,Z996⟩,⟨(R u87 Z1616 87),(R Z7320 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,Z2670⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4534 u48 48),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1127 70),Z6354,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1877,(R Z7414 u94 94),Z1877,Z1877⟩,(R u40 Z2850 40)⟩,⟨⟨(R u78 Z486 78),Z4933,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1254,(R Z6777 u16 16),Z1254,Z1254⟩,⟨(R u43 Z2218 43),Z7576,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z747 u16 16),Z5373,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1424 26),(R (R Z7144 u64 64) u94 94),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2508 113),(R Z7733 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3976,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z5978,Z1018,Z1018⟩,⟨Z1657,(R Z7339 u16 16),Z1657,Z1657⟩,(R u113 Z2720 113)⟩,⟨⟨(R u70 Z296 70),(R Z4674 u48 48),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u87 Z1183 87),Z6442,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1939,(R Z7435 u94 94),Z1939,Z1939⟩,(R Z2889 u104 104)⟩,⟨⟨(R u107 Z554 107),(R Z5024 u48 48),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1314 26),Z6811,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2239 107),(R (R Z7604 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3195 126)⟩,⟨⟨Z809,(R Z5476 u48 48),Z809,Z809⟩,⟨Z1468,(R Z7201 u64 64),Z1468,Z1468⟩,⟨(R u49 Z2525 49),(R Z7777 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨Z1034,(R Z6246 u16 16),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7358 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u126 Z2774 126)⟩,⟨⟨(R u87 Z340 87),Z4780,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1199 87),(R Z6492 u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2048,(R Z7458 u94 94),Z2048,Z2048⟩,(R u126 Z2989 126)⟩,⟨⟨Z602,Z5218,Z602,Z602⟩,⟨Z1365,(R Z6853 u94 94),Z1365,Z1365⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7648,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5682 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1520 26),Z7246,(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2558 113),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z5754,Z971,Z971⟩,⟨Z1604,(R Z7302 u16 16),Z1604,Z1604⟩,(R Z2654 u60 60)⟩,⟨⟨Z187,Z4344,Z187,Z187⟩,⟨Z1097,Z6304,Z1097,Z1097⟩,⟨(R u107 Z1819 107),(R Z7393 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u70 Z391 70),Z4864,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u87 Z1230 87),(R Z6739 u94 94),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2176,(R Z7522 u94 94),Z2176,Z2176⟩,(R u124 Z3091 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5309,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1408,Z7074,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7693,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,(R Z5807 u48 48),Z1000,Z1000⟩,⟨Z1625,(R Z7324 u16 16),Z1625,Z1625⟩,(R u124 Z2674 124)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4564,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1134,Z6384,Z1134,Z1134⟩,⟨(R Z1884 u104 104),Z7419,(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u40 Z2859 40)⟩,⟨⟨(R u78 Z498 78),Z4946,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1296,Z6781,Z1296,Z1296⟩,⟨(R u107 Z2226 107),Z7584,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z756,(R Z5385 u48 48),Z756,Z756⟩,⟨Z1444,(R Z7177 u16 16),Z1444,Z1444⟩,⟨(R u113 Z2512 113),(R Z7738 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4012,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1022,(R Z5996 u94 94),Z1022,Z1022⟩,⟨Z1661,(R Z7343 u16 16),Z1661,Z1661⟩,Z2750⟩,⟨⟨(R Z323 u23 23),(R Z4695 u48 48),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1187 87),Z6454,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1976 70),(R Z7443 u64 64),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u113 Z2924 113)⟩,⟨⟨Z559,Z5036,Z559,Z559⟩,⟨(R u26 Z1318 26),Z6821,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2244 43),Z7623,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u78 Z815 78),(R Z5499 u48 48),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1492,(R Z7218 u94 94),Z1492,Z1492⟩,⟨(R u49 Z2530 49),(R Z7787 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3521⟩⟩,⟨⟨⟨Z164,Z4108,Z164,Z164⟩,⟨Z1039,(R Z6254 u16 16),Z1039,Z1039⟩,⟨Z1755,(R (R Z7362 u16 16) u94 94),Z1755,Z1755⟩,(R u126 Z2778 126)⟩,⟨⟨Z344,(R Z4794 u48 48),Z344,Z344⟩,⟨Z1213,(R Z6536 u94 94),Z1213,Z1213⟩,⟨(R u40 Z2055 40),Z7466,(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z607,Z5254,Z607,Z607⟩,⟨Z1385,(R Z6868 u64 64),Z1385,Z1385⟩,⟨(R u45 Z2312 45),(R Z7655 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u126 Z3293 126)⟩,⟨⟨Z922,(R Z5698 u48 48),Z922,Z922⟩,⟨Z1572,Z7255,Z1572,Z1572⟩,(R u49 Z2579 49),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z5764,Z986,Z986⟩,⟨Z1608,(R Z7308 u16 16),Z1608,Z1608⟩,(R u124 Z2662 124)⟩,⟨⟨Z191,Z4368,Z191,Z191⟩,⟨Z1104,(R Z6316 u94 94),Z1104,Z1104⟩,⟨Z1837,Z7399,Z1837,Z1837⟩,(R u87 Z2832 87)⟩,⟨⟨(R u65 Z434 65),Z4882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1234 87),(R Z6766 u16 16),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2202 u110 110),(R Z7534 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u109 Z663 109),Z5321,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,(R Z7086 u94 94),Z1412,Z1412⟩,⟨(R (R Z2483 u104 104) u110 110),(R Z7697 u94 94),(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R Z5828 u48 48),Z1004,Z1004⟩,⟨Z1636,(R Z7330 u16 16),Z1636,Z1636⟩,(R u49 Z2688 49)⟩,⟨⟨(R u70 Z283 70),Z4588,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u87 Z1175 87),Z6406,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1888 u104 104),Z7424,(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2871⟩,⟨⟨(R u43 Z519 43),Z4992,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1305 u90 90),Z6789,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2230 107),Z7595,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z774,(R Z5398 u48 48),Z774,Z774⟩,⟨(R u124 Z1448 124),(R Z7184 u16 16),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2516 113),(R Z7747 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,(R Z6168 u64 64),Z1026,Z1026⟩,⟨Z1671,(R Z7349 u16 16),Z1671,Z1671⟩,(R u126 Z2762 126)⟩,⟨⟨Z328,Z4741,Z328,Z328⟩,⟨(R u87 Z1191 87),Z6466,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,Z7449,Z1996,Z1996⟩,Z2942⟩,⟨⟨(R Z587 u16 16),Z5046,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1322 26),(R Z6828 u64 64),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2270 107),Z7633,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z819 78),(R Z5658 u48 48),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1509,Z7228,Z1509,Z1509⟩,⟨(R u113 Z2550 113),(R Z7792 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3545⟩⟩,⟨⟨⟨Z172,Z4228,Z172,Z172⟩,⟨(R Z1063 u23 23),(R Z6262 u16 16),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1770,(R (R Z7367 u16 16) u94 94),Z1770,Z1770⟩,Z2792⟩,⟨⟨Z353,Z4809,Z353,Z353⟩,⟨Z1217,(R Z6584 u94 94),Z1217,Z1217⟩,⟨(R u40 Z2062 40),Z7479,(R u40 Z2062 40),(R u40 Z2062 40)⟩,(R u107 Z3041 107)⟩,⟨⟨Z612,Z5264,Z612,Z612⟩,⟨Z1390,(R Z7053 u16 16),Z1390,Z1390⟩,⟨(R u109 Z2323 109),(R (R Z7659 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 (R u124 Z3301 124) 126)⟩,⟨⟨(R Z933 u90 90),Z5710,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1578,(R Z7263 u94 94),Z1578,Z1578⟩,(R u113 Z2603 113),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z959 u23 23),(R Z5727 u48 48),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1588,(R Z7294 u16 16),Z1588,Z1588⟩,(R u113 Z2617 113)⟩,⟨⟨Z177,Z4254,Z177,Z177⟩,⟨(R u87 Z1071 87),(R Z6280 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1779,(R Z7375 u16 16),Z1779,Z1779⟩,(R Z2812 u23 23)⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4848,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R Z1222 u23 23),(R (R Z6598 u64 64) u94 94),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7488 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 Z3080 124)⟩,⟨⟨Z617,Z5276,Z617,Z617⟩,⟨Z1397,(R Z7058 u16 16),Z1397,Z1397⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7672 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,(R Z5774 u48 48),Z993,Z993⟩,⟨(R u87 Z1613 87),(R Z7317 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2667⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4500,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1121 u6 6),(R Z6346 u64 64),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1866,Z7411,Z1866,Z1866⟩,(R u40 Z2843 40)⟩,⟨⟨Z459,(R Z4897 u48 48),Z459,Z459⟩,⟨Z1240,(R Z6771 u16 16),Z1240,Z1240⟩,⟨(R u43 Z2213 43),Z7570,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5363,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1418,(R Z7138 u94 94),Z1418,Z1418⟩,⟨(R u49 Z2495 49),Z7708,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,(R Z5856 u48 48),Z1009,Z1009⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7335 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4632 u48 48),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1180 87),Z6430,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1924 109),Z7430,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2881⟩,⟨⟨(R u107 Z547 107),Z5012,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1311 26),(R Z6805 u64 64),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2236 107),(R Z7601 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u78 Z806 78),Z5450,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1460 u90 90),Z7192,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2522,(R Z7772 u94 94),Z2522,Z2522⟩,Z3498⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,⟨Z1031,(R Z6200 u94 94),Z1031,Z1031⟩,⟨(R Z1677 u94 94),(R Z7354 u16 16),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u126 Z2771 126)⟩,⟨⟨(R u87 Z334 87),Z4774,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1196 87),Z6480,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2044 u104 104),(R Z7454 u94 94),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z593,Z5197,Z593,Z593⟩,⟨(R u26 Z1327 26),(R Z6849 u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2275 107),(R Z7643 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5668,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1516 u94 94),Z7238,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2555 113),Z7823,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z968 87),(R Z5743 u48 48),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1601,(R (R Z7298 u16 16) u94 94),Z1601,Z1601⟩,Z2651⟩,⟨⟨Z184,(R Z4294 u48 48),Z184,Z184⟩,⟨Z1093,Z6298,Z1093,Z1093⟩,⟨(R u43 Z1789 43),(R Z7389 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2818⟩,⟨⟨Z384,Z4858,Z384,Z384⟩,⟨(R Z1226 u23 23),(R Z6688 u64 64),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7504,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5298 u48 48),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1401,(R (R Z7067 u16 16) u64 64),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7683,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,(R Z5791 u48 48),Z997,Z997⟩,⟨Z1617,(R Z7321 u16 16),Z1617,Z1617⟩,(R u124 Z2671 124)⟩,⟨⟨(R u65 Z233 65),(R Z4536 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,Z6356,Z1128,Z1128⟩,⟨Z1878,Z7415,Z1878,Z1878⟩,(R u40 Z2852 40)⟩,⟨⟨Z489,Z4937,Z489,Z489⟩,⟨(R u26 Z1255 26),(R (R Z6778 u16 16) u64 64),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2221 43),(R Z7577 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z748 u16 16),Z5374,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1425 26),(R Z7173 u16 16),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u113 Z2509 113),(R Z7734 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,Z5982,Z1019,Z1019⟩,⟨Z1658,(R Z7340 u16 16),Z1658,Z1658⟩,(R u113 Z2726 113)⟩,⟨⟨Z300,(R Z4676 u48 48),Z300,Z300⟩,⟨(R u87 Z1184 87),(R Z6446 u64 64),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1943,Z7440,Z1943,Z1943⟩,(R Z2890 u104 104)⟩,⟨⟨(R u107 Z556 107),Z5025,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1315 26),Z6813,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2240 107),Z7608,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z810,(R Z5483 u48 48),Z810,Z810⟩,⟨Z1471,Z7215,Z1471,Z1471⟩,⟨(R u49 Z2526 49),(R Z7778 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩⟩,⟨⟨⟨Z160,(R Z4102 u48 48),Z160,Z160⟩,⟨Z1035,(R Z6248 u16 16),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7359 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u126 Z2775 126)⟩,⟨⟨Z341,Z4783,Z341,Z341⟩,⟨(R u87 Z1200 87),(R Z6500 u94 94),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u40 Z2050 40),(R Z7459 u94 94),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2999⟩,⟨⟨Z603,Z5247,Z603,Z603⟩,⟨Z1381,(R Z6854 u94 94),Z1381,Z1381⟩,⟨(R u45 Z2300 45),Z7650,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3263⟩,⟨⟨(R u26 Z894 26),Z5689,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1521,(R Z7247 u64 64),Z1521,Z1521⟩,Z2575,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z979 87),(R Z5756 u48 48),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1605,(R Z7303 u16 16),Z1605,Z1605⟩,(R u124 Z2659 124)⟩,⟨⟨Z188,(R Z4350 u48 48),Z188,Z188⟩,⟨Z1099,Z6308,Z1099,Z1099⟩,⟨(R u107 Z1827 107),(R (R Z7394 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u87 Z2823 87)⟩,⟨⟨(R u70 Z393 70),Z4867,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u87 Z1231 87),(R Z6755 u94 94),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2177,Z7526,Z2177,Z2177⟩,(R u124 Z3092 124)⟩,⟨⟨(R u109 Z657 109),Z5315,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1409,Z7077,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7694,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R Z5810 u48 48),Z1001,Z1001⟩,⟨Z1626,(R Z7327 u16 16),Z1626,Z1626⟩,Z2677⟩,⟨⟨(R u70 Z276 70),(R Z4570 u48 48),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1137 70),(R Z6400 u64 64),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1885 u104 104),Z7420,(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2867⟩,⟨⟨Z500,(R Z4947 u48 48),Z500,Z500⟩,⟨(R Z1301 u90 90),(R Z6784 u94 94),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2227 107),Z7586,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z758,Z5386,Z758,Z758⟩,⟨Z1445,(R Z7178 u16 16),Z1445,Z1445⟩,⟨(R u113 Z2513 113),(R Z7739 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4030 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R Z6028 u64 64),Z1023,Z1023⟩,⟨Z1668,(R (R Z7344 u16 16) u94 94),Z1668,Z1668⟩,(R Z2756 u62 62)⟩,⟨⟨(R Z324 u23 23),(R Z4696 u48 48),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1188 87),Z6456,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1979 70),(R Z7444 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u113 Z2928 113)⟩,⟨⟨Z565,(R Z5037 u48 48),Z565,Z565⟩,⟨(R u26 Z1319 26),Z6822,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2246 43),Z7627,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u78 Z816 78),(R Z5502 u48 48),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1503,Z7223,Z1503,Z1503⟩,⟨(R u49 Z2531 49),(R Z7788 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3524⟩⟩,⟨⟨⟨Z165,Z4192,Z165,Z165⟩,⟨Z1040,(R Z6256 u16 16),Z1040,Z1040⟩,⟨Z1756,(R (R Z7363 u16 16) u94 94),Z1756,Z1756⟩,(R u126 Z2780 126)⟩,⟨⟨(R u87 Z345 87),Z4795,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1214,Z6540,Z1214,Z1214⟩,⟨(R u40 Z2056 40),(R Z7467 u64 64),(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z608,Z5257,Z608,Z608⟩,⟨Z1387,Z6874,Z1387,Z1387⟩,⟨(R u109 Z2320 109),(R Z7656 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z930 u90 90),(R Z5701 u48 48),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1573,(R Z7256 u64 64),Z1573,Z1573⟩,(R u49 Z2588 49),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5767,Z989,Z989⟩,⟨(R u87 Z1609 87),(R Z7309 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u124 Z2663 124)⟩,⟨⟨Z192,Z4488,Z192,Z192⟩,⟨Z1106,Z6332,Z1106,Z1106⟩,⟨(R u40 Z1849 40),Z7401,(R u40 Z1849 40),(R u40 Z1849 40)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z440 65),(R Z4884 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1235 87),(R Z6767 u16 16),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2203 u110 110),(R Z7535 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u109 Z664 109),(R Z5322 u48 48),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1413,(R Z7098 u94 94),Z1413,Z1413⟩,⟨(R Z2484 u110 110),(R Z7701 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R Z5831 u48 48),Z1005,Z1005⟩,⟨(R Z1646 u16 16),(R (R Z7331 u16 16) u64 64),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4600,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1176 87),Z6410,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1889 u104 104),(R Z7425 u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2873⟩,⟨⟨(R u43 Z522 43),(R Z4997 u48 48),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1306,(R Z6792 u64 64),Z1306,Z1306⟩,⟨(R u107 Z2232 107),(R Z7596 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z775,Z5399,Z775,Z775⟩,⟨(R u124 Z1449 124),(R Z7186 u16 16),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2517 113),Z7759,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z6174,Z1027,Z1027⟩,⟨(R Z1672 u94 94),(R Z7350 u16 16),(R Z1672 u94 94),(R Z1672 u94 94)⟩,Z2763⟩,⟨⟨Z330,(R Z4746 u48 48),Z330,Z330⟩,⟨(R u87 Z1192 87),Z6468,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u40 Z2006 40),Z7450,(R u40 Z2006 40),(R u40 Z2006 40)⟩,Z2946⟩,⟨⟨(R Z588 u16 16),(R Z5047 u48 48),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1323 26),(R Z6830 u94 94),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7634 u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3236 u64 64)⟩,⟨⟨Z828,Z5659,Z828,Z828⟩,⟨Z1510,(R Z7229 u94 94),Z1510,Z1510⟩,⟨(R u113 Z2551 113),(R (R Z7793 u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3546⟩⟩,⟨⟨⟨Z173,Z4232,Z173,Z173⟩,⟨(R Z1064 u23 23),(R Z6264 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1771,(R (R Z7368 u16 16) u94 94),Z1771,Z1771⟩,Z2795⟩,⟨⟨Z359,Z4838,Z359,Z359⟩,⟨Z1218,(R Z6586 u94 94),Z1218,Z1218⟩,⟨(R u40 Z2065 40),Z7480,(R u40 Z2065 40),(R u40 Z2065 40)⟩,(R u107 Z3042 107)⟩,⟨⟨Z613,Z5267,Z613,Z613⟩,⟨Z1391,(R Z7054 u16 16),Z1391,Z1391⟩,⟨(R u109 Z2324 109),Z7663,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R Z934 u90 90),(R Z5712 u48 48),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1579,(R (R Z7264 u64 64) u94 94),Z1579,Z1579⟩,(R u113 Z2604 113),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z960,Z5734,Z960,Z960⟩,⟨Z1591,(R Z7295 u16 16),Z1591,Z1591⟩,Z2626⟩,⟨⟨Z178,Z4256,Z178,Z178⟩,⟨(R u87 Z1072 87),(R Z6282 u16 16),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1780,(R Z7379 u16 16),Z1780,Z1780⟩,(R Z2813 u23 23)⟩,⟨⟨(R u70 Z380 70),Z4849,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1223 u23 23),(R (R Z6599 u64 64) u94 94),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7492 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u45 Z631 45),(R Z5280 u48 48),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1398,(R (R Z7059 u16 16) u94 94),Z1398,Z1398⟩,⟨(R u45 Z2334 45),Z7678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z994,(R Z5779 u48 48),Z994,Z994⟩,⟨Z1614,(R Z7318 u16 16),Z1614,Z1614⟩,(R u124 Z2668 124)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4512,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1122,(R Z6348 u64 64),Z1122,Z1122⟩,⟨Z1867,Z7412,Z1867,Z1867⟩,(R u40 Z2846 40)⟩,⟨⟨(R u26 Z469 26),Z4900,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1246,(R Z6772 u16 16),Z1246,Z1246⟩,⟨(R u43 Z2214 43),Z7573,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3101 124)⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z5368 u48 48),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1419,(R Z7141 u94 94),Z1419,Z1419⟩,⟨(R u113 Z2506 113),Z7728,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1016,(R Z5865 u48 48),Z1016,Z1016⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7336 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u70 Z292 70),(R Z4656 u48 48),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u87 Z1181 87),Z6434,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1930 109),(R Z7433 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2884⟩,⟨⟨(R u107 Z548 107),(R Z5016 u48 48),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1312 26),Z6806,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2237 107),(R Z7602 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u78 Z807 78),(R Z5459 u48 48),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1466,(R Z7193 u94 94),Z1466,Z1466⟩,⟨(R u49 Z2523 49),(R Z7774 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,⟨Z1032,(R Z6234 u16 16),Z1032,Z1032⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7355 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2772⟩,⟨⟨Z335,Z4776,Z335,Z335⟩,⟨(R u87 Z1197 87),Z6482,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2046 u104 104),(R Z7456 u94 94),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z596,(R Z5203 u48 48),Z596,Z596⟩,⟨Z1360,(R Z6851 u94 94),Z1360,Z1360⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7644,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5671,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1517 u94 94),(R Z7239 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2556 113),Z7843,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z969 87),(R Z5746 u48 48),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1602,(R Z7299 u16 16),Z1602,Z1602⟩,(R Z2652 u60 60)⟩,⟨⟨Z185,(R Z4296 u48 48),Z185,Z185⟩,⟨Z1095,Z6300,Z1095,Z1095⟩,⟨(R u107 Z1815 107),(R Z7390 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2819⟩,⟨⟨Z385,Z4859,Z385,Z385⟩,⟨(R u87 Z1228 87),(R Z6708 u64 64),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2155,Z7507,Z2155,Z2155⟩,(R u124 Z3089 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5303 u48 48),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1404,Z7069,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7684 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z998,(R Z5797 u48 48),Z998,Z998⟩,⟨(R u87 Z1618 87),(R Z7322 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u124 Z2672 124)⟩,⟨⟨(R u65 Z237 65),Z4556,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u70 Z1131 70),Z6364,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1879,Z7416,Z1879,Z1879⟩,Z2853⟩,⟨⟨(R u78 Z492 78),Z4940,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1292,Z6779,Z1292,Z1292⟩,⟨(R u43 Z2224 43),Z7578,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105⟩,⟨⟨(R Z749 u16 16),(R Z5377 u48 48),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1427 26),(R Z7174 u16 16),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u113 Z2510 113),(R Z7736 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3988,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1020,Z5984,Z1020,Z1020⟩,⟨Z1659,(R Z7341 u16 16),Z1659,Z1659⟩,Z2731⟩,⟨⟨Z309,(R Z4693 u48 48),Z309,Z309⟩,⟨(R u87 Z1185 87),(R Z6448 u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u40 Z1955 40),Z7441,(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R Z2891 u104 104)⟩,⟨⟨(R u107 Z557 107),(R Z5031 u48 48),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1316 26),Z6814,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2241 107),Z7613,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨Z811,(R Z5489 u48 48),Z811,Z811⟩,⟨Z1477,Z7216,Z1477,Z1477⟩,⟨(R u49 Z2528 49),(R Z7779 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3517⟩⟩,⟨⟨⟨Z161,(R Z4104 u48 48),Z161,Z161⟩,⟨Z1037,(R Z6250 u16 16),Z1037,Z1037⟩,⟨Z1742,(R Z7360 u16 16),Z1742,Z1742⟩,Z2776⟩,⟨⟨(R u87 Z342 87),Z4789,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1201,Z6528,Z1201,Z1201⟩,⟨(R u40 Z2052 40),(R (R Z7460 u64 64) u94 94),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u43 Z3018 43)⟩,⟨⟨Z605,Z5248,Z605,Z605⟩,⟨Z1382,(R (R Z6855 u64 64) u94 94),Z1382,Z1382⟩,⟨(R u45 Z2301 45),(R Z7652 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨Z906,(R Z5693 u48 48),Z906,Z906⟩,⟨(R u26 Z1524 26),(R Z7248 u94 94),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u49 Z2576 49),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z980 87),Z5757,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1606 87),(R Z7305 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2660⟩,⟨⟨Z189,(R Z4352 u48 48),Z189,Z189⟩,⟨Z1100,Z6312,Z1100,Z1100⟩,⟨(R u107 Z1828 107),(R (R Z7396 u16 16) u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z404 u104 104),(R Z4871 u48 48),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u87 Z1232 87),(R Z6764 u16 16),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2178,(R Z7531 u94 94),Z2178,Z2178⟩,(R u124 Z3093 124)⟩,⟨⟨(R u109 Z659 109),Z5316,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1410,Z7078,Z1410,Z1410⟩,⟨Z2480,Z7695,Z2480,Z2480⟩,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3861,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,(R Z5818 u48 48),Z1002,Z1002⟩,⟨Z1627,(R Z7328 u16 16),Z1627,Z1627⟩,Z2681⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4572 u48 48),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1140 70),Z6402,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1886 u104 104),(R Z7422 u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2868⟩,⟨⟨(R u78 Z503 78),Z4948,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1302 u90 90),Z6786,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2228 107),(R Z7588 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z772,Z5389,Z772,Z772⟩,⟨(R u124 Z1446 124),(R (R Z7179 u16 16) u94 94),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2514 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4031 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1024,Z6104,Z1024,Z1024⟩,⟨Z1669,(R Z7345 u16 16),Z1669,Z1669⟩,Z2757⟩,⟨⟨(R Z325 u23 23),(R Z4706 u48 48),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1189 87),(R Z6458 u94 94),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1988 70),Z7445,(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u113 Z2934 113)⟩,⟨⟨Z579,(R Z5042 u48 48),Z579,Z579⟩,⟨(R u26 Z1320 26),Z6824,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2251 43),Z7628,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3211⟩,⟨⟨(R u78 Z817 78),Z5505,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1506,Z7225,Z1506,Z1506⟩,⟨(R u49 Z2532 49),(R (R Z7790 u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3525⟩⟩,⟨⟨⟨Z166,Z4206,Z166,Z166⟩,⟨Z1041,(R (R Z6258 u16 16) u94 94),Z1041,Z1041⟩,⟨Z1768,(R (R Z7365 u16 16) u94 94),Z1768,Z1768⟩,Z2783⟩,⟨⟨(R u87 Z346 87),Z4804,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1215,Z6560,Z1215,Z1215⟩,⟨(R u40 Z2059 40),Z7469,(R u40 Z2059 40),(R u40 Z2059 40)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z609,Z5258,Z609,Z609⟩,⟨Z1388,Z7042,Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R Z7657 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z931 u90 90),Z5704,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1575,(R Z7257 u94 94),Z1575,Z1575⟩,(R u49 Z2590 49),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,(R Z5769 u48 48),Z990,Z990⟩,⟨Z1610,(R Z7310 u16 16),Z1610,Z1610⟩,Z2664⟩,⟨⟨Z193,(R Z4494 u48 48),Z193,Z193⟩,⟨Z1108,Z6334,Z1108,Z1108⟩,⟨(R u40 Z1850 40),(R Z7402 u94 94),(R u40 Z1850 40),(R u40 Z1850 40)⟩,Z2834⟩,⟨⟨(R u65 Z446 65),Z4885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1236 87),(R Z6768 u16 16),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2204 u110 110),(R (R Z7538 u64 64) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u78 Z698 78),Z5326,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u26 Z1414 26),Z7103,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z7702 u94 94),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3880,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1006,Z5839,Z1006,Z1006⟩,⟨(R Z1647 u64 64),(R Z7332 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4602 u48 48),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1177 87),(R Z6414 u94 94),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1890,Z7426,Z1890,Z1890⟩,Z2875⟩,⟨⟨(R u43 Z531 43),Z4998,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1308 26),Z6794,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2233 107),(R Z7597 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z776,(R Z5408 u48 48),Z776,Z776⟩,⟨(R u124 Z1457 124),(R (R Z7187 u16 16) u64 64),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2518 113),Z7764,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1028,Z6176,Z1028,Z1028⟩,⟨(R Z1673 u94 94),(R Z7351 u16 16),(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2764⟩,⟨⟨Z331,Z4747,Z331,Z331⟩,⟨(R u87 Z1193 87),Z6474,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2038,Z7451,Z2038,Z2038⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z589,(R Z5050 u48 48),Z589,Z589⟩,⟨(R u26 Z1324 26),(R Z6839 u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2272 107),Z7639,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5662,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1513 u94 94),Z7234,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2552 113),(R (R Z7795 u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3547⟩⟩,⟨⟨⟨Z174,(R Z4234 u48 48),Z174,Z174⟩,⟨(R Z1065 u23 23),(R Z6266 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1772,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1772,Z1772⟩,(R Z2809 u23 23)⟩,⟨⟨(R u40 Z360 40),Z4841,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1219,(R Z6588 u94 94),Z1219,Z1219⟩,⟨(R u40 Z2068 40),Z7483,(R u40 Z2068 40),(R u40 Z2068 40)⟩,(R u107 Z3044 107)⟩,⟨⟨Z614,Z5270,Z614,Z614⟩,⟨Z1392,(R Z7055 u16 16),Z1392,Z1392⟩,⟨(R u109 Z2325 109),(R Z7666 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z936,Z5713,Z936,Z936⟩,⟨Z1582,(R Z7271 u64 64),Z1582,Z1582⟩,(R u113 Z2605 113),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z962 u23 23),Z5737,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1599,(R Z7296 u16 16),Z1599,Z1599⟩,Z2628⟩,⟨⟨Z182,Z4274,Z182,Z182⟩,⟨(R u87 Z1082 87),(R (R Z6292 u16 16) u64 64),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1781,(R (R Z7382 u16 16) u64 64),Z1781,Z1781⟩,Z2815⟩,⟨⟨(R u70 Z381 70),(R Z4854 u48 48),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1224 u23 23),(R (R Z6600 u64 64) u94 94),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7502,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u45 Z633 45),(R Z5287 u48 48),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1399,(R Z7063 u16 16),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7679,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨Z995,(R Z5782 u48 48),Z995,Z995⟩,⟨(R u87 Z1615 87),(R (R Z7319 u16 16) u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u124 Z2669 124)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4528,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1124 70),Z6350,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1873,Z7413,Z1873,Z1873⟩,Z2847⟩,⟨⟨(R u26 Z475 26),(R Z4932 u48 48),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1253,(R Z6774 u16 16),Z1253,Z1253⟩,⟨(R u43 Z2217 43),Z7574,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 Z3102 124)⟩,⟨⟨Z724,Z5372,Z724,Z724⟩,⟨Z1421,(R Z7142 u94 94),Z1421,Z1421⟩,⟨(R u113 Z2507 113),(R Z7732 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,(R Z5966 u16 16),Z1017,Z1017⟩,⟨Z1656,(R Z7338 u16 16),Z1656,Z1656⟩,(R u113 Z2719 113)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4672,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1182 87),Z6438,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1931 109),Z7434,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2888⟩,⟨⟨(R u107 Z551 107),Z5017,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1313 26),(R Z6809 u94 94),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2238 107),(R Z7603 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3189 126)⟩,⟨⟨Z808,(R Z5468 u48 48),Z808,Z808⟩,⟨Z1467,Z7200,Z1467,Z1467⟩,⟨(R u49 Z2524 49),(R (R Z7775 u64 64) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩⟩,⟨⟨⟨Z158,Z4096,Z158,Z158⟩,⟨Z1033,(R Z6236 u16 16),Z1033,Z1033⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7357 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2773⟩,⟨⟨(R u87 Z336 87),(R Z4779 u48 48),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1198 87),(R Z6490 u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2047 u104 104),(R Z7457 u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u124 Z2986 124)⟩,⟨⟨Z599,(R Z5217 u48 48),Z599,Z599⟩,⟨Z1362,(R Z6852 u94 94),Z1362,Z1362⟩,⟨(R u107 Z2277 107),Z7647,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5675 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1518,Z7244,Z1518,Z1518⟩,(R u113 Z2557 113),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5749,Z970,Z970⟩,⟨(R u87 Z1603 87),(R Z7300 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R Z2653 u60 60)⟩,⟨⟨Z186,Z4312,Z186,Z186⟩,⟨Z1096,Z6302,Z1096,Z1096⟩,⟨(R u107 Z1818 107),(R (R Z7391 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u70 Z390 70),(R Z4863 u48 48),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u87 Z1229 87),(R Z6732 u16 16),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2175,(R Z7511 u64 64),Z2175,Z2175⟩,(R u124 Z3090 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5306 u48 48),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1407,(R Z7073 u94 94),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7688 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R Z5802 u48 48),Z999,Z999⟩,⟨Z1621,(R (R Z7323 u16 16) u94 94),Z1621,Z1621⟩,Z2673⟩,⟨⟨(R u65 Z239 65),Z4560,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u70 Z1133 70),(R Z6368 u94 94),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1883,Z7418,Z1883,Z1883⟩,(R u40 Z2856 40)⟩,⟨⟨(R u78 Z496 78),Z4942,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1293,Z6780,Z1293,Z1293⟩,⟨(R u43 Z2225 43),(R Z7579 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z750,Z5378,Z750,Z750⟩,⟨Z1430,(R Z7176 u16 16),Z1430,Z1430⟩,⟨(R u113 Z2511 113),(R Z7737 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1021,(R Z5994 u94 94),Z1021,Z1021⟩,⟨Z1660,(R (R Z7342 u16 16) u64 64),Z1660,Z1660⟩,Z2734⟩,⟨⟨(R Z321 u23 23),(R Z4694 u48 48),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1186 87),Z6450,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1975,Z7442,Z1975,Z1975⟩,(R Z2892 u104 104)⟩,⟨⟨(R u107 Z558 107),Z5032,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1317 26),(R Z6820 u94 94),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2242,Z7614,Z2242,Z2242⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u78 Z814 78),(R Z5494 u48 48),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1489,Z7217,Z1489,Z1489⟩,⟨(R u49 Z2529 49),(R (R Z7781 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3519⟩⟩,⟨⟨⟨Z162,Z4106,Z162,Z162⟩,⟨Z1038,(R Z6252 u16 16),Z1038,Z1038⟩,⟨Z1754,(R (R Z7361 u16 16) u64 64),Z1754,Z1754⟩,(R u126 Z2777 126)⟩,⟨⟨(R u87 Z343 87),Z4792,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1212,(R Z6534 u94 94),Z1212,Z1212⟩,⟨(R u40 Z2053 40),Z7464,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z606,(R Z5253 u48 48),Z606,Z606⟩,⟨Z1383,Z6865,Z1383,Z1383⟩,⟨(R u45 Z2311 45),(R Z7653 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 Z3292 126)⟩,⟨⟨Z921,Z5694,Z921,Z921⟩,⟨(R u26 Z1530 26),Z7253,(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u49 Z2578 49),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z981 87),(R Z5763 u48 48),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1607 87),(R (R Z7306 u16 16) u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2661⟩,⟨⟨Z190,Z4356,Z190,Z190⟩,⟨Z1102,(R Z6314 u94 94),Z1102,Z1102⟩,⟨(R u107 Z1830 107),(R (R Z7397 u16 16) u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u87 Z2831 87)⟩,⟨⟨Z406,(R Z4878 u48 48),Z406,Z406⟩,⟨(R u87 Z1233 87),(R Z6765 u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2201,(R Z7532 u94 94),Z2201,Z2201⟩,(R u124 Z3094 124)⟩,⟨⟨(R u109 Z660 109),Z5317,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1411,(R Z7081 u64 64),Z1411,Z1411⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z7696 u64 64),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R Z5823 u48 48),Z1003,Z1003⟩,⟨Z1630,(R Z7329 u16 16),Z1630,Z1630⟩,(R u49 Z2682 49)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4576,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1143 u94 94),Z6404,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,Z7423,Z1887,Z1887⟩,Z2870⟩,⟨⟨(R Z509 u90 90),(R Z4961 u48 48),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1304 u90 90),Z6788,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2229 107),Z7593,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z773,(R Z5392 u48 48),Z773,Z773⟩,⟨Z1447,(R Z7183 u16 16),Z1447,Z1447⟩,⟨(R u113 Z2515 113),Z7746,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z6136 u94 94),Z1025,Z1025⟩,⟨Z1670,(R Z7348 u16 16),Z1670,Z1670⟩,(R Z2759 u62 62)⟩,⟨⟨(R Z326 u23 23),(R Z4708 u48 48),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1190 87),(R Z6460 u94 94),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R Z1990 u104 104) u110 110),Z7448,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z586 u16 16),Z5043,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1321 26),Z6825,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2269 107),(R Z7629 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z818 78),Z5653,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1507,Z7227,Z1507,Z1507⟩,⟨(R u113 Z2549 113),(R Z7791 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3531⟩⟩,⟨⟨⟨Z167,Z4208,Z167,Z167⟩,⟨Z1042,(R (R Z6260 u16 16) u94 94),Z1042,Z1042⟩,⟨Z1769,(R (R Z7366 u16 16) u94 94),Z1769,Z1769⟩,Z2787⟩,⟨⟨Z348,(R Z4808 u48 48),Z348,Z348⟩,⟨Z1216,(R Z6576 u94 94),Z1216,Z1216⟩,⟨(R u40 Z2061 40),Z7470,(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R u107 Z3037 107)⟩,⟨⟨Z611,(R Z5263 u48 48),Z611,Z611⟩,⟨Z1389,(R Z7044 u94 94),Z1389,Z1389⟩,⟨(R u109 Z2322 109),(R Z7658 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z932,Z5709,Z932,Z932⟩,⟨Z1576,(R Z7261 u94 94),Z1576,Z1576⟩,(R u113 Z2602 113),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,Z5770,Z991,Z991⟩,⟨Z1611,(R (R Z7311 u16 16) u94 94),Z1611,Z1611⟩,(R u124 Z2665 124)⟩,⟨⟨Z194,(R Z4496 u48 48),Z194,Z194⟩,⟨Z1110,Z6336,Z1110,Z1110⟩,⟨Z1853,Z7406,Z1853,Z1853⟩,Z2840⟩,⟨⟨(R u65 Z449 65),(R Z4889 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1237 87),(R Z6769 u16 16),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2205,Z7567,Z2205,Z2205⟩,(R u124 Z3098 124)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5353,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u26 Z1415 26),Z7108,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u49 Z2490 49),(R Z7703 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3881,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1007,(R Z5843 u48 48),Z1007,Z1007⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7333 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R Z4604 u48 48),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1178 87),(R Z6416 u94 94),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z1892 45),Z7427,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2877⟩,⟨⟨(R u107 Z542 107),(R Z5007 u48 48),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1309 26),(R Z6797 u94 94),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2234 107),(R Z7598 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 Z804 78),(R Z5411 u48 48),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u124 Z1458 124),Z7190,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2520 113),(R Z7769 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1029,Z6182,Z1029,Z1029⟩,⟨(R Z1674 u94 94),(R (R Z7352 u16 16) u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u126 Z2768 126)⟩,⟨⟨(R u87 Z332 87),Z4772,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1194 87),Z6476,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2041,(R Z7452 u64 64),Z2041,Z2041⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z590 u16 16),Z5053,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1325 26),Z6840,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2273 107),Z7641,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3238⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5664,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1514 u94 94),Z7236,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2553 113),(R (R Z7796 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3550⟩⟩,⟨⟨⟨Z175,(R Z4236 u48 48),Z175,Z175⟩,⟨(R Z1068 u23 23),(R Z6274 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1774,(R Z7372 u16 16),Z1774,Z1774⟩,(R Z2810 u23 23)⟩,⟨⟨(R u40 Z363 40),(R Z4844 u48 48),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1220,(R Z6596 u94 94),Z1220,Z1220⟩,⟨(R u40 Z2072 40),Z7484,(R u40 Z2072 40),(R u40 Z2072 40)⟩,(R u107 Z3045 107)⟩,⟨⟨Z615,(R Z5272 u48 48),Z615,Z615⟩,⟨Z1394,(R Z7056 u16 16),Z1394,Z1394⟩,⟨(R u109 Z2326 109),Z7668,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z957 u23 23),Z5716,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1584,Z7288,Z1584,Z1584⟩,(R u113 Z2614 113),Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25769 ok25769)
