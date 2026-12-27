import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s39955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140754468897004) (lf 96768163708966) (lf 57349)) (node (lf 57727112241189) (lf 102265520603164) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911211163) (lf 9150422813661565763608) (lf 105015911211163) (lf 105015911211163)) (node (lf 942181) (lf 9298086860234290741312) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 3522841) (lf 8707800048277673082928) (lf 110511187370119)) (node (lf 11068532859376786292772) (lf 10200776728) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 17181450430) (lf 927843783054671900) (lf 17181450430) (lf 17181450430)) (node (lf 66527500509225) (lf 130856044576824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46731190542357) (lf 3342661) (lf 140753327095916) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925323) (lf 7600923336363444011038) (lf 1925323) (lf 1925323)) (node (lf 7449976881) (lf 81373255860236) (lf 7449976881) (lf 7449976881))) (node (node (lf 87421577519247) (lf 3473791) (lf 87421577519247) (lf 87421577519247)) (node (lf 1098977826827436180) (lf 927825091356753944) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974937) (lf 7084360467899201519662) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 90169885884436) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335435) (lf 1153061709118554302) (lf 134151559610406) (lf 1335435)) (node (lf 57728185999369) (lf 954870333990141982) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356211743) (lf 9371900836136794882072) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 116007603994632) (lf 1925315) (lf 1925315))) (node (node (lf 5033517067) (lf 3162407) (lf 129754318340146) (lf 5033517067)) (node (lf 1062944631225090188) (lf 11274616860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117111478853765) (lf 6420223629252828135454) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960491) (lf 1071984268823871592) (lf 7449960491) (lf 7449960491))) (node (node (lf 954862087250813060) (lf 3539285) (lf 9003074085033454960744) (lf 954862087250813060)) (node (lf 97318457409704) (lf 116560312827956) (lf 97318457409704) (lf 97318457409704)) (node (lf 129755929673868) (lf 6715398561528040243240) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577380159482921549872) (lf 96766418878476) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1351843) (lf 13087637548) (lf 1351843) (lf 1351843)) (node (lf 105015642841255) (lf 9371657641756916432920) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004269683425430) (lf 9298276001523035996206) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 113643749955258445950943320) (lf 1153002877057695764) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 10000343173) (lf 17249067257) (lf 9002812842170206535722) (lf 10000343173)) (node (lf 1044931881915941000) (lf 1144009973803499566) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 106115691405487) (lf 837761893560287260) (lf 106115691405487) (lf 106115691405487)) (node (lf 15906709733) (lf 950350790772703252) (lf 15906709733) (lf 15906709733))) (node (node (lf 1206988891270258692) (lf 3195187) (lf 1098982770468175928) (lf 1206988891270258692)) (node (lf 61026049810447) (lf 98966650126366) (lf 61026049810447) (lf 61026049810447)) (node (lf 40136939708425) (lf 9371720695450234617886) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389500973) (lf 6272640657369000624136) (lf 8389500973) (lf 8389500973))) (node (node (lf 6715326495144419672198) (lf 3309929) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816485367955) (lf 136351925076026) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071971074416656526) (lf 7379562412976084877352) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727329415253) (lf 7674728317161321299980) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 35737953558553) (lf 9150359763266782461976) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 9298023803242437673012) (lf 14564270233) (lf 14564270233)) (node (lf 8523849851) (lf 747687701855387684) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 97868346441776) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 927847087293972544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551833775) (lf 1144009971319816220) (lf 140200551833775) (lf 140200551833775)) (node (lf 16577798375) (lf 950357389050527782) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3391803) (lf 134153170223166) (lf 783713206178758790)) (node (lf 131404458762415) (lf 109962437656616) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455598217) (lf 9371756724247253647390) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438094895) (lf 1071931485487300616) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118757524668552) (lf 3473785) (lf 118757524668552) (lf 118757524668552)) (node (lf 31339638464533) (lf 138552290541646) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 6863008545114027376684) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 9529917454) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100617059377319) (lf 783715955561054232) (lf 100617059377319) (lf 100617059377319)) (node (lf 94300641436780481776877608) (lf 7600869289869380583448) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2056395) (lf 9298086854736732602422) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 1044925280483213348) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155655) (lf 115457138711704186097745982) (lf 11140530214) (lf 155655)) (node (lf 31338833174537) (lf 116559171977244) (lf 31338833174537) (lf 31338833174537)) (node (lf 855786745484361882) (lf 7600923333064909127704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942147) (lf 9371900858127027437632) (lf 942147) (lf 942147))) (node (node (lf 110512261111941) (lf 3522845) (lf 9003056039848619868208) (lf 110512261111941)) (node (lf 130304007577771) (lf 95667712540696) (lf 130304007577771) (lf 130304007577771)) (node (lf 565315) (lf 900825483422728220) (lf 565315) (lf 565315)) (node (lf 128108608430249) (lf 14161674320) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190675) (lf 3490121) (lf 9002893917958615629886) (lf 99516071190675)) (node (lf 35737416622121) (lf 105564793733166) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906513099) (lf 9371810767442782191646) (lf 15906513099) (lf 15906513099)) (node (lf 8657952849) (lf 8707601870102859120652) (lf 8657952849) (lf 8657952849))) (node (node (lf 104464276209806) (lf 10201096216) (lf 104464276209806) (lf 104464276209806)) (node (lf 31339772796967) (lf 1143997876691763224) (lf 31339772796967) (lf 31339772796967)) (node (lf 974871) (lf 9150404811357684154414) (lf 974871) (lf 974871)) (node (lf 16712130743) (lf 765693304271880212) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7158066364012550996100) (lf 70927023841401) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 1144001175226966046) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823350956063) (lf 756691601501437980) (lf 69823350956063) (lf 69823350956063)) (node (lf 1597603) (lf 1071972718918615048) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 3309863) (lf 8781505960878864318514) (lf 13624254603)) (node (lf 34637904994347) (lf 12214255644) (lf 34637904994347) (lf 34637904994347)) (node (lf 1630279) (lf 9150341752166807830558) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1099008065611399276) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691175955) (lf 3490135) (lf 9003083094431732973676) (lf 3691175955)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 6715425583125804515368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 1044912086343680012) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (node (lf 135802505322663) (lf 6862945483724127797272) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 7379517383576880857140) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 129752305074196) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 11074117765) (lf 141304224751809) (lf 104465013653546) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 878307492667850806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691372703) (lf 1116985074618007580) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443613413) (lf 14161182740) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3424565) (lf 1062963868517138488) (lf 1171471)) (node (lf 61027123585039) (lf 109961766567966) (lf 61027123585039) (lf 61027123585039)) (node (lf 57729796874249) (lf 7084333437505344225310) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 8560036922513145774088) (lf 15906726061) (lf 15906726061))) (node (node (lf 1677893641) (lf 3375473) (lf 1677893641) (lf 1677893641)) (node (lf 6863008549520194945170) (lf 113262583201856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465225) (lf 9298059825442386935848) (lf 5436465225) (lf 5436465225)) (node (lf 66528306045013) (lf 81373390077966) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8412526040113757855906) (lf 16644333688) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 66524279136281) (lf 6715398552731947221016) (lf 66524279136281) (lf 66524279136281)) (node (lf 761931) (lf 9298086853637220974644) (lf 761931) (lf 761931)) (node (lf 8255332411) (lf 8707610890496253411364) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 1071953475719856176) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1135012670153392192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9371810785588751548574) (lf 900818886352863260) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16040911047) (lf 1071972720931880998) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837191354310790) (lf 3522875) (lf 134153572876356) (lf 927837191354310790)) (node (lf 131403384971431) (lf 138549740404776) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013001) (lf 7600878300367170224158) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773452495) (lf 127552476479496) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3959676955) (lf 3219847) (lf 3959676955) (lf 3959676955)) (node (lf 11363446580124630417428) (lf 139652204838996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 102762974726248130400632852) (lf 9371765739143089799212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 107761669537806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100617059360903) (lf 878304192119652376) (lf 100617059360903) (lf 100617059360903)) (node (lf 94300641436780481642561560) (lf 6863008534118911098904) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8389369941) (lf 9150449853951027707962) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619420) (lf 127554355527716) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 1204357) (lf 141304358985967) (lf 1062940778772758566) (lf 1204357)) (node (lf 26940786647049) (lf 138551552344092) (lf 26940786647049) (lf 26940786647049)) (node (lf 1126002723126591642) (lf 9371810764144247308312) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990885) (lf 9150512912042392404040) (lf 1990885) (lf 1990885))) (node (node (lf 900812293645844612) (lf 3277089) (lf 9003083061446384140336) (lf 900812293645844612)) (node (lf 97318390243469) (lf 105563317338136) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630403) (lf 1144019866924613660) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425608) (lf 16376291444) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117108257235077) (lf 3408207) (lf 9445804926912800079934) (lf 117108257235077)) (node (lf 4362477613) (lf 136351119769646) (lf 4362477613) (lf 4362477613)) (node (lf 15906463885) (lf 9371873817837565493278) (lf 15906463885) (lf 15906463885)) (node (lf 7315726417) (lf 6494019602851450667020) (lf 7315726417) (lf 7315726417))) (node (node (lf 4362330141) (lf 1597468) (lf 4362330141) (lf 4362330141)) (node (lf 34638307680279) (lf 6715326495137909162008) (lf 34638307680279) (lf 34638307680279)) (node (lf 2023641) (lf 9150422825756193669166) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 9002803822876323872788) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 70927023808577) (lf 9003083055948826001446) (lf 4630585349)) (node (lf 128104984289445) (lf 837764099630121004) (lf 128104984289445) (lf 128104984289445)) (node (lf 34638576082975) (lf 819741997224149020) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258181) (lf 14161117196) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3244331) (lf 15570108472) (lf 11476885643)) (node (lf 26941189316623) (lf 13825064988) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503794375) (lf 6641602572536254922782) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 666607515399782408) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671562903) (lf 3490139) (lf 10671562903) (lf 10671562903)) (node (lf 63225878470707) (lf 116560447045686) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858300559) (lf 9150395800859894513704) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 127552744914956) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274378863047984037892) (lf 12483584058) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1107986125593821334) (lf 9150341748868272947224) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777877) (lf 9371765743541136310324) (lf 1777877) (lf 1777877)) (node (lf 141303956300009) (lf 9002866873271107174420) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 129753781469226) (lf 13221798021)) (node (lf 102816082665643) (lf 1135014320695902262) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117023) (lf 1116987273641295900) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443547813) (lf 1062965520469164052) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105863866925062) (lf 3408183) (lf 1153049056546455608) (lf 9961593105863866925062)) (node (lf 97318524510375) (lf 138549069316126) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135754527523827993837576) (lf 9297942726354516951070) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16980484269) (lf 96766150443016) (lf 16980484269) (lf 16980484269))) (node (node (lf 84628054252196339615170568) (lf 3506545) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8929061901273685835922) (lf 139650862661696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712329) (lf 9150539916047970631720) (lf 1712329) (lf 1712329)) (node (lf 68727329169461) (lf 91268994875406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368103) (lf 16912769148) (lf 1368103) (lf 1368103)) (node (lf 31339638497305) (lf 7822203197156533583896) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007699) (lf 9150422830154240180278) (lf 1007699) (lf 1007699)) (node (lf 16980599019) (lf 8707628904894762926116) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 3244301) (lf 129754184122416) (lf 1122313)) (node (lf 59926672416811) (lf 954873085252239432) (lf 59926672416811) (lf 59926672416811)) (node (lf 1581121) (lf 1135006070465789980) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1071972721602969648) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3440961) (lf 130855843250256) (lf 10403094675)) (node (lf 105015105872015) (lf 100067101294636) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 7084387480700872769566) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144045712696983758) (lf 140746616209416) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550627475) (lf 3441021) (lf 12550627475) (lf 12550627475)) (node (lf 11363716797751741415444) (lf 711652306021744664) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134704470204565) (lf 9150485875051465343020) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 134149948997646) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8486322024707362447522) (lf 954870333587488792) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11585104751532957909034) (lf 7822239225953552613400) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1040479) (lf 9298059835337991585850) (lf 1040479) (lf 1040479)) (node (lf 141304224768245) (lf 140748495257636) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1204359) (lf 140204578824383) (lf 114360350015526) (lf 1204359)) (node (lf 57727112224777) (lf 819744752982736926) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356244527) (lf 7822347312344609701912) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990887) (lf 950340894362599432) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3227941) (lf 1062947375842525234) (lf 1006739467)) (node (lf 792728653582860428) (lf 136349643374616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 11953940565910645915652) (lf 1117009263874179100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020815994978472) (lf 1071972722542493758) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 954846693886673028) (lf 3375445) (lf 8707908152260916215888) (lf 954846693886673028)) (node (lf 106114751783085) (lf 102266661453876) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906414733) (lf 9372062969021915398174) (lf 15906414733) (lf 15906414733)) (node (lf 8657903697) (lf 7231889365801174908940) (lf 8657903697) (lf 8657903697))) (node (node (lf 303139) (lf 13087522846) (lf 303139) (lf 303139)) (node (lf 93696104730989123407855638) (lf 7600770210677578252312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 9298023799943902789678) (lf 1728663) (lf 1728663)) (node (lf 70926621122665) (lf 9445534687845413175316) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2483200005) (lf 8658067521) (lf 8707655929791062081578) (lf 2483200005)) (node (lf 1044931881915957412) (lf 819750800632234030) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 69823216672815) (lf 1116979577059786780) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693605) (lf 14161133582) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652997285959254020) (lf 3457327) (lf 17180917816) (lf 9887652997285959254020)) (node (lf 34637770743847) (lf 17046683676) (lf 34637770743847) (lf 34637770743847)) (node (lf 15503777927) (lf 7600833264370896437278) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 6125057697579801018376) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159251) (lf 3228003) (lf 12282159251) (lf 12282159251)) (node (lf 92487031319405306755432466) (lf 105565599039546) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 9150404808059149271080) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 140746884644876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95119098552453) (lf 12885450816) (lf 95119098552453) (lf 95119098552453)) (node (lf 31339772813353) (lf 6715389545532692463640) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777865) (lf 9371783757939645825076) (lf 1777865) (lf 1777865)) (node (lf 1121531563521933528) (lf 9003074038853966594068) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 9002866885365735079978) (lf 2617319431)) (node (lf 129205167038635) (lf 1135014320964337722) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015911243935) (lf 837765192095219740) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449944167) (lf 1044951123033391140) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 3211577) (lf 114361960628286) (lf 96217938911367)) (node (lf 105015240155303) (lf 98967321215016) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 7084360459103108497438) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927759) (lf 855758700152291336) (lf 7449927759) (lf 7449927759))) (node (node (lf 972861642219094152) (lf 3375481) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64325255864371) (lf 138551887888456) (lf 64325255864371) (lf 64325255864371)) (node (lf 1745107) (lf 6715425585324827770924) (lf 1745107) (lf 1745107)) (node (lf 139104664576181) (lf 96766553096206) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811120685952419553314) (lf 17046986878) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 66524816023593) (lf 6715425574329711493144) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608356753915930) (lf 9298023804341949300790) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 8707655926492527198244) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605869319544422404) (lf 3227925) (lf 8781505959779352690736) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 1135023667417153620) (lf 26941055082509) (lf 26941055082509)) (node (lf 11806492703664705568816) (lf 1116992771199516700) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8121032805) (lf 116011227922488) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013756563) (lf 3178821) (lf 134155988795496) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 113261241024556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443753096) (lf 9150422816960100646942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1144045712428351662) (lf 9445804897225986129928) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10478164980977407000588) (lf 3359103) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 134702322458773) (lf 819738698689249304) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 9298276000423524368428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040562678857908) (lf 9003056021156922195982) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1384489) (lf 1144021517937393688) (lf 1384489) (lf 1384489)) (node (lf 94905178124557991190806554) (lf 7084387477402337886232) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1769680) (lf 9372062984415078187066) (lf 1769680) (lf 1769680)) (node (lf 1153060609606975724) (lf 9445795905419894161444) (lf 1153060609606975724) (lf 1153060609606975724)))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 8560081975002093977638) (lf 90117)) (node (lf 31339370061863) (lf 107214866432028) (lf 31339370061863) (lf 31339370061863)) (node (lf 138001528610987) (lf 9297996766251510611992) (lf 138001528610987) (lf 138001528610987)) (node (lf 827459) (lf 9371873836529263165504) (lf 827459) (lf 827459))) (node (node (lf 110512261111943) (lf 3375389) (lf 8781587024572645507120) (lf 110512261111943)) (node (lf 11068532859376786292748) (lf 86871619387416) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 140750441922736) (lf 1116994970222805020) (lf 140750441922736) (lf 140750441922736)) (node (lf 108807751456828358694338600) (lf 12751364158) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801155093) (lf 3375433) (lf 140753461313646) (lf 46732801155093)) (node (lf 1450033) (lf 98967723868206) (lf 1450033) (lf 1450033)) (node (lf 1663115) (lf 7822284265248361283614) (lf 1663115) (lf 1663115)) (node (lf 8657952873) (lf 6272631652368769122316) (lf 8657952873) (lf 8657952873))) (node (node (lf 105014032031887) (lf 3506559) (lf 105014032031887) (lf 105014032031887)) (node (lf 1098977826827436180) (lf 954846689523630104) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729111) (lf 9297969756748374245422) (lf 729111) (lf 729111)) (node (lf 16712130803) (lf 9445471637450629873684) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1597579) (lf 1153061708850118846) (lf 140748629475366) (lf 1597579)) (node (lf 97318121824421) (lf 1116999920575774750) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823350956087) (lf 9298275989428408090648) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 14161084424) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3211559) (lf 130853829984306) (lf 9597722763)) (node (lf 1062946280693858444) (lf 11543085084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15369674949) (lf 6862945487022662680606) (lf 15369674949) (lf 15369674949)) (node (lf 8255266859) (lf 1099005866588143720) (lf 8255266859) (lf 8255266859))) (node (node (lf 1237015) (lf 3359063) (lf 9003083092232709718120) (lf 1237015)) (node (lf 105564995961004) (lf 136351522422836) (lf 105564995961004) (lf 105564995961004)) (node (lf 129756332327052) (lf 6862972514117985091624) (lf 129756332327052) (lf 129756332327052)) (node (lf 13577380159482921353264) (lf 8707655913298387664908) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1368227) (lf 11677491246) (lf 1368227) (lf 1368227)) (node (lf 105015642841239) (lf 6420223625954293252120) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 9372062977818008420398) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 104463537258516) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11074084997) (lf 141304358969537) (lf 11408965674) (lf 11074084997)) (node (lf 1400875) (lf 878304193998700596) (lf 1400875) (lf 1400875)) (node (lf 106115691405471) (lf 864783491727163420) (lf 106115691405471) (lf 106115691405471)) (node (lf 16443580645) (lf 950356288330924052) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988683) (lf 3227955) (lf 936856480001851448) (lf 11610988683)) (node (lf 34637770711055) (lf 100066161770526) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259986953) (lf 6641611579735509680158) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590572) (lf 6494001586253917896712) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253401) (lf 3178861) (lf 1253401) (lf 1253401)) (node (lf 133603213615283) (lf 138550948364346) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071971074416623758) (lf 9150449844055423057960) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727329415221) (lf 8781532961585907662860) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229502117) (lf 13826023502) (lf 125906229502117) (lf 125906229502117)) (node (lf 66524816023607) (lf 9297933715856727310360) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711884953) (lf 9371810779537410097204) (lf 16711884953) (lf 16711884953)) (node (lf 8389615723) (lf 91270471270436) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 11811618864) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 954870336271843392) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551833759) (lf 819754091852234780) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638257863) (lf 116009617260582) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394254614662) (lf 3440955) (lf 140750240088126) (lf 927828394254614662)) (node (lf 131403519221903) (lf 113260972589096) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906181) (lf 6863008537417445982238) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203773485263) (lf 1152996279987929096) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (node (lf 64325255864357) (lf 139651802185806) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 7600878308063751618604) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 1044913185855307790) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 96218610196615) (lf 810737553325326360) (lf 96218610196615) (lf 96218610196615)) (node (lf 94300641436780481776877592) (lf 9150395792063801491480) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1663131) (lf 9298276005921082507318) (lf 1663131) (lf 1663131)) (node (lf 70926889558125) (lf 1153011673150717988) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711701987074490430) (lf 855775192826708006) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 116561319460892) (lf 57728185999399) (lf 57728185999399)) (node (lf 1126004372998078634) (lf 7822284261949826400280) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106994141370981130044981282) (lf 9298276011418640646208) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 3359007) (lf 9445777897618454413360) (lf 110512261243017)) (node (lf 95119232770189) (lf 98966247473176) (lf 95119232770189) (lf 95119232770189)) (node (lf 581699) (lf 927847081589604380) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 15570985064) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108257235091) (lf 3244363) (lf 9002947961154144174142) (lf 117108257235091)) (node (lf 3288719401) (lf 109962840309806) (lf 3288719401) (lf 3288719401)) (node (lf 14027415693) (lf 9150485867354883948574) (lf 14027415693) (lf 14027415693)) (node (lf 8657952817) (lf 6272640659568023879692) (lf 8657952817) (lf 8657952817))) (node (node (lf 104464276177038) (lf 13087473688) (lf 104464276177038) (lf 104464276177038)) (node (lf 31339772796951) (lf 6346391613663047041048) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038938879508502) (lf 9297978763947629002798) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 93468420816916) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 8658083965) (lf 8707800042780114944038) (lf 1089541)) (node (lf 128104984289447) (lf 837761900606865448) (lf 128104984289447) (lf 128104984289447)) (node (lf 34638576148527) (lf 774706000279355420) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 950350790235832332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3326247) (lf 12751192120) (lf 10403045515)) (node (lf 26941189349391) (lf 12482723868) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198343) (lf 9297915704756752678942) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 1099009165123027054) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 3359067) (lf 9445831973799331790956) (lf 3691241495)) (node (lf 32439284441139) (lf 105565330604086) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 6862999535715749363752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111830139851395719213236274) (lf 104463000387596) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 29140078370853) (lf 12215148598) (lf 29140078370853) (lf 29140078370853)) (node (lf 855784546461073558) (lf 7379454317788934766616) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 7600878312461798129716) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955257345633878072) (lf 130851816718356) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13221601413) (lf 17249050817) (lf 107763548586026) (lf 13221601413)) (node (lf 90068884532267570048622626) (lf 900827140072210486) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200686117047) (lf 1134999473395925020) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906676933) (lf 950363984912433172) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794823) (lf 3506485) (lf 1062977062656868408) (lf 43432789794823)) (node (lf 91277957943850287122169870) (lf 113260301500446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135754527527676485877828) (lf 7379481342685233922078) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16980484325) (lf 765686707202113544) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410069) (lf 3408241) (lf 3825410069) (lf 3825410069)) (node (lf 8929061901273753084066) (lf 116561118134336) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448521) (lf 9371846801737359360040) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 90169483231246) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8412490009117514285188) (lf 16643981379) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953542185) (lf 6862972505321892069400) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 9298276004821570879540) (lf 1007709) (lf 1007709)) (node (lf 8255266875) (lf 9445480653445977653284) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 104465416306736) (lf 11208417415)) (node (lf 1417261) (lf 1135014321366990912) (lf 1417261) (lf 1417261)) (node (lf 9371810785588751483038) (lf 927840484519739420) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040911015) (lf 14161362986) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3350935) (lf 140750642741316) (lf 1204243)) (node (lf 105015105904783) (lf 139649252048936) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035209) (lf 9150404802561591132190) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452463) (lf 129751499767816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671579283) (lf 3375485) (lf 10671579283) (lf 10671579283)) (node (lf 11363716797751741530148) (lf 138555109113976) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 102762974708232082422267924) (lf 7822257251347178405932) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664330421) (lf 127552879132686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 127005875364007) (lf 878307490654584856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531963) (lf 7084369463003828371480) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 9298023806540972556346) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227553884) (lf 129753378816036) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 1335429) (lf 141304358985919) (lf 1153012772662345766) (lf 1335429)) (node (lf 57727649128485) (lf 139648916504604) (lf 57727649128485) (lf 57727649128485)) (node (lf 9224227823600260169882) (lf 7822320290746845429784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 9298276015816687157320) (lf 1876163) (lf 1876163))) (node (node (lf 900812294652502150) (lf 3293473) (lf 9445804919216218685488) (lf 900812294652502150)) (node (lf 130304007577765) (lf 109961363914776) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663171) (lf 1117002666804314140) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 17181597824) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117110136316053) (lf 3440975) (lf 9445831948510564352062) (lf 117110136316053)) (node (lf 4362477609) (lf 138550143057966) (lf 4362477609) (lf 4362477609)) (node (lf 15906513093) (lf 9150539910550412492830) (lf 15906513093) (lf 15906513093)) (node (lf 7315726385) (lf 765688906225369100) (lf 7315726385) (lf 7315726385))) (node (node (lf 4362330137) (lf 10603487262) (lf 4362330137) (lf 4362330137)) (node (lf 30239992635415) (lf 6862900447727854010392) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777815) (lf 9371783754641110941742) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 801722101290909716) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 8658083905) (lf 9445804913718660546598) (lf 1409392645)) (node (lf 128104447385737) (lf 878304193461829676) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216705583) (lf 837756396002066460) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 1044951121422778380) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3309867) (lf 15838576696) (lf 13624500363)) (node (lf 61026184060967) (lf 14227767324) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512007) (lf 6715389548831227346974) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 81372987424776) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893319) (lf 3318163) (lf 10268893319) (lf 10268893319)) (node (lf 92484965266054652776169490) (lf 136351656640566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967751) (lf 9297969753449839362088) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846348531) (lf 129751768203276) (lf 16846348531) (lf 16846348531))) (node (node (lf 88255274414891845003001860) (lf 12482797626) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1107989974220062870) (lf 9371702677753190219800) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368585) (lf 7084387492795500675124) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283625) (lf 9445615752638705991700) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 7231862348606289805445) (lf 3195139) (lf 130853293113386) (lf 7231862348606289805445)) (node (lf 96218878664843) (lf 1144021519950659638) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911309487) (lf 1135001672419213340) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369543845) (lf 950357388916310052) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 3424567) (lf 1153052355081388088) (lf 96217938911371)) (node (lf 105015240155307) (lf 139648580960286) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485877768) (lf 9371729702649489375262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1135037413930598572) (lf 8560081958509419560968) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 3359091) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 113263120072776) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 9298275998224501112872) (lf 696403) (lf 696403)) (node (lf 112434528969722038816768052) (lf 8707610878401625505806) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 30239724216359) (lf 16912449603) (lf 30239724216359) (lf 30239724216359)) (node (lf 66524279119913) (lf 9150368770466037219352) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007691) (lf 9297996782744185028662) (lf 1007691) (lf 1007691)) (node (lf 16980598971) (lf 792723698129174564) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 130853695766576) (lf 40134926082057)) (node (lf 24741897609229) (lf 1135017070347386952) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362592313) (lf 1144013269854748700) (lf 4362592313) (lf 4362592313)) (node (lf 1908841) (lf 14161428530) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3473729) (lf 134154378182736) (lf 12013707411)) (node (lf 131404458746023) (lf 102266124582956) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 7379535385880762466334) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1144045712696983726) (lf 8560226073697495678984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12550627467) (lf 3473789) (lf 12550627467) (lf 12550627467)) (node (lf 99517816152213) (lf 756688302966538264) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070630109380) (lf 9371873825534146887724) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9298276040563618382004) (lf 140747018862606) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8486285992611741450374) (lf 1116999920173121560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11585104751532957909018) (lf 9150404799263056248856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778271) (lf 9298086856935755857978) (lf 778271) (lf 778271)) (node (lf 141304224768237) (lf 9445615761434799013924) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1335431) (lf 140204310388927) (lf 127554489745446) (lf 1335431)) (node (lf 31339370061833) (lf 878301993499017246) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356244511) (lf 9298086838244058185752) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 950350789967396872) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3260709) (lf 1153019369732112434) (lf 2885787659)) (node (lf 1062946280693907620) (lf 138548666662936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295834821) (lf 1135043453861691420) (lf 14295834821) (lf 14295834821)) (node (lf 1925227) (lf 1062965523690389572) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813074) (lf 3391829) (lf 8781695128555888640080) (lf 954862087250813074)) (node (lf 106114751783081) (lf 105565196386356) (lf 106114751783081) (lf 106114751783081)) (node (lf 129756332376260) (lf 9372080983420424912926) (lf 129756332376260) (lf 129756332376260)) (node (lf 8657903665) (lf 8560054939110678544396) (lf 8657903665) (lf 8657903665))) (node (node (lf 319523) (lf 11275624488) (lf 319523) (lf 319523)) (node (lf 93696104703966975552176150) (lf 7822131139562495524888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023623) (lf 9371810776238875213870) (lf 2023623) (lf 2023623)) (node (lf 70926621122617) (lf 9932570644) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 4630683653) (lf 8658034753) (lf 801734195918815274) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 819750794189783086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216672799) (lf 1144001175226662940) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 950363984509779982) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206980094170578948) (lf 3178801) (lf 1044939574134423608) (lf 1206980094170578948)) (node (lf 25841409253391) (lf 92369580261406) (lf 25841409253391) (lf 25841409253391)) (node (lf 8486430125394151096454) (lf 7822194193255813709854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 6493992579054663139336) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3309923) (lf 10671546503) (lf 10671546503)) (node (lf 102816619602099) (lf 109963645616186) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 9297978760649094119464) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 7674701295563557027852) (lf 2007157) (lf 2007157))) (node (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (node (lf 31339772813337) (lf 6862963498122637312024) (lf 31339772813337) (lf 31339772813337)) (node (lf 2040025) (lf 7379562419573154644020) (lf 2040025) (lf 2040025)) (node (lf 1153058410315186392) (lf 9445804903823055896596) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 8781695107665167712298) (lf 2617368583)) (node (lf 102816082649227) (lf 1144016570873266234) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200551866543) (lf 927837185984806940) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274535) (lf 1062965521542905892) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955783) (lf 3277113) (lf 127556100358206) (lf 113810124955783)) (node (lf 97318524477583) (lf 100066832859176) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 7822230222052832739358) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735119) (lf 936823494652919816) (lf 8523735119) (lf 8523735119))) (node (node (lf 118757524684948) (lf 3408249) (lf 118757524684948) (lf 118757524684948)) (node (lf 29140480991253) (lf 139651399532616) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 6862999537914772619308) (lf 1728707) (lf 1728707)) (node (lf 134706483601589) (lf 8560081961807954444302) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88859811084653856798556166) (lf 17046683715) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66524816023577) (lf 6862999526919656341528) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728715) (lf 9371810780636921724982) (lf 1728715) (lf 1728715)) (node (lf 16846315707) (lf 97867541135396) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9740205152083657170950) (lf 3277077) (lf 9002866888664269963312) (lf 9740205152083657170950)) (node (lf 59926672416805) (lf 1144030866671910996) (lf 59926672416805) (lf 59926672416805)) (node (lf 141300197744817) (lf 1135007169977434140) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032777) (lf 127557509644344) (lf 8121032777) (lf 8121032777))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 140753058660456) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 116559775957036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 9297996769550045495326) (lf 1663051) (lf 1663051)) (node (lf 7449976937) (lf 6124958620587021942796) (lf 7449976937) (lf 7449976937))) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (node (lf 99517749035156) (lf 837753097467166744) (lf 99517749035156) (lf 99517749035156)) (node (lf 1098995421161226388) (lf 9372062976718496792620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 8781713106670514438158) (lf 2023543) (lf 2023543))) (node (node (lf 26940786663461) (lf 107212987154460) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911276715) (lf 7379535382582227583000) (lf 105015911276715) (lf 105015911276715)) (node (lf 2097368) (lf 9150485886046581620800) (lf 2097368) (lf 2097368)) (node (lf 140754468946164) (lf 6567806593440074252326) (lf 140754468946164) (lf 140754468946164)))))) (node (node (node (node (node (lf 155653) (lf 115457138711704186634747998) (lf 8707655927592038826022) (lf 155653)) (node (lf 26940786663433) (lf 107215269134364) (lf 26940786663433) (lf 26940786663433)) (node (lf 102816351084699) (lf 9371783742546483036184) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 9150539929242110165056) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3391773) (lf 8707908134668730171440) (lf 92919001325701)) (node (lf 97318390292645) (lf 92369177608216) (lf 97318390292645) (lf 97318390292645)) (node (lf 140750441922736) (lf 1135009369000722460) (lf 140750441922736) (lf 140750441922736)) (node (lf 136904835915977) (lf 14161526846) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801187861) (lf 3424585) (lf 140753863966836) (lf 46732801187861)) (node (lf 35737416622125) (lf 100067235512366) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893197963) (lf 9150449838557864919070) (lf 13893197963) (lf 13893197963)) (node (lf 7449944145) (lf 6493992581253686394892) (lf 7449944145) (lf 7449944145))) (node (node (lf 87421510402190) (lf 3539327) (lf 87421510402190) (lf 87421510402190)) (node (lf 134152566636692) (lf 1116976278524887064) (lf 134152566636692) (lf 134152566636692)) (node (lf 974919) (lf 6863008546213539004462) (lf 974919) (lf 974919)) (node (lf 17114800375) (lf 91269397528596) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335443) (lf 1148555360443678910) (lf 8781505954281794551846) (lf 1335443)) (node (lf 92919941079177) (lf 1135014319085289502) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356146207) (lf 9372062965723380514840) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990851) (lf 950363984107126792) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3227943) (lf 134152364916786) (lf 10403029131)) (node (lf 1433647) (lf 11677319196) (lf 1433647) (lf 1433647)) (node (lf 14295801989) (lf 7084306415907579953182) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 1153049056546455635) (lf 7181262891) (lf 7181262891))) (node (node (lf 2080579607) (lf 3408215) (lf 9445804950002544263272) (lf 2080579607)) (node (lf 105564995961000) (lf 138550545711156) (lf 105564995961000) (lf 105564995961000)) (node (lf 61028331806735) (lf 7600842277067709333544) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380159482652917808) (lf 97865930522636) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1400995) (lf 13087653934) (lf 1400995) (lf 1400995)) (node (lf 135802505322675) (lf 6641584554839210524696) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 9372080992216517935150) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 107762072190996) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13221568645) (lf 17249067201) (lf 1044928579018096682) (lf 13221568645)) (node (lf 32438747504683) (lf 837769597188259894) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200686117051) (lf 900812289282998300) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638241477) (lf 950357387842568212) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988677) (lf 3309875) (lf 1153029265336860728) (lf 11610988677)) (node (lf 61027123585063) (lf 102265185058846) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729796874309) (lf 6715398556030482104350) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484331) (lf 747672308692598792) (lf 16980484331) (lf 16980484331))) (node (node (lf 1677910025) (lf 3244397) (lf 1677910025) (lf 1677910025)) (node (lf 102816619585683) (lf 139650460008506) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071970524325265550) (lf 7600959370658021179432) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727597867093) (lf 9002893890470824935436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125906229436549) (lf 14228414548) (lf 125906229436549) (lf 125906229436549)) (node (lf 31339772715033) (lf 9371720692151699734552) (lf 31339772715033) (lf 31339772715033)) (node (lf 778333) (lf 9150485879449511854132) (lf 778333) (lf 778333)) (node (lf 8389615675) (lf 7674593222366639472676) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 1044931877552980016) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 1116998271643877440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551768223) (lf 837768490630152220) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638257831) (lf 14161330214) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837190347636870) (lf 3473723) (lf 127556503011396) (lf 927837190347636870)) (node (lf 105015105904807) (lf 116559507521576) (lf 105015105904807) (lf 105015105904807)) (node (lf 128106595131529) (lf 7084369466302363254814) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 104462731952136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080612379) (lf 3539321) (lf 2080612379) (lf 2080612379)) (node (lf 64325255864341) (lf 136353669906516) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 7822239236948668891180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641074869) (lf 1098956382189060110) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100616656707719) (lf 819744752580083736) (lf 100616656707719) (lf 100616656707719)) (node (lf 94300641405253634983526424) (lf 9297969744653746339864) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2056347) (lf 9372062982216054931510) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672658419804) (lf 104464611000356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 936839987327336486) (lf 1106053)) (node (lf 57727112241161) (lf 136350381572124) (lf 57727112241161) (lf 57727112241161)) (node (lf 1126004372998078618) (lf 9150449835259330035736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 9372062987713613070400) (lf 1892581) (lf 1892581))) (node (node (lf 756688309476966532) (lf 3473695) (lf 8781713125362212110384) (lf 756688309476966532)) (node (lf 130303739125925) (lf 100065759117336) (lf 130303739125925) (lf 130303739125925)) (node (lf 614467) (lf 954868679756480540) (lf 614467) (lf 614467)) (node (lf 128108474212521) (lf 15839420524) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136283283) (lf 3293515) (lf 9003056047545201262654) (lf 117110136283283)) (node (lf 4362477615) (lf 113261375242286) (lf 4362477615) (lf 4362477615)) (node (lf 15906463941) (lf 9298059819944828796958) (lf 15906463941) (lf 15906463941)) (node (lf 7449747505) (lf 91268860657676) (lf 7449747505) (lf 7449747505))) (node (node (lf 855771350710796430) (lf 1335324) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638441930791) (lf 6420178589958019465240) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777875) (lf 7084387489496965791790) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 9002776801278559600660) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 70927023841345) (lf 9002947947960004640806) (lf 872488965)) (node (lf 128104447402121) (lf 810742501865848876) (lf 128104447402121) (lf 128104447402121)) (node (lf 34638576148511) (lf 783713199668314140) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 950357387305697292) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3162411) (lf 13153894456) (lf 11476787339)) (node (lf 61026184060971) (lf 12885426204) (lf 61026184060971) (lf 61026184060971)) (node (lf 6912811079) (lf 9371702681051725103134) (lf 6912811079) (lf 6912811079)) (node (lf 15906726059) (lf 76974940848136) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691175943) (lf 3391835) (lf 9445831974898843418734) (lf 3691175943)) (node (lf 30240126951443) (lf 109963377180726) (lf 30240126951443) (lf 30240126951443)) (node (lf 100949364644900102929465358) (lf 7084360464600666636328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 88253503491431971867082756) (lf 12214362166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1107989974220161190) (lf 7600815246673852039192) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 9150404814656219037748) (lf 5973286937) (lf 5973286937)) (node (lf 141303956300021) (lf 134150351650836) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 11074183301) (lf 17249018049) (lf 114360618450986) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 954863187500105782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691307167) (lf 1144006672784883740) (lf 106115691307167) (lf 106115691307167)) (node (lf 15906676901) (lf 950367283447365652) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863667727) (lf 3522869) (lf 1071984262045827128) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 116558836432926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135164195684672269221896) (lf 7600842271570151194654) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104127590573) (lf 93467615510536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 3457393) (lf 31337759285257) (lf 31337759285257)) (node (lf 8929043885775664726162) (lf 136352327729216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712335) (lf 9150512894450206359592) (lf 1712335) (lf 1712335)) (node (lf 68727329300565) (lf 8781388847497343172622) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8412526037914533249156) (lf 16644595832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35737953542169) (lf 7084333434206809341976) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 9372062981116543303732) (lf 761883) (lf 761883)) (node (lf 17114833147) (lf 6494019616045590200356) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 107763951239216) (lf 13356032135)) (node (lf 26941055131685) (lf 1144019869408149568) (lf 26941055131685) (lf 26941055131685)) (node (lf 9371810785588483047582) (lf 954862082686615580) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577781927) (lf 116010288349232) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3375425) (lf 127557308317776) (lf 3422724115)) (node (lf 131404458746027) (lf 95669054717996) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107668906121) (lf 9297978755151535980574) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407143362735) (lf 130851011411976) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671579275) (lf 3391869) (lf 10671579275) (lf 10671579275)) (node (lf 11363716797751741530132) (lf 139654620758136) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726246480931749908) (lf 9150422824656682041388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134705544077493) (lf 129751902421006) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005875298439) (lf 900827138058944536) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576115755) (lf 7379517368183718068248) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369885) (lf 9371810782835944980538) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 130852890460196) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1597573) (lf 141304358953199) (lf 104464745218086) (lf 1597573)) (node (lf 31338833158153) (lf 139651063988252) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564735) (lf 9150485864056349065240) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 9372081009808703979598) (lf 1876131) (lf 1876131))) (node (node (lf 900812294652502148) (lf 3178789) (lf 11945836594) (lf 900812294652502148)) (node (lf 130304007577741) (lf 113259898847256) (lf 130304007577741) (lf 130304007577741)) (node (lf 1613893) (lf 1144024264971190300) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 1044951124778221630) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283269) (lf 3457359) (lf 9445777908613570691140) (lf 117110136283269)) (node (lf 11215908654132681343016) (lf 139649654702126) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027366541) (lf 9298113863140357341214) (lf 14027366541) (lf 14027366541)) (node (lf 8657936433) (lf 93467883945996) (lf 8657936433) (lf 8657936433))) (node (node (lf 4362313753) (lf 10940039198) (lf 4362313753) (lf 4362313753)) (node (lf 93694038668630720082395158) (lf 7084261376612771282968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728711) (lf 7600923345159537033262) (lf 1728711) (lf 1728711)) (node (lf 9372063017957968363702) (lf 97866467393556) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2483134469) (lf 8658067577) (lf 792726996664057898) (lf 2483134469)) (node (lf 128104984289417) (lf 1116987276527599660) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823216705567) (lf 900806791724777500) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852630117) (lf 1098994316951322636) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3326251) (lf 15972810808) (lf 7453250302387237781643)) (node (lf 61027123601455) (lf 16643981340) (lf 61027123601455) (lf 61027123601455)) (node (lf 15503843527) (lf 6862963501421172195358) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 8559955857719852957704) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282175639) (lf 3514795) (lf 12282175639) (lf 12282175639)) (node (lf 92487031319406406334308386) (lf 138550679928886) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858267791) (lf 9371756729744811786280) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 130851279847436) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414894044026257412) (lf 13087752250) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9076653868811560468630) (lf 6420241640352802766872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 7600896326860307644468) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315284712) (lf 9003056024455457079316) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1105927) (lf 3227907) (lf 134151828045866) (lf 1105927)) (node (lf 129204361732267) (lf 878307492936286266) (lf 129204361732267) (lf 129204361732267)) (node (lf 105015911309471) (lf 810743593928343580) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074085041038983332) (lf 116009483042852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113810124955787) (lf 3522871) (lf 1153055653616320568) (lf 113810124955787)) (node (lf 97318524510351) (lf 94569274638376) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485861384) (lf 6715425577628246376478) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 97865662087176) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 3178869) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339638579237) (lf 116561655005256) (lf 31339638579237) (lf 31339638579237)) (node (lf 680003) (lf 9372062974519473537064) (lf 680003) (lf 680003)) (node (lf 136905641320661) (lf 93468018163726) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 56628540203047) (lf 16913031292) (lf 56628540203047) (lf 56628540203047)) (node (lf 66524279119897) (lf 9297942723055982067736) (lf 66524279119897) (lf 66524279119897)) (node (lf 614427) (lf 9371783759039157452854) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 96768029491236) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9740061028098481635332) (lf 3211535) (lf 134152230699056) (lf 9740061028098481635332)) (node (lf 59926403964965) (lf 1144024269602144328) (lf 59926403964965) (lf 59926403964965)) (node (lf 4362592305) (lf 837769590141796380) (lf 4362592305) (lf 4362592305)) (node (lf 8121032807) (lf 1071972721737187378) (lf 8121032807) (lf 8121032807))) (node (node (lf 10403111059) (lf 3522881) (lf 129757942218856) (lf 10403111059)) (node (lf 131403384938639) (lf 105564659515436) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 7600896314765679738910) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1076488969238724782) (lf 9445777875628221857800) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 837756402512576650) (lf 3506557) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 134702322573477) (lf 783709901133414424) (lf 134702322573477) (lf 134702322573477)) (node (lf 972894631594852500) (lf 9150539918246993887276) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9150688575524852891828) (lf 8781505941087655018510) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8486322021408760414342) (lf 1135014318682636312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11585104751532957843482) (lf 9297978751853001097240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248755921) (lf 9371873833230728282170) (lf 17248755921) (lf 17248755921)) (node (lf 139105067245805) (lf 8560226089090658467876) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1597575) (lf 1153061709118619886) (lf 129753513033766) (lf 1597575)) (node (lf 57728186064937) (lf 864780749256523806) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823350956091) (lf 9150539907251877609496) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 950356287525617672) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3309861) (lf 104465550524466) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 139648178307096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490495621) (lf 1144050653250650140) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 1062977069569114216) (lf 7315742795) (lf 7315742795))) (node (node (lf 7822230218758660702340) (lf 3424597) (lf 8781713142954398154832) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 109963242962996) (lf 106114751766697) (lf 106114751766697)) (node (lf 114362766885004) (lf 9150359772062875484200) (lf 114362766885004) (lf 114362766885004)) (node (lf 7047094321) (lf 8707628891700623392780) (lf 7047094321) (lf 7047094321))) (node (node (lf 352291) (lf 13087604776) (lf 352291) (lf 352291)) (node (lf 93696104730989123407757334) (lf 9150296712871999160344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1630359) (lf 9371846805035894243374) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 1062930883168108564) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630814725) (lf 17249067261) (lf 97867943788586) (lf 4630814725)) (node (lf 1044928033423917192) (lf 837765199141748782) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 69823216607263) (lf 810740295393411100) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564517) (lf 1071972719321268238) (lf 7852564517) (lf 7852564517))) (node (node (lf 1206988890263601156) (lf 3211569) (lf 1062953972912341048) (lf 1206988890263601156)) (node (lf 61026049810471) (lf 94568603549726) (lf 61026049810471) (lf 61026049810471)) (node (lf 1646665) (lf 9150359766565317345310) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 90169080578056) (lf 8389501035) (lf 8389501035))) (node (node (lf 12282224791) (lf 3342691) (lf 12282224791) (lf 12282224791)) (node (lf 100617462112403) (lf 113262180548666) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071971074416656582) (lf 9371765736944066543656) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 66528306159701) (lf 8560145011103226118156) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 99517145063557) (lf 13423108168) (lf 99517145063557) (lf 99517145063557)) (node (lf 66524279136309) (lf 7600833261072361553944) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777817) (lf 7822284277342989189172) (lf 1777817) (lf 1777817)) (node (lf 1153058410180968664) (lf 9445831925420820168724) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9003056036550084984874) (lf 9597689991)) (node (lf 129205167055019) (lf 1144021520219095098) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551866527) (lf 1116988373152940060) (lf 140200551866527) (lf 140200551866527)) (node (lf 7449927719) (lf 1071972720797663268) (lf 7449927719) (lf 7449927719))) (node (node (lf 113811198697607) (lf 3309881) (lf 129755123646526) (lf 113811198697607)) (node (lf 131403519221927) (lf 102265856147496) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 9150395795362336374814) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735087) (lf 1044909887320424456) (lf 8523735087) (lf 8523735087))) (node (node (lf 972861642219094152) (lf 3424633) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64324987412517) (lf 116562057658446) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 7822230229749414133804) (lf 1990867) (lf 1990867)) (node (lf 139104933028053) (lf 8707655914397899292686) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88859811120682653817520134) (lf 17047249022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 66524279021593) (lf 7084360455804573614104) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056403) (lf 9150485880549023481910) (lf 2056403) (lf 2056403)) (node (lf 16846250171) (lf 9445534696641506197540) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205152083657170948) (lf 3375385) (lf 9445588746434104508464) (lf 9740205152083657170948)) (node (lf 59926672416781) (lf 1135043458626453624) (lf 59926672416781) (lf 59926672416781)) (node (lf 12953567408) (lf 1144014369366392860) (lf 12953567408) (lf 12953567408)) (node (lf 8121032745) (lf 127550328922168) (lf 8121032745) (lf 8121032745))) (node (node (lf 1220629) (lf 3227973) (lf 130857722298476) (lf 1220629)) (node (lf 8781505959783715651726) (lf 136350985551916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12175328513094792527882) (lf 9371783745845017919518) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657952877) (lf 78074720927756) (lf 8657952877) (lf 8657952877))) (node (node (lf 4228112399) (lf 3408255) (lf 4228112399) (lf 4228112399)) (node (lf 134152566751396) (lf 864774695634042904) (lf 134152566751396) (lf 134152566751396)) (node (lf 729171) (lf 6715425586424339398702) (lf 729171) (lf 729171)) (node (lf 8523817079) (lf 9445804900524521013262) (lf 8523817079) (lf 8523817079))) (node (node (lf 31338833174565) (lf 100066497314844) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911276699) (lf 7600896311467144855576) (lf 105015911276699) (lf 105015911276699)) (node (lf 2097360) (lf 9371846814931498893376) (lf 2097360) (lf 2097360)) (node (lf 140754468946156) (lf 93469628776486) (lf 140754468946156) (lf 140754468946156)))))) (node (node (node (node (node (lf 90119) (lf 115457138711704186634616894) (lf 97867675353126) (lf 90119)) (node (lf 57727649128487) (lf 109964249595932) (lf 57727649128487) (lf 57727649128487)) (node (lf 138001260109995) (lf 7379562404179991855128) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 9298113881832055013440) (lf 942187) (lf 942187))) (node (node (lf 110511187370117) (lf 3490077) (lf 8781695110963702595632) (lf 110511187370117)) (node (lf 97318390292621) (lf 94568200896536) (lf 97318390292621) (lf 97318390292621)) (node (lf 17181450416) (lf 1144016568389681180) (lf 17181450416) (lf 17181450416)) (node (lf 136904835915945) (lf 14161576004) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83417800140907063963435012) (lf 3457353) (lf 7674728344649111994430) (lf 83417800140907063963435012)) (node (lf 3288719405) (lf 102266258800686) (lf 3288719405) (lf 3288719405)) (node (lf 14027415749) (lf 9298023791147809767454) (lf 14027415749) (lf 14027415749)) (node (lf 7449944113) (lf 90169349013516) (lf 7449944113) (lf 7449944113))) (node (node (lf 104464276209814) (lf 10939990040) (lf 104464276209814) (lf 104464276209814)) (node (lf 1499191) (lf 1134990677302804504) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 7084369475098456277038) (lf 581655) (lf 581655)) (node (lf 16712130791) (lf 6567806583544469602324) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 2105473) (lf 7674728331454972461094) (lf 1597587)) (node (lf 128104447402149) (lf 1144001175226703902) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956079) (lf 9372080980121890029592) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990819) (lf 1044951121154342920) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3260711) (lf 140749434781746) (lf 11476770955)) (node (lf 26941189349415) (lf 12080021532) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670170696942895236) (lf 7379454321087469649950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 1071986467847127148) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 3424599) (lf 9445831971600308535400) (lf 3691192343)) (node (lf 105564995944616) (lf 139650057355316) (lf 105564995944616) (lf 105564995944616)) (node (lf 43435743043599) (lf 9371729708147047514152) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380158383141290032) (lf 9395699724) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 1466531) (lf 12080930868) (lf 1466531) (lf 1466531)) (node (lf 105015642742935) (lf 6715371531134182948888) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 6863008549512073887796) (lf 8120901717) (lf 8120901717)) (node (lf 113643491687329514818043960) (lf 127553281785876) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10000375941) (lf 17249050873) (lf 1098971775351849002) (lf 10000375941)) (node (lf 32438747488267) (lf 878304194132918326) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115691372719) (lf 927833887449874460) (lf 106115691372719) (lf 106115691372719)) (node (lf 15638241445) (lf 116008409301012) (lf 15638241445) (lf 15638241445))) (node (node (lf 94567463469188) (lf 3391797) (lf 1044949469739221048) (lf 94567463469188)) (node (lf 61026049777679) (lf 105563719991326) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 6862972508620426952734) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 91268592222216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825410071) (lf 3285391) (lf 3825410071) (lf 3825410071)) (node (lf 133603213631667) (lf 109964048269376) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 9150485872852442087464) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 8781695091172493295628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6641602578041397330052) (lf 14228676692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 66524279136297) (lf 6641611576436974796824) (lf 66524279136297) (lf 66524279136297)) (node (lf 761939) (lf 9298059832039456702516) (lf 761939) (lf 761939)) (node (lf 8523833403) (lf 8560036937906308562980) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 3260681) (lf 1062946276330897456) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 1116999922857476160) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9371810785588751548590) (lf 864790088797028380) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16577847527) (lf 1044951123167608870) (lf 16577847527) (lf 16577847527))) (node (node (lf 927837191354310794) (lf 3506491) (lf 129755526299716) (lf 927837191354310794)) (node (lf 96218744414351) (lf 136350717116456) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668971721) (lf 7379517371482252951582) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407411798191) (lf 114358336749576) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 3959660571) (lf 3187075) (lf 3959660571) (lf 3959660571)) (node (lf 64324987297813) (lf 138552693194836) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 9150404810258172526636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 104463134605326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005875314855) (lf 878301993096364056) (lf 127005875314855) (lf 127005875314855)) (node (lf 94300641436780481776779288) (lf 9371756720948718764056) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 137453047988378) (lf 9372080996614564446262) (lf 137453047988378) (lf 137453047988378)) (node (lf 14020102025499227619436) (lf 114360215797796) (lf 14020102025499227619436) (lf 14020102025499227619436))))) (node (node (node (node (lf 1138821) (lf 141304358985975) (lf 1044926379994841126) (lf 1138821)) (node (lf 31339370061861) (lf 136352529055772) (lf 31339370061861) (lf 31339370061861)) (node (lf 1126004372998013082) (lf 9298023787849274884120) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 9372081002112122585152) (lf 1925349) (lf 1925349))) (node (node (lf 900803497552822404) (lf 3490079) (lf 9003074054247129382960) (lf 900803497552822404)) (node (lf 130303739125901) (lf 102264782405656) (lf 130303739125901) (lf 130303739125901)) (node (lf 1614019) (lf 1116998268757737500) (lf 1614019) (lf 1614019)) (node (lf 136904835670185) (lf 15973638254) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190661) (lf 3359055) (lf 9003083069142965534782) (lf 99516071190661)) (node (lf 3288703017) (lf 116559910174766) (lf 3288703017) (lf 3288703017)) (node (lf 13624713357) (lf 9298086841542593069086) (lf 13624713357) (lf 13624713357)) (node (lf 8657936489) (lf 8781397853597086302220) (lf 8657936489) (lf 8657936489))) (node (node (lf 2080612377) (lf 548892) (lf 2080612377) (lf 2080612377)) (node (lf 34638307680295) (lf 6641539518842936737816) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 7600896323561772761134) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 96766955749396) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483101701) (lf 8658083961) (lf 8781713119864653971494) (lf 2483101701)) (node (lf 97318121808009) (lf 819749701120606252) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823216705591) (lf 810734797835190300) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852597349) (lf 116007872430092) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3195179) (lf 13959299128) (lf 13624270987)) (node (lf 34637904994343) (lf 13422362652) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893181639) (lf 6420241643651337650206) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 639585917635510280) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 3440987) (lf 10268893331) (lf 10268893331)) (node (lf 63225610018867) (lf 113261912113206) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644900102929432590) (lf 7379508369780556333096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 114358605185036) (lf 16846332147) (lf 16846332147))) (node (node (lf 88255274414894044227608610) (lf 13087719478) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1107989974220161174) (lf 7822176175558769311768) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 9297978767246163886132) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 140747421515796) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221666949) (lf 1157564759124410560) (lf 127554758180906) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 954870335600754742) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200686117039) (lf 819749693805658140) (lf 140200686117039) (lf 140200686117039)) (node (lf 16443547845) (lf 1044951121959649300) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879698046982) (lf 3359031) (lf 1099005860212703288) (lf 9961448981879698046982)) (node (lf 91277957943849737030778894) (lf 136350046027806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 99135754491495030974873608) (lf 9150368773764572102686) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676909) (lf 792708304966385672) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410057) (lf 3482023) (lf 3825410057) (lf 3825410057)) (node (lf 8929061900174174208146) (lf 138551351017536) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027448521) (lf 9298086847040151207976) (lf 14027448521) (lf 14027448521)) (node (lf 68727329300533) (lf 9445471634152094990350) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8412526040113556504708) (lf 16912449571) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 66524816023605) (lf 7600842268271616311320) (lf 66524816023605) (lf 66524816023605)) (node (lf 680011) (lf 7084387493895012302902) (lf 680011) (lf 680011)) (node (lf 16980599027) (lf 93469494558756) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7305658333200028598407) (lf 3195149) (lf 127555160834096) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 1144021520621748288) (lf 26941055131661) (lf 26941055131661)) (node (lf 9371806279240076607646) (lf 1116991671687872540) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15503777959) (lf 14161412144) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3408193) (lf 129756331606096) (lf 10134659219)) (node (lf 131403384971407) (lf 98967589650476) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769540) (lf 9371765731446508404766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773255855) (lf 134149546344456) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12550660251) (lf 3416479) (lf 12550660251) (lf 12550660251)) (node (lf 11363716796102272647188) (lf 139654889193596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134704738771141) (lf 9371783753541599313964) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513108) (lf 130851414065166) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6715398561535624495238) (lf 954852741401444376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11584834533905444192282) (lf 7600878297068635340824) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778319) (lf 9150485882748046737466) (lf 778319) (lf 778319)) (node (lf 14020102025498824900700) (lf 134151425392676) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 1138823) (lf 141304358887615) (lf 107763280150566) (lf 1138823)) (node (lf 57728185999397) (lf 810737553727979550) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356244535) (lf 9371846792941266337816) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 9372081032898448162936) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3195173) (lf 1044932977064607794) (lf 1138699)) (node (lf 130303739076749) (lf 116558433779736) (lf 130303739076749) (lf 130303739076749)) (node (lf 11953940559313576148996) (lf 1144027563506122780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129196200) (lf 1062965523287736382) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 810731505810817156) (lf 3490127) (lf 8781713136357328388164) (lf 810731505810817156)) (node (lf 97318524526761) (lf 100067638165556) (lf 97318524526761) (lf 97318524526761)) (node (lf 15906513037) (lf 9298275992726942973982) (lf 15906513037) (lf 15906513037)) (node (lf 7315529777) (lf 7010528436916257636364) (lf 7315529777) (lf 7315529777))) (node (node (lf 158333969612824) (lf 10603749406) (lf 158333969612824) (lf 158333969612824)) (node (lf 93696104730989123407855654) (lf 7379409281792660979736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023635) (lf 9150449847353957941294) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 70926889590849) (lf 96768432144426) (lf 4630618117)) (node (lf 792726454291169416) (lf 1116999921515298860) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 34638307647519) (lf 954849988058529820) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 950340894765252622) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3457325) (lf 16375513144) (lf 1155085)) (node (lf 61026184060943) (lf 16912449564) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165191) (lf 7379472335485979164702) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 8707529810309797806088) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546515) (lf 3162467) (lf 10671546515) (lf 10671546515)) (node (lf 92487031301390908245950482) (lf 139650191573046) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 6863008542915004121128) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 134149814779916) (lf 16846315699) (lf 16846315699))) (node (node (lf 99517413531813) (lf 12886237248) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737953558581) (lf 6641602569237720039448) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368537) (lf 9297996781644673400884) (lf 14564368537) (lf 14564368537)) (node (lf 1153058410315284696) (lf 9445777882225291624468) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 140748897910826) (lf 1006706695)) (node (lf 102815948431499) (lf 954870335869190202) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551866551) (lf 819750793317302300) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892455) (lf 14161313828) (lf 1892455) (lf 1892455))) (node (node (lf 113811198697611) (lf 3178809) (lf 107764890763326) (lf 113811198697611)) (node (lf 131403519221931) (lf 95668786282536) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147973) (lf 6862999530218191224862) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735143) (lf 9127264264) (lf 8523735143) (lf 8523735143))) (node (node (lf 84122707067016) (lf 3252619) (lf 84122707067016) (lf 84122707067016)) (node (lf 31339638579221) (lf 136352864600136) (lf 31339638579221) (lf 31339638579221)) (node (lf 942163) (lf 9372080988917983051816) (lf 942163) (lf 942163)) (node (lf 139104664576213) (lf 8781415869095107444750) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88858040197222780681601030) (lf 17046683683) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35737953443865) (lf 9371729699350954491928) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007643) (lf 9150449851752004452406) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 8560081973902582349860) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205152082650513412) (lf 3293455) (lf 140749300564016) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 1117009268907638868) (lf 59926403964941) (lf 59926403964941)) (node (lf 4362543153) (lf 864791188308672540) (lf 4362543153) (lf 4362543153)) (node (lf 7047274569) (lf 1728568) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013723795) (lf 3547567) (lf 130857453863016) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 109962706092076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769480) (lf 7822257243650597011486) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696787118) (lf 8781713103371979554824) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1946329101) (lf 3539325) (lf 1946329101) (lf 1946329101)) (node (lf 134702322573461) (lf 810731499300290584) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098997070630109332) (lf 9371900847131911159852) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9298262528114529304756) (lf 8781695092272004923406) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8486322024707295297670) (lf 1144003925751349272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11585104749883086422042) (lf 9371765728147973521432) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17181638864) (lf 9298276008120105762874) (lf 17181638864) (lf 17181638864)) (node (lf 141304224719085) (lf 9445777891021384646692) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204363) (lf 1153061709118619838) (lf 130853024677926) (lf 1204363)) (node (lf 57727649128457) (lf 878307491057238046) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356211759) (lf 9298113859841822457880) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 950357387037261832) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 3326245) (lf 127555295051826) (lf 5033287691)) (node (lf 1062946280693907596) (lf 10603446300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 125908377215173) (lf 1144052852273938460) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742763) (lf 1071984262045827155) (lf 7315742763) (lf 7315742763))) (node (node (lf 954862087049461892) (lf 3490133) (lf 8781713156148537688168) (lf 954862087049461892)) (node (lf 864788446912544936) (lf 113261777895476) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 129756332376204) (lf 6641611585233067819048) (lf 129756332376204) (lf 129756332376204)) (node (lf 13577380159482921549904) (lf 8781415867995595816972) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 417827) (lf 11544059948) (lf 417827) (lf 417827)) (node (lf 93696104730988573316399126) (lf 9297870665461944008728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2023575) (lf 9298086850338686091310) (lf 2023575) (lf 2023575)) (node (lf 70926621024313) (lf 1098959680723943444) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 9463472261) (lf 141304359002305) (lf 7010564482205951082538) (lf 9463472261)) (node (lf 1044931881915957384) (lf 1135014320159031342) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 106115691405495) (lf 819747494782369820) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778560549) (lf 950349691261059092) (lf 6778560549) (lf 6778560549))) (node (node (lf 1206988891270258698) (lf 3162419) (lf 1071961172301299768) (lf 1206988891270258698)) (node (lf 34637770743823) (lf 95668115193886) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729259987013) (lf 9297933719155262193694) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501029) (lf 8560027915313891016712) (lf 8389501029) (lf 8389501029))) (node (node (lf 12282159239) (lf 3211625) (lf 12282159239) (lf 12282159239)) (node (lf 133602945179827) (lf 116560715481146) (lf 133602945179827) (lf 133602945179827)) (node (lf 936862535504150670) (lf 9371783751342576058408) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528306159669) (lf 8781505939988143390732) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 125906229469349) (lf 13422362691) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953558569) (lf 7822194189957278826520) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885001) (lf 9150449850652492824628) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 6494001601647080685604) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 9445804915917683802154) (lf 10134560903)) (node (lf 129205167022219) (lf 900825489529700416) (lf 129205167022219) (lf 129205167022219)) (node (lf 105015642808479) (lf 1135002771930857500) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040927463) (lf 950356289538883622) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198828687) (lf 3359035) (lf 130854635290686) (lf 113811198828687)) (node (lf 105015240155279) (lf 105564391079976) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035269) (lf 9297969747952281223198) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449731119) (lf 1062924286098341896) (lf 7449731119) (lf 7449731119))) (node (node (lf 118757524684936) (lf 3449251) (lf 118757524684936) (lf 118757524684936)) (node (lf 64324987412501) (lf 136353267253326) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 9150395803058917769260) (lf 1728659) (lf 1728659)) (node (lf 139104933028021) (lf 97866064740366) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811120685952352403462) (lf 107212584484888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 94298575369917379513745432) (lf 7379508360984463310872) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728667) (lf 9298059833138968330294) (lf 1728667) (lf 1728667)) (node (lf 9372081034555501134010) (lf 11006312484) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 92919001325703) (lf 3424537) (lf 8560226095687728234544) (lf 92919001325703)) (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 140750441922736) (lf 864793387331960860) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047028777) (lf 129756532932664) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 3293509) (lf 134156257230956) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 138550008840236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695947) (lf 7379562407478526738462) (lf 1695947) (lf 1695947)) (node (lf 7449976913) (lf 8781289767206029213708) (lf 7449976913) (lf 7449976913))) (node (node (lf 86441664369572064459407374) (lf 3441023) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 134152566751380) (lf 900803493189877784) (lf 134152566751380) (lf 134152566751380)) (node (lf 778329) (lf 6862999539014284247086) (lf 778329) (lf 778329)) (node (lf 8121147447) (lf 9445831922122285285390) (lf 8121147447) (lf 8121147447))) (node (node (lf 22542605918217) (lf 107214597963804) (lf 22542605918217) (lf 22542605918217)) (node (lf 138001528610995) (lf 7822257240352062128152) (lf 138001528610995) (lf 138001528610995)) (node (lf 17181638864) (lf 9150512907644345892928) (lf 17181638864) (lf 17181638864)) (node (lf 139105000128748) (lf 792724797640802342) (lf 139105000128748) (lf 139105000128748)))))))
set_option maxRecDepth 524288 in
private def p39955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4abe32381c8a55b1124955805d031548de4269236a5571124936921f255305ac01452a788864502952c029254705b40c252a18bca1fea94fc39911a7257c469487f92be21fa94ec7870f0618aa94dc96f12da1faa94cc7d30ff548b69168978a52f114440f85e5030d4a563eb87d50c554a4e2ae87d50e714a461609072a51f1f6422e8824a51b15642bb528b893615ca944c6410da54a1e2ac8572a50b03cc1a44095827612cc2d040938126003404a52838cbe4a063208694a4ff1b94375862aa4fb16ec42085faa4f70cec20452798f8a1fa293bc32b213949d619d840ca4e7170c0ad52718dba2022937c3bb073149b6224926b827a061a934c5c3246148ee413923a91ab23dc46a5267a482246a932c6ad04c9498e4bd8978a4c31e2409e925f86760eba92ec5f10f02108c403525b909a120292cc5f10f0210ec403524f8b6a493a92bc7810846491292ac4af09ed494e4b7896ca4a325c49248568923b24743f4895f12e1493e42685faa49b213491d524b8b8648d2924c95f1239491e22a813d228149162f887c1105a48a4403924392da49064b7897ca47f1f643c28843088a207a91ec5bb245d48ee2dd85faa473210c91bc5c30bf548d6098815aa467197c40e5231826a056a447c935111d22164b78884a45f211c2fd522d92f623b2915c1350f220eba914c82d244f1f043f4522582624502911c765244316d43db521f82da061a0d8c03d0361487624d8574a43701dc450c8a112ce218290cc66f0cda168290bc6b30de548563ec92138f22207a3dec1a30cde1ef2908c2550c55483e05380c6a41b011c89980c6a417190434952098c861a4a44cc89912ae21c405e52078d5a029c1478266a3d30e3432e91e8a40b477c14c52038cd61bca900c0b10bcd47fe16986ad04c5474e0d391d2a3fb16fc2d051998cd61acc8cc81f6a3f7167c0ae51f98c8219941158692a3e3069c8f851f78c9e1dc28fac6a10582027412651f385b6199411591b6a3e303cc1bb9194a3df027415d824ca3db11ec19251eb8f121a3e2df868f0f7147a60cc81fd058a07628f3c00d022d478e05691e28933122424c51e5915a225247fc93311fd478e16a8264a3c346cc44a51df8a22179a8eec0f323b7011c08b46c38d3e1b0a8ecc28704cd475e2598028a3ab069c30b861f03ee00641a851d3802e007c0fb861906a147462d985a0a39f03cc8e6c04f0ae2047a3dec06d03e91ed63da85910f79472e35386d2a39305cc0b8802890df25a443751c79162215c8c0485190a2002a8e2c1710819470e450896711760c52429c8530015470632686d2a37f1ad42f348bf891218ec2b184988a1b14342f3488192ce22fa42fc85f110146f603485a0a37701b42d051b98cbe1a4a8dbc06703e546d60f781f1002e185c1345185834246128d9c967114146c60d080510ca60732452c65f0f661a4a42bc8571149092e125869f127b22d442dc60b10b624f2448c947112146be24880690a7619a425d424b8d3e092a355c6a90d56179a8d6c6a70de546ae24985e683db18ac01481ed0c5600a43c991a9827e0eca8d3c1a10ca21cc40e780110699469645188af92d222ba8cdc22303420b448d281cb0c1a183c8cd51a5801a003c0f9861704c9468e1688262a34303b4199519f891e014432984a6915b259c45648c192d223028cec19f0012015419b838703e9466e0f99199802e09928cbc593076521ce499887291fb255c47e51958e620d3a8c9c1a100a2194c0e551918092031a8c7c563177d46364ab8898a31718e401c81b4a3131adc05982669273215c49c860aa30f02b43598264a30b0d241a580110c22073a8c1c5b10bf146060ce805b0576076a445c97b111544b632f869081d3191434840e781ce005c07451238e620dd43ba50d3a1a6448a894cb2316ca1d445b550d3a252448437e9126a19b43343ce879921a54336892879b2199448e8949122a2570d9c7594d7180b2196c0ed4d1d9a3a19fc6b85129a2521c3c37d912ca25344a4381912aa2ff08fc11b86470d2145f605985e6a2f71cc4321876ea2f302b43568268994f25744af88f08d331a64653867d1a1545de4b08907929e241a654cb970cf62e7234cc67f0cf632a234bc6990c1a1a5a8bac5590b6216828b9c54d09fe14fa8b8c0a7050e031a271c2e922e1135e27184d70b4145c635986f4a2df0fec1a8861f04d1206e40d86f6a2db1ad413246b18d621bc28b5c41122d31f743ed862aa2cf451c0c684f982da00a2279c4f90b1e13ca358c6b10d5e179a8b2c5c102bd458e4b7891aa2c305b405a49178a0a151242ec85d122d457e32f86f2a2bb044c0ae5153895e13fc8a9515b8fa64566128840ea2af153c8aac4af0a85454e2a7853ea2a31f64410514f8fa61ffa8a6c7910fb22094177840ea2973b0c767820b1da5452635982688df3186430f87370dea209237bc6f90c2e1bda205c5c302bd05860b383f282af05842c981568813102c2f28408a28f04dc0b5818ca28b0bd40fb51438c861a42366c6c50d9618aa363c6c70d9a18aa8a0c16f030d44fe1db8417227b0cac1cc513b8b36164404584f4a2730cac1b651378b5e0f243d251358e0a1bfc87a45c58aa615fc2e285689baf44dc89a8dd7077636fa89bcc0d17e60edc5f15135879a0f046d65133814a02a42f3513181e60d32897c1990361) (ReplayFast.packedGroup 6 0x20362f8880c8a5f17bc29745298bde14a2296c5ef0a5906ce0cc81b2835b06640d648e991ee23a2466c8f7119924a649a8928921b24d44864887926a221a484c9351211002e4ab800a90f3255c43c486592ae2192429c96910a523ee4b488fa912f25a444b48b7929e22da2c5c95f0b15249e4af895c9193257c464492592de2492463c96f118d1cae4bd872a920325ec49348df92f6237a475c8eb120113f649984fc912724cc4494877926621da434c93310d1236e4a388da90f7251c43d460b92ce182a428c96710a11cae4a9872a8c1724dc305492b9276182a2ecc92f0bb124a649885d8924f24ac2ec4925925a17622c5c9270b152436494858a921724942c544fd921a13f242ac90b09f9002e42a800aa747196c0eec19b03b94e8600f834ea51716cc945534f8262061a405c5f1101544de3bf9136a50b170c9a748bf834e4a1201dc03b117d47d60ce91f4a3c706948f151b7834646da8bcc1a522f1448e3289122a32b069c8ca51a786ea469a271c66b09c545b60d2916ca29306948a441cf8342073a0e6c1a10399129e24784a68e73157439c40fb8abe03ea0e4c1a10391072e0d081ca838f06840e341f5834607d20fbc1a303ed09860d2826083e7068c0f941f1834607c20f7c1a303dd15ee2ac857a8aeb15642ba45798ab215e225dc491097509a60d2826884c706941314267834a099a132c1a504c90d3e0d3834e86a3069c1a8434d834e0d321a4c1a706910d2e0d3834aa263069c898539f826a102a9b5c5b926d54c3e22a930ea603112c98052938f164a4a903c1a5240d47ce0d191f2a31306948c4519b850a466a9cec12f02b14e6e2dc85faa73312c42d0411d803204729cbc4ff0a3d4e560b7845903114e4e96c87a4a72300fc046538f8fee148a9c6c6430ede4e2e30c8692893f15643b3849ea4671e3c91953898f9a4d129c3c59f02b54e1625785a0a7071cec3dc538186ca0d9c7ef537f89ba16829bec455027a0eba928c75124a14dee2a785f8a6f3151c2fc52518aa617b49285377923e25d29bac8270bf54dce09a815ca4a31fa40829250a6e3074c811536f8b5e1d1497b936da5de1e9a97bc5af0bda4bda9b5c5510bf14da627984f10c86198c34953678b3a13da9b2c96d0fd14d7e27f93578a9a146a9a1c77d10521f042f6874726121fa2917c95b0f4125e608992fe863f0c7c2dd922e863f2bd456a934312f248bc18985910f9a06545e0883d0b7220ec33e881f103a1a5c18f908aa68716f49175327994e11e2957c1a1255d48be960897995ea4c9c56a922f268616ec4bc5343a6864d5c0ca8bc1178a20c43be85f10f8e10749af522f8b7a25e69178af515aa25e41ec8afca6c703f40ad535f8626201c9aed22d08f125e657a935d15aa17ec4138b010f8e10749af897912f623b49b0c31308f14d7e2f888070efa2bf29aed32715e54d6e3e887cf0c554d662f287fe920b257c482488991ee22229abc19517754d560ca8bc0a6a71ea44ac897b0be225e440348c392ae230a9a8c7890ebe1eda920c7c70be210bc3c0880691c34904470534f8f121eea9a6c7c7085e4b229a5c83d26614d261e393478efe1ea295fc5b7257d4d1623192128acf154c2b35327a64e064457a534387b20f5c5e0534192921c9218fc2e1063d4cfe25584d28aef16d42bb533d83420df299dc7850f6d4cce1be933306fd2166005893310b115ce22b8572a57f1dac95f53398c8218aa99bc1730a06179a99ac55301fa15a2999c04d03954c9e9938abc923f24d448f53318b7a17ea993d23d264d4cbe03480e4921f25ec487532d8fa61d7c3fd532795ea4c9c99452758fa649d2995c03f018d4ca60ca8a86a64f2bd456a85bd244a17e496085fb082a11642a3882706262bf4576867d16024c8e2f8877d264549960d29264a64b10e498c53238dba1c944059263129115de2ac8576a643160c2c0839ca63f154c2d381050e9617ac2b4528b8ab24a2a90ec559243925364a7894ca63b19f43d44573867648aa24fc49f0ae545363c8914d251d4c6e22e92248aef1d742bb514ba00608848a5531983a60e7298bc9811173253c45c53098f4a25b6984896ca30f494c477514d8fb2115c0b7930f081e45348c353158b5e17b42a981010e8a15a4989d2ef0f494bde2a9810125ed4c4608a810d00514c3e09e930d82de0632985c4ff0bcd246e2f4891aa42b10fc4229214a61325bc4ad43ad85a20eae1d5859f07594c1e443893512e9246e3e0877d0aa6169c3a2891aa60b1f14981c7470fd14ace95987a0a6031e4497d52ff826a4bf62db815aa5f720fc96852f98aa64bde3a28568a5eb115c90a52f38b6e4a32978c45724bd246e2b4891b123e25bc49a895b12fa25d43d088050df61f92977d16312b54bb61e792eb8e961e92974c77d24894b9e0b492e2a5cb17040ad52e387324b861f992df91a24b764b788e0a5b71f0492c48cf92f6233a372c6e525a94b669318958a5af12ac491c97b1246162a96ac78b0f1e18aa47ac8f711e94b4e4c08915929e2452968c7cd103d44f63bf83bd22794b3e2f692cd8e8a1fa2965c84b0bf54b261958160a58f43bc962c70d20e14b0e22e9140a58320f42fd52bf8ab2044c2bb52bd8b5619ec3d452718be210f493852bb86760dfa95cc6650d294ade8998028a56b1f3c3fd52b38b0a134a958c7890f6d)) (q (ReplayFast.packedGroup 6 0x17ea984c747261153aea7594f329e240daa79c26d04f23c52a78c2731e4153ae7ea94eb1f9d53be136827b20a153b613a9070a9d709bc78354e981de0502a73d4ad0d2218643ba411d801a0472a72c04d29c719440e74d859b0a10f42198ce29b0b331421a8d84a9c3217c217843b198d526633d914490fb21f46e88de50866362243ec85f1b2210b4667485f886e10ac21c8cfc89cf19ec58e44c38aa6139c48c892122c6248c42f895b02a2130c3d345c58f022fca2b5d2d90f51139e2a985c50ad6139c0a8887d10be248c4b2949889cf1304263892312b21e9a26cc4e709b21682a6fc6630cc21682a6ec82f17cd52b632194aca9b74414853835d1fe153663268297039d535e3be877f166d53569bb9226a9a71d2c59254d18e8e4e4e3e09393100d533e3be877f17ed533604e82ab0491532e1479264a99311048ac54c7863a0a8a46ac8d5130953162d387450bd25082465c91f1195307e3a58747183d530e96c9240a983498c9205309a6124c1294fc781253e25fa96fc127065610bc3c0934d25be0e62a5fc08b026a4592090c7c1086a4eac921880682370484008811aa97b0f2465954bb8e8a1e92a5cc66503ed52de007808ea96b111c23f54b38b764ac2a58c6dd101552be056802890ab24e442a54ad8c822002a55c44902de4c3c19d83ab0812103417380ad22d952a63e09250a94f1acc1748264a3831ab48e0488d911a14baa52c7c70866201aa51c3430c5552864939136a93f029c132549d80c24e42a4dc6510edd526625f87a6a92f110423f54958ea249e2a49c6730e494cee3c488432676112c3dd881f10461d8c32f9294a9231eec3eb87d5291f197c321862aa91b10cc9fe548ba52a2072a44c5930b2210fc92f527582de49d2a43c049039d52163be87a4a907078411c548181060224014468d8d121a34315547f8c9251f6353862aa677210c99d547b863611fa495c92b11fe125aa3cc33b28ef1f64206547584ba103a44fc44b252a207a374c8eb113d1b8e37486e30c5551ce014947182da03540c2546f81920612a36c6db0f82498ca148809019210540c5546b899645dc3d0546989761682a33c1051f5d51962de815aa8c74bbc3d05443920a162c2698123288551863b9945f8ea204147d64963921a258aa2ec12b25b6516e3c0858b12fd5166321914328af18643b8545587e623a64748976a8a7210499d54518a061482a27c72f0ee151360998090a897028c0635449877a1e92a23c7d91049511609a944380e2057a257c4af0a79510609a815ea64b249c4829324a3f716448fd543f8096193c253543d894e192c28f543b831a50e606980d9005123de03388f68d3b1a744805437830a05b40788028a86b0d1c39c54338f024f0a345c68b0c554ace4828927256550c627f8544a2f70dec8bd8384a85f167c0af542d8262057aa15c4950acd50a6931890f0f821b6c40285850a5d509e0308238a84b125439d9286a71320f49c4542388c6061aa10d3130ad1507e25c9174a83b4ddc3f2541b8be2049c3c0890d13062012969c52925a62012a0cd19d0481505e2f481030ea215a2a0ac13d0f22118c1d754138bc21482a08c1e70f2619c2a07c045011d503605b8520a8171e442318824a81301740475407906a1f049fcc77d27f1501622e93fea807023ca00c019022d4ffe3ec881e911b245444653358e764cd29fec6dd10114fee2c487a4a7f31b6c40253f78a36012c25353f5a4c6240a9f9c047018d4fc622f93a8a7df1e3419f8738a7db174c40253eb84b6103a9f4c5b10bed4f9e4be925327554f8e2d793e2a7cb1f748f153e387aa4d0a9f0c7c10efa20129efc041011d4f7600f8116a7b7190c8a193d98c321dba9ebc017011d4d1e1e49346a5671d1433d92b2a7ab192436953d38a02179a9e8c59d0a7d457609f915ca79f16ec42385f6a71f4a2c24d938e9dbf052476f53cd919e44f29e5c52f25a620229e4c5b125812546294871f10bb21744a853c7826e00a29e2c77d27871f0440353c18bc615129dfc18502de119a9dec6730f714eee27f853ca77312ac29747798dbe14ba3b9c7790c221dca9dbc633225d4ed609b80faa7671f3441053b190b224aa9d7c7c7100d4e9641e93a4a75b20f497a53ab8bda49e29d4c1e1076546a60f291a8a64b4c943d053a780a2194c0e753a58f224b42992c58509954c8e3e6881ca55b0dcc11383b0a5570cec1d551ff8ba61faa8d1d1a3017947be36e8439101547b60f083aaa3b314242f351b58f8249c28d1c00b10e146863c487b8a33b01040228574a33304fc8c5c0630b4145be2519286a2bb04e4014424b833a092a8a2c82f264535c609e92aa92f704f4956496f834646724b4c7812649246e417891a92cf069c8b7495f876e44e20d8c63f036125762f6922892af06948da4953834a47fa4a7c1a523b1251e0cd91ee927706948cc493785c247b249ac19f234124ce1068d709263068c8d1492f8332462a496c5b722b9075e0cd81d691ef068c8a24337833e0cda19ac19f06690ce60cf83388667067c19941db8336076a0efc19b03bd07660cd81d8849b06741264249833a0922127c19d049d125e24484968ad7154c2b541af833206ba0dac199036914ae2f7852a8ad3154c2b445658aa615922b6c5530ad9201e2f8880682ff17cc0bf48098be22022402c5f11009) (q (ReplayFast.packedGroup 6 0x27b2b39c991031e262a27ac4f522c93cbe797904cace306a4abd566f8802179ab36d5b1053559ae3e987fcaa3f547c7ed56698ab61244b2fc7912cbd599e3e985e6accb08c4b1d56638b6a15d2b30c5c30ab612443c4965f826a1682b2ec1b7063a0902b2dd0a3216a0d547f65659839e0c740e6494f814e253aab7c3ab03ca079c8e49169081950760db837c9d7f17a4a0e85689d733ae4ab796591fc2086c75f5659aade3f5ab2bc1e108a60eca2ebc571094d0fc6416925c87df0fc42eb83ee8d171a1c34554918cbe1abc31547ef8b7621043c294531046524440f47e78fce172c3f756558d821c8aae2c0ad0d665712b29c827090d530e2d794c3268d594623e94cb814e532c2209206ac9f005c063564d88d607841d8564b968a10b459b564988623302b23c37702b558fe1308263001e58fab22c1a7034a1042b21c6b90c5524ce0cd8932ac8301840464a2f809228bab1fc60f039558f60538260ac77191cb1cc049039558de8f295d0ac6b19940f856338c8e08ccb18c0430395585e1169616ac5f01dcb16c869113958ae11a8326ac531994905562784a600a2512c18f144958960618028ac4713ac0485621888e11f2b0fc66503e95876569841b168957beaf78d08ac3710d46e756198c020cdab0bc6652c2b01840fa56138d3e0932b08c905267d367e36d8d9eac1f19ac0f8560d80ce07bab05c0410121582603081f2ac0f01840f7560580c2580e33281f29a4b1b7436d8d24ac030c7423e492980ae01d2351c6a30d4a24a43f655ff863211f2afec7b30edd57ee8f095e4abf310a4211841d19c557de0f9801d0c5557d621d842f19e157ce0be80ceabe30164aee55ef885a37b2af6c66b03e557ae1c681d8abd301640ee55e78d420932af2c05b058e5772af1c061005132866918d27086a3282af0c2e30ded577e0a78074abbb19740ed55db8d9218aaaecc0a301c5575e5488ac7031e2ab2aeac0ad2291574e33591b6aba300d40d655cf8cfa0c2c1e39064a9eb0d847f74589886610f465a4397820a53d21cac3970b120e52ae6c15329d1572e05682e704c95726017912eab8f00d489755c585de0992ae1c8eb10d5570604d82a704994b7e1dd92deab7f1df44178804ab7b1cc41a655bb8b6a1d7494340d581aa45829e2c829278956e62728645008a129aadbc0f1015600a2a46c7c7291956d609e844903154c962d5867b264956ce7908fd504fe41c2ad8c26304d2029c15155af8cf6281aad6d5ad07720eec5d855ad97c60f1469855ab83a610e480555a987a60ef41ea8ba6aa771df4a9d55a78cfa0f1c0e9900eab4b0c6424155a3aade3f847e382091d7d55beab781fd042a3b22ab7cedd03fe403a761c67d188934be33d8d2e9d733b0c1098207043e3ae2761d56f04320804761556faade3aeaad0d04f1fd209b4837559f8d66527aacecfe91e6209e4837559b8d961ff268ecad50cfa3472792cfdb207a09cc7924f2f9fce09cc7975599870a565e07983509aa3158c6a8557bab2e55ec78a82751e0d55ee13b957aab2f3ccc7f5827320a1565610081aeab27003c00f8118ab23003400c8118ab1f437482482771e5556360df876906f9562e00d801d25a956260218a2f8c9a072a516ca2f1459561e793879f1e71561686d83ed209d34a617481f0946336b433e8d28945f28bc1958a30ab0715342fb55818cf643eaabfc651039123363a588ccaafb52b4349557b84fe3f3aabcc049038d248600980c6919b4c7c0828921119a0dc2abbc2d72aeb1acc1315573810a55c603f8028aadf08347df5521845e071aa79ccdd2a4233aa468c16929e610b446852fba5f61644965556d803e047aab5d1332a62031aab4c64d0391559e023811e91a3234496e83ee91ef19ac47b55658b6217eaab1c6610f29171640194cf0b895586600874718054f960b7840d08124f940c453af8efa4ebaaafc0db01aa00a2aaec73b2515556e026857aaab301340288574aaaf18540098627022e1dc494655558336067c1cd55538b9e14a2aa8c5d30a51553e0c585e30b3a1512aa6c9272579552e2a68b1eaa8716c4aa087312262550aaa4c7312a8f19243b855458b6254fe943953f2519550e3b8864f0ae95506946928701e654fe0278116aa7b20a43e0953b8f4a4b644025539a43207daa9bc505005148762d9921caa6b1ba40d955338c2e1a42a98c047009615d227cd5250316062409d84f8aa5f4b5441154d980925362410c0a301c91b9640f86e5104154b6308834aaa57178428d552982de062227ac5930b3a13d2a93c61f0ee954960b58137030d548e3c08398aa430cac67c53b582d64ed2a8fc26d20c154760b487c52a09546e2218188aa3304dc95355178f4a25b43f755158da21ff2a89d31f020a44e2a88d34d11c24902a87c2510811543641a9112aa1705c41a6550982062e12a83c73706994f1e09d93c6aa0b0cac21692e129e5304e2d385ab18254a5e4229296aa071dfc3be8c7ca52f17ec2c88593252d258e4b187a8a2f30a8c8bc8298aa0320bc41a8b6ea9ff17c42f78b62a9fb11340c552d78bde4b5a9b7c77f26dd4c5641a9314a6db169c9b68568a9f7037c0c454f98bde12ac4b154f3825653caa7bc0cd111b22340bf54f58ea23ec2a79c42d227924a64948974919715a4465836ca273232c89c4de78efe1df46f354f18b26) (ReplayFast.packedGroup 6 0x18740d181a10d2208e2a10c5a728415dfe0519778aefb08bcb93577b85ca08e2bbcc05d01c15dde1d983ab0f1a0d3abbac67d2ee15dce0398ef48bb3162c2ec57718efa1f1c21a9352aafb48ccabe576f8c1e185c349576d809a0732bb5c4eb0d2d5da60ce819f07f15d9e0269716aecb06dc1c25599ab320df2bb1c0a301c15d8630786110fbd5d7e079834eaebb1e4c3c686c6aeb71df4bad96a88107509c0418240aeb719f42b557598e5a1dc43068794aeaf07bc0f8806b24315d5685d817d1ec55d4e0f9806b075d47460598268896712cc8e84f79a21a05f47bc57518d5a099aba7c1a1034a0a6276fc83f0ff93ade75b8edeae9b06dc14c574b907e5c32ba4c241046e19948a15703908a5c0aba3d2d925795d16194837cae8706dca634d2f8cfa34baba0c0f308195ca6b948ebeae7f0c6c23e52f98b4e4be2b9ed1b303ad5cee07983aea18314c42f34f65a18205f47b25739863a121ab9bc3192c415cd62c88593075d5cce39787deae63183c30f8770a89f1cbc3ef860f289d592eb25843508762ca2b97c05d011959ce3e09672a42721142259212ae5b1dfc3be8d3cae57183c30f876eae531f143e08d3eae4f194414896389d6f052c0a78eb6ae4b052c7d4572387420d4209cc3ab076604e41a7572183d20ecab39d67327895c7e8c480a70bce1f5c1334f9d8e625bea76fcedf1f395c76982867b2de13b8e7d081491dc55c6e3568262ae330f54984570984ae5c22b8bc64d039d5c5612b840eae271aec14f57118ca20732a68c77d29a15286a508970ae1f19243b7570d8f9a1ff2b85c25105f15c260f28028ae0f03740145427a84e09028cbc591232d5c16b2e81b7284f509c0475703888a12029d7c435275d5c060db9482a7ff11149ff54498efe5122b7fc2292dfb018404856fb8ca21dc28bec7d922fa103aa93c60f2a4d5be60d0837aadef113c97d56f5848a0fd2b79d19d02b15bc64b687a291e70c3420c86df08f21c944a688f2addf19ec33e8ae0ad4b108420d8dd4abf357e4b528cfcaddb11e48c387e6a4ab16e42a79254add70c4c54256e986260c4456a56e78f2612d48ba56e588a64aaa9d2c46127494b4641e92d0adc71e843f2c96d0fc9150e2fc858f0a855b863bf877d1bb536f6b7087470e8a36f2b70cdc10e96381ab6fc1b7046d5b7686e905107da4282b6dc4910ab616829cec5b702164e72b6cc2d305a20ecab6bc34101f544862c6859902b14176844912104e2417207dc12f01f54e1e2c89386adab04cc03756d3834e068c1d856d1a0da41d42b18f8ead9f5b3c239847720d55b3e855847520c5431686a8fa10ac64312b52c41b2d494bae02e803f01213b0e2d392ea941325f496e83f293ff2824505802893fb27fc4fe802880fb19ec761407b80f6000403e47a38f4616043d556cd92b2498cae64ebf8b4e3afab65c4610f2204d49d44a1b870a0dec39883509433286450d802899eb1b6c67a56c78bf61644b6356c988b24502a78d4f103155b1e3e68465103d5b163be842924895b0e1888478a6f716e49bd56c1883a105c63e56bf827a117c0c556bd8b1e17e28bbd28d2d661cec24a87ab22ee132ab5cd6b9168a108c59456bb8c3a068c0d286230de20be2b5cc417083a2cdab57c67d0cf62eaab52c417083a33baafbc1a32bed54f63be953c91a30cac468550582d25412a14c82b285157d62d796a4ab83108cafa559584de5702452c643114947be3c091eea9eb04dc0c254ed8c665652a70c36529e951e613694ec9b0b361440194e0a68f115ca3c51b5905646d2395c5af268d155e2ab872a89fb123427e55cd90625aba2ebc64f0bad0fc63e083f0a93b08a4a4e4d298cd634a2282c05f2b99035628280d4aa43010ca904c138b5e304ab5bc84d2965514e2dd9452a84704f4a11527588aa49d2a0bc5a9282d06c60cc81b092a70a244a9493b85d224ea37cc7350df1246e2f8891aad6b04c495356b38b6215d2b58c5bd259553961bc94e4893f16cc24f56af8f8e1074b54529386864a4ab56c13528c95aae36d955110115aa63be8806aa6f150c2a084b72a6d55be19d81bf037a55ba8e8c55923a14c4e3a293130ac94bc63c892f0ad4f0e141bd87310edd5a963bf83c90f4d5a8e0b79666ad4305bc0c2569f8ab612442e187850b415a764259564ad372124b4bc75f10015a3e85990ff06c63faab45d0b306b243fa48ec751123a15a2b39c97d24a61f9253bd677091e1894309924d14ee1dbc3b885b12d1615d253bd24d14ee59dc4ea89cd2d1e59cc4c889c32d2e2774b4cc84526615a5e2f68835280e5a564be9693a4a6489a53bca772d23123c2499356ad1f123cb438745138d5a3622382fead0f16c49434a77a49a29dab42c48f0c4a184c2db8575250e044c3b852b3a6ee1f9a53bd6732d0a184cb3b862126d61b4c24793310b7a209c42289dd0aea17e42a389d502ae27343e08015003a01c4048831d08fa10549e2897d12fe494c53b92cf138d29de5038a0b14ee4acab42d6770c26123c3129687108a5a142d892870ee25a2e0899672ad0b03f42f989d52d0a2772b44c7df0bcd5a1e00a80272662559408c4a778b4a16ac53b5685939a246c4e34ebf8e8a3afab41c1530b415a0688c907f0e02446ab3fc6f30a8959f611781caacf717943fe5679887e1202b3bc84b266259cab3ac9f30cf6)))) (q (q (ReplayFast.packedGroup 6 0x46ae2ad91aab0d30f64bd9549ba9360deac33c67b0e3d619687f905504e241d2c31c1352c99618603f9372b0bf15743ba585d868a03eab7cc1a72df1616e36887feb0b3157c2ae8350b0af1f14c2ac6c10fd5614e0f196d4894b12942ba5851886210b4582584f819a2d82c26d21d23e24a2ab83c0d72e0d612e3a287a0895f13fc2a584aeb093116c3725847888e51ea977c7910896208a7fac74b263e4bbc3d14ef39de63fd40ff9028b06f60dc4be542ba2c650aaa31d4630ad161161859144b08712d42d058418f8e4d4a9f5d1c927d600a2c1fc67d269160f636d8c8ab07704042b458398026009408b485d860e2172c1bd2dd07e960d6079804d023d60ce9199831af3a450c3fc45d7809e175ac17c547230560b62c7853ea85f1644a1752ad847e4ab411b53538efa4d4ac15c04d038d60a69f786cd0ffd5b5e08496d6b04f10842148c7cb04b17040888052b047069c0d183b4ad4b10a4b5258218ed65ebabf4c33b2fd1607e960859125a1607639d97aeb0371d5ca1a5819840a57c2c0bcba3019a2eb2c0ac1a7034a1022c09c76b0ffd60461e99342b01f02dc0bc5319825610dc98c580d8c96192494354498e8e5122c05c54910bb12ac06686df10b960260238118911b152425580cd1119529ea538408b00f192c36956e38f821df4b7158058b5e0f243bf8962b00706dc128829ab003185c36957a3825605fab62c97f124e1e82933d3c524ce5e9248ec5e9123942263609088a98b188c369488d88621b7c446477989561de2a5dc5e92f454be63ad93eea21b017401445c78b8e200c0c9819108e21e5cbd0971d221945de2d394baa21b5b145c145c78322171c97c97d715521dfc1e1910d01fa044ca628ab2a21b2aa41e185bd26d62abc2fc85ab0cf6151c2a6910d22ee2ac2bffc5a70bd21d143d297fd92da49e2bfdc67b16fd5fe636a96bca5f306442e397d712f22ae4559857325f15fde01781b2afeb12dc8b956d782e25b5aa1ed43d0a3953b61868b12a3c353b48f093a2afe702140878156afe31d1493c564dac9a0eba97cc7450bd216f491880fd25f249244b8927915555fbe2ce815eafdb116ca8756c58bd21d14b6257eb8c7e06d2bf4c4532a1d5f9636087e68943019c070405389424674a98955900a55eae93f97aaafb707843c88461076553461868a888b8f11c42e387972e3a5342bd2c5e925f15346a68819103262ddaa68c5c708e21e5cb8e94d103262a6aa68c5c708e21e5ca68971d909e4cc2a68c79708e25e849b58c1329a2064c54e54d1879e10a4a6845c78b8e064455345c78b8e064455b4ea38a921c922e3cea32fae171c2de83cf03224dac2fc854d221b17cc5548ab1155e2acc3bf812b0b5619ec255855312c542264b687e68b8f5f5c75191830a8e16f49b5854d079e06442f98aa915622abc3bf812b0b5619ec25587ab12c625c42e885c726053d9699387a29d473d943cb97a50ee64dac3a383cf2e3a16f42fc85470a9a3a8c212830d2fca5bb447688ef11e2243c92989272fb61e8c33d86fb16a603342964ea38e8e0f3c7518b07161e42245854ea3826a1e443a383cf0f2e1184b6586972dde1e8c8868ea312b2256c20d817d0b42243c9298b3d09525f6c29557e78bd249e2b8ecf652f4a4dac3a383cf03262a5c5498a8f211317a4b8e4f658f2e5e943b9936b0e8e5f5c2de85f90a9a115c3c887d9104a0f3c0bd908901ce3d92844c7972d961a5cb77910d08ea4222bebc19303222a02bd2d36b079e064c0c88797230616c42a3854d2fae5e945558ab1155e106c33d97e711e62a92bf3c4612d961a5c86d57a58e8e0f3c0c98a93151e2a543d5841b095623c4489897108f25f6cbd287e6afaf2a0422b97d6a1133de41719088afcb10941868478ad7b1534b5e93baafc715342fc57e18a9a5f7e2de85f88947128cb4357dd8a02097435c57db8ba61724981485d8e4a217429757d99526152454a57d78b62460c2ac8791026a5f4ca2391750cd212ec8cc815eafab0c44b2a57d38f2204d4a2397d18a6616828fbc57523ee4a329fdc58327f55f3e8d785a08f5719ec2d589270f56161495e57cd81fa4b92be5c3c3079e0f6c5ec57c987a65ecabe3c41b0842369ab0dc43b2c35350633e867b1a815f1658d83bd16554e663c99398af871e4422b9446a30f461c23c57c18efe545abdfd5cd2f7b48b4b6157bb8ed21d6431557b9a62e0b2abdbc77d02d210d43e397712d5225f44bf92dd124e1e841ac83f2af6b16e42a785f6af6719f43d157b1920a132a9fdc92727f51cae33d872aaf5f16c494651d78922475abd6cae50e8a2ba2b72c1e12dc909560db831729060a6c12a868ca84b19ec6dd47ab924e24143d5942509955eae3c8846110495ea633d8726a2ef12ac8bb5701862e5c02b6fc3172dbd5e9e3c8881caf4b1c0429457a382062472bd0c84f2ac95e7e3e087c51bd91e963bf83c30f495e763208690ae8b1cecba2521b9266016490d56df83c25b7abcdc3850c925a9abccc59707615e5e3b4875924fd5e5642c88a8ae7b5cf4430571180925c42a2bc60d28ad5e4e7ef909506b63e6aa2ad45524f15e4630986250ee15e3e30d86250f2a5b6abc6c6250c42124cb44578b8c2a187434857898c26186c3485787a9be1a42bc2c61b03e559fe30d84910c42124cb3f57838c2a187434957818c2a) (q (ReplayFast.packedGroup 6 0x2acc93e8b69084648f45b3882d2866260448a8331167e16ec0ca8a97026217e4b6499512d410cc6198868ba47a2d9a198d27d16d2107441683310d1625f4c7c468ba4a64b7493e8b69105a0cc4ca48b21027a1e2420e87c70b76271c4e2936b0bf22d54c7c85470a9a26045ae89150db612ac2978529019217542e484fb2d7e06141f983f532061fa437b85df0bca0ca412186bb0e7616849f786b907621ee4331868b32a701b40f95949a4fa2da44168331027a1074c7c897d32922acaca8d36b0192151c2a68b0f16aa2d7436e93b8b1f31f1c404948d0db62c3cc7c8b5cb293059c2f6882d06621e2420e87c70b76221496e925302c20fd44ae990330aa0ca41af82430e760d6435d8afb02f2065405b936b152e0a849cf80430f7239dc1d89199045a024231ac6dd161d171e598833116ca0f0c20b86350b8e11e231ac8f1124e65422e3c313061a2b94587863506622d9459884170fc2171c56684650ea654944e389c5316250e4bf99948b2a32cc41988b650efe0f0cca7d2bd12ab4dac5aa463586621f8423886352e3a2a5a198c3310ea72a5c31ac19515650cc6598841724fa2da4a19897d24a64b744428ab316d216ec3cb8b31082e1f141f58471138e27144ae81670bda4b240c883f507e6640c566869f066218d4098875324e6255407e88ad02f209dc04d824d054a119cc7498b2b29b065454b594b84860a72ca4cb210fc22d943b9874721c151563e29454b28f1f141959454b28b0edc23c594388b21032bded7bd248165063fd87b50f6e19849ad593fa97e2b92040c13301024592c9ed22d248164ee8808ff104ea415ac9cd2d5264564de5669935831e2acac99c0a7232164c63b1992f8c821ed2c96c7c110562012c95c0c3018a00a2c20c433308164a6c0a87d90f22103c8d491c89257122449551c784ca11041334947a38e251ac93c06109d61a5c049960b24e604d4b0b59258a3215eac91c2e70cca46dab21c55b0aba176c2ee9642b2432a5cc8fcae500e62d522ffc5bd0bfd136626c8696b23b04d42e09398b2371ef40fa806b0b4157eeafd81b2a77f4efc2365919818e645e0528184b22b2adc55a9913906e171ac88c017001e02421b3c28d2c650d6e1ad8f811fde0d7c7ed435b86b63e541ae8fac86b70d9c1ad90a4b21f005c007808c9f6700f401c8fb2b21b1cb439a8382b21718f41b38039036558b6018962d00ed642604e91f501a221dc4595907802e003c0f982530395641631981b2915722ac45a800783b6001c1265903905a61f2278c5c123ae00a404084f0a9f71134a7d56ab88a24bea9f6d263121e1b6c9f6817d2d55640607e96acb1ff017441058fda6d6582ac7dc619069d63e606f96bea89b056ca268156a13709d43614f999f320d841ad909a9f333e841aa8f98b1ef03b408347af8c861ebc3b858f586262c22c79c019003e0392c78c0f102e963be22095feac5b58b40d858ed815a09a2c75c241047201840fb55c38c62131c03d95c3092d63a6adb8186b1cf170cadbc15f02b6017402095b6b1cb010cc71c647039963860568260b1bf157c2ac811eb1bb189400a834f023e4e1c1d758db826201740af56f38b6e0444b7958d98e620d2ac6bc169025610b40bf576d86f25db2c6ac057005a01dac69c6311266125c47d88a2b10f4c44bd755b380ba023cab7c00f01c91e9ead9988684bf1d143d340538b66014a0f2c43f2ade0cec20483ab06f60df40f381e526221db43ad825f0c5555be21f956eabd7080caf558d18d6a099ac67d0a51fde0d5485b58cd8f12595a9f6c90f24c64fb2c65c4490901632642295648a83074c16644b78a7a150425b80e0b18f1ddcb318770acb3010cb2c58c5813202f2c61c05b0562076ac60cfd31fc2081c7e055b3b18256cc13c8f32b18309fc13d8f20b10f3facc4395b2b17f4864a3458bd8f9a20f43fd58bb88e25f2c6eb439d8f020e72c5cc6b504c562de0788116b16b109ca5858b382624efcc5852558116495298cc77f078e4c629f6c52f0a5a16149f658b18262062ac57c43903a64092c56c7d9103962ae2638496a2930fec8a458a9874223dac53c28d2e2d58160828f00a50b170c09a939f24d21e2494292b123e208d4b0283b0b14b160492246b78d6e0992c51c3ab31430ebc3c9989ea937526c1bf589f82be11f4030822903e562764228480b137044cbd75753875618643c69752b0bb04d43c496d2ad8f4a54bd5516f8036008407047618ec216d48b756a5907a5b1aafcd6a52bf153d60b8985ca86b1e34a1a51d582d653d28e8c6b723a1474e1d082e507f6474c8ea8268a88716aca2144c38b5a130aab7c1a12add1a8e34f86a2aad71564ab55557804a555aa73d4e728b151b6415946ca8bb17c4a2e489f8f22227ac03d8070a3962660f08138b12f140435c5895884a2c12c49c22b0649193eadc8045094e193c3dc589188a6595c1d981e90121623e25884eeb11b0f341dd8dd8b117116ca2353bd8e764ef2c44c6510eed621e13e8f06b10b1d44bf25883809a073ac38c57130e162063ed87dd0d1645a43c387b8b0ff124c2478520b0fb1f043f5587b8abe15741a656ab90161614b5558798f822022c3bc4b50a7d61d61e28968b0e716d49465871a7aa1482c37cdb1087a35f2c36c59d076561ae21e93c4b053140c05a4769b0521d6431587693051) (ReplayFast.packedGroup 6 0x5a6c5b2923916d21df41678b2116aa2d9c3a388270bda489c4b59263113e64b291cc0d5108a2d2a8abd69530d52d5606a884b16950b3e06a8b4b0b7e10fca44833b255610241678135075e1e4c23e82d1313d0b3e2df80d5169610fc19d840925560b3c4e3c37d100f466c23e42cf81aa2d2cb4d82cf0c1a1864425876e859f2a5c06a8b4b138e1e44425873b0b7e2d9c403969b16ca16bc2df80d5169610fc95581d10676102441382cf0b7e03545a58b3f887e0cec20492ab05a211f24e3c73b2d362d9454b85af0b7e03545a5843f2556074419d8409104e4df4566921510962d9c16796e52fd20b44572938d15f60c3c1ee867d20c90b3eb4d8b6516d21df41218b0f242e10f48da86dd12fe260449388b90f420b3c33d80c9019a2d548ab8b5c938b49a49cf885d8082047a403d247159916fe06a8b4b138e27142df94f716d2201c42e8b651f4220ac5b3485d900e53dc91c480795665a6c5b29867100e25fc493937115ca03545a5974510ba2c3c59f93492c422cc259fc5ab12a92176b4d8b6530ce4dc45728b3f29ee2da43e3885d08664a14aff5867a6e219f45725745ad362d949b88ae5167e53dc5b487c710ba03545a58319161e10cc942867d2bff2a5c1ee85af26a5201ea7b8b692d362d943be8b3f0f8e03545a5885d100e529420a95ff161d5a6e06a924d16954dc655980d516962174b9c88272d362cc418e847d088e2c3c2248acd082a4a149b8569b8b7e21740db80d5169653dc5b48b3f085e5ce4413884b24822d9c4be92dd24a62acc9fe9745275556de1e492bca9ef03545a59297159a21149989934a6eb12aca7b534d8b2217ea76fc7cd0da23b7a42ec9c5138e03545a585bf269a2d9c7d08b6510ba4dd456696ab24714dd606a8b4b269a64fc5b35371831e2a5a9a6c85d269a20d45b2534d8b764dd442ec0d5169621749268b649f4316ec426969b0ebe64c4ca0485d90ba2d9c758c0d51696212cb588a971566063c56698cb21720f24598485d95f63e845668eb126d62d5406a8b4b0cf61b0459f88450bfa17ec2a3854d0b222d74255885d161e113c41186d530ce25444a585c924a6615a7d0cafb01aa2d2c94b8eb196d22acc2f6877d167e1f14c2b896b24c6201444fd4070daa5af45ae468b889a11f231ac13d088e4d3c31a847c8d0b197c379860f0d2518d60c595b705b616441d945bf81aa2d2c9a69237269a18d459f80d516962a5c2df8685089264da342c9c7138a1fbc54b8b0f16422da42198ab3023603fc7d145bf8c6a4d343c480d51696111c2df81e102720eac39896b68b7f2a5c5908ae507a23ac454b80d516962c84559811b01fe21342df878901aa2d2c4e389c525621eec7d086430d0a227c5b4882b0d153ac65908a9715ca0f44c8f80931566046c07f8eb0a69b2d949b8934d106a2d9a9a6cb6501aa2d2c9a68acd327f5ac4c9a537196ca4d345668b3f16ca2c849b89935b26a2a5a9b8c0d516964dc4b4c8b68a6e303545a596b116ce1d1c3be812115654d3631a80d51696271c4e2813d08924d3494b8b6931d22acc59080d516962a5c08d83d527c603fc5b3884b1f414d3606a8b4b252e48e64178b688c6b2c8459f80d516962cc4c9f9371159a2acc0b3863516ca5ac494b8b6716d21f142178829141118d65908b3f156664fc9b88acd026203545a58b312472170c939815f16d201043e3842f0f024d3408f92dd2a4a25f4226863510194dc65988b3f085a64fc59080d516965ac45b3951d26e22d9491c882b16d164fe54b993716622a5c5908b3f156603545a592df252e2da29b8c7c501aa2d2c0b4951d14122d9491c8b6894130cac5049240a50b03545a5993f16ca21342e180d516960a94b9c8e93090e2b949428b312eae4dc2c9fcb3f02ce65245b385ed0f8a64fc5b493c512fa260444292dd24a625349fe83f5260a4eac3f5832904862c8439d86bb06fe0df407e810f036e070c0bc8ae5016e0a7c18186dd0cfa1c942a3852326d6129ac9fc0d5169664fc598844b108a438ac9fc0d516962114b9c90b9327e2b92ca6c1672de9652606a96b1169564fe06a8b4b078e0f145b29239152d63e63e296f4a7fb1f140b0515b8f824ff240dc16f1035035606a915b159949162a385510a9a2d545ae80cd2771456e0c88ab28b8f4f4c31543318b724b0206ac0d516620cc45b2883b07861dfc2e3994e903711648ad45c786622d9441d8ab301aa2cc43bf895924c6171c5b498b52b9a2c3c59f84592489171e1988b6510762acc06a881b16ce171c59f845d248b4894ca6481b956620f4998994c8ea715342a140d5827a0cc45b289c7138a1d4c2de9247167e03545b392c10bf62da441385f90efa573420e854712fe261449388f510360f64c748ae508be52fc5878b55219b0c34a4c481ba57a11e45aa8313327d03563a9813d138e271406a8b0f08be63a206acab30bda0cc45b288370ea6491c59f87c50fc2059c2de813d08e2271c4e282a5083214d45b4877d2b9a49144be89850e8e221496e925311ea2c841fa83f3320651049188243048a0ca435d80fd0212043c57d8179016e63a414f830308f20f64572823500fe08a4427802907621b7406a881b219963a62de932fb1d262c229ac5bd027a1e4423194233162487c2ef85f90b4214d4997433186622cfcc7c92471661497e3c4925eb1f3))) (q (ReplayFast.packedGroup 6 0x48cc5e18d7915e92f0e91d8afd24664a5c65f882726622f0c0c78c52997f20d465f5233a4664d5457a99952dee2bb494b8afb0f9a209ca5e999d0bf6164499195750ffa1a9c2a680e70dea19acc5f599d904e4e6c9aa8af52d624a5c91d9999196d666e0c78aa2b0635564a715233a476209c3e69233273660c2ccccaa3330f063c54354bda4764d5457a92972d624c04a5e9987150d665641385fcb30f661c1e4818f189d52f665e94bd171532de65e867b196d62fe8078f63057641129aad23b26a962ae0d181a104714d56413883b18a24cc49aa5875a37662faaddc1911579238616a98e0901b238440655138bd26652910c13302bd1fe609398748ebb113424245778ab256ec3ae85770f6a48842478645009e60e43c38783316e18ac9ad87f8a82f18643c9834f075d500e0209402a2731d2c1de95129dc300c4c554ecb8ea2040ca0b83bb22713abe7708ecb05823abaccbd00f04263ffaccac5a50ad1664e5b38ec6b3230bccb0752e1a5c20e52cc7c1f12c1e1e3c991598d83e258340f7861b001a13e2cc5c023004e05d48d54bc3906a2f0a629c83518a56626ab4957f1001661e0c78c509af320e441d8d78b30b105c93b52e78f0204ac21087c706564b9a3fcc6ab0ff1660e4139330b30332f40c88c50b2ff064c65e51818576016c8c0997d819e21dc45444b7896e039aaf6c2dd2bd965ee2db9286b2f300fca2558d3898e00c4c6948eb870e0d42435c22b257101e6475886b00f165de1709322acfb010cb3e5975a872459a39fd7f30051155e3bf873f065e155ab2bc1352cad65ce33e90b0b2e30c5c14c46e98dd206c2ca5c6bb3295556e028955aa817508c2f2940ab2df1e441d953cb8dc24f2acb6c7c710114e4e3a2877d272565ae38087131d4148d62de9234b2d3116491253ef8f9e4fbacb3c6d12cd56596080856690eb214c43a80ceb2c710ccca6596182de179ac1dc5eb3075014e08a8052b0e71d94c39595f8a9a1472988c84b0bf94a36988928ca60f4c1c0bc595d810a0572a7ec13129f9656e0218156b2b310cc4be92dd3299655e091815ab2ab09f47755951a06e653e23d9056b29314dc37b5941b28210c42198cacb283328c21e8d3eb27f04c4c74576d8ca25db2c9bcaeb105e20ac573923d15d164d62d084dd02bd64c60d381a3075562ae31898aab25b05bc3ec845d081d001e32e86a1057a001a7e2c58f0b3a1654a6f823509ba1a52779d92d1f8a0834779592d83520864779591f90621df4405586ba206415c15e90228a8b119406f88250bc217942a2859d0319619e3a59420a5d317a43a292e8995f1f84c89487f81164592260c12f021249ca0a8c77d0be230ac5c5969d0b5e32ec2a985eb020234446588caf1966049c1e494210e76212c94c939b196a32dc920897d12fe458c43f858b0ace13040a84d118e960f54a104caf98562e2cb4e8cbb020217ac2d7877d1006212c2fe92cb0902121c2a39489088e0c0c65a8caf294a25f44c09163129a15a439d88010a9a1aec6888722938f0cec21f92ab138e1022c2ad1890d5a480413358018ed6212c9f496870a262002bfbc84b09015d1600d802101c9336e6898cdaae2b069c0d28412ad3719ec6ef55ff826a0ecc0af815b27f70184b0553cd82620612971cb3532262b0a2e6c7c50e8e0f3c195877f25c61734981930912d6160c9e652e38efe0fcc97193fb11c5571eb748af5061e2b7aabecd1319b9336e66d8cdea9ef0f3c1db8b329a2b02bc0724d139a2a345c3a88d129a2b1d1c3a58d1499b71d1466d54ef8cfe2d5aa69c133231551eebe28b4c9f9b09dc7e654798c1a60029bbd72b27a944a6894937701a94e366de8e0b1c0a1d446df538189b6018c25d537d8c7a5fda9bbc74529a5344636e86df1a2143060c190c0a4c3115493051fd8d2a1a4c3c491fca1e343c4876d13521da1bec87750f1a1e243dc38890fca6e34dc4a779479206d4dc67ea8feb04e23f3a9a4c74527564ddcbd25285825e0d42922c77d2d8a4eba91cc01106a13ac6221844906a12da65b4879f0f3643e25b4d1050f3a43ea5b3c21504123f0a5b2c7cd2af92d2e5a58f9a96bb08bc0ab4b55a16e0d7c7cd435d86ba0d641b18fda86bb3f7c1ae909496974e0485b4b3184624aba590c5ab0cf620bcbdb4b0f81e644c421f834e95f7111497d4ae580524724b8a453b8a76039a420c84126612b3631c827f2b8d2ace09896a0952f1614402489f8f120eba2ffc135075d0356b4d8b650b7e03545a58afb088a2da441785ff16ce5a6c7588b648bff16fc06a8b4b15f611145b4969b16ca17fc54b843f16620f2444f8829217117fe06a8b4b113e12042ff8ae501aa2d2c2df96b5159a5a6c5b28415088210fc2228b0f16622da498c88d312fe4f14b588b668bff03545a585bf113e5a6c5b28ab3161e2bec21f844516622da441786dd23de260448a80d5169616fcb5a8acd113e49142ff4afb81aa2d2c44f848095671104a3d489f9566209c06a8b4b10962d9c4228b690f820b3c59885bf113e5ad456692db12fa494c4aa8afb025610ec4c1888f02ca05fc2de98ef161e0334bf18b5c92ab17b4c2a489f952e2d545b3889f2d362d9433d8954913f03545a5884516d21f04b4d8b65059e2cc41e485af0efe209c2df87a926a6256421d843924c62b34587940702de53ec5ae42cf9566) (q (ReplayFast.packedGroup 6 0x284450583db0e8a5bc4bf349fd93e620ecbc483eb0bde00540138023003a1f3441e998b268a29f450395af13be27f42558ea52237049cc024a7d907a29f288ac48f2cea27c48938fb70ac6445253ec83b032a59d44f383c321a1292e2478015004e5accb438a198ed6045a4f9c9f3141d16fe9a58a7d2d0a2734248855b0b7a597c9a585bf14e6292cbff8a708b7f12442ad85bd2cbe0fac9a585ab0cf6446c50c85bea2374d2c4ea4a198b7a00540138023003a1f143a285e9245e1dec3bf99132db604c450c49c1ad3e27344dd86210c361bc4b4f9789138627044ee4e9f832a27e24e0d5cd12fe1b6c3be883b0bde677c4e084ab0a9219ec892911b1d3e262c2fa9442b3bf107441d905f138129f641c883b14f927ce0ca89f2b3bb06544c556f588325bd2cedc74522ee25b49d559d98e8a298acebc101269167563e6998ab3a75acca729686911b05a444653758dbe4dd2917c7e924a648bace8c48f002a124c011939b0aa2213c28e851b0da2031a7c9c3bb06563e4aad2c44f2b49673e227847ea04b40941c490bead3f5a7cce6d24d13755a7eb4f8999339706444c859c98ea2495ace3c7c70f8a29fab4fd9c12d3e262a9b0c3bf26c15a7eb4f923d33925984ce389aeb39320cc41c8a7eb38f48f44ea99c7132249044be92530bda640c35d85ed02ce221409885c3091e124c0ad80fd281a05e2ce3d69f13b9671620e99c2ad3f04c4b4f545b824e516c92059c38f8e1b6c40459c1832a2642cdfc195141566f62478015004e5accb438765022d66de3c499b6b3771f4c8d554bb8b5252eacdcc5b70ae946ae0b791aab34716dccd159b78b765b6ac72c23331c966d622680e4b36717742d059b1864607841934e039c061b7c6cd59af85b646dacccc87310ee02f400080cea6fb0d8c9be407b899201ea9b3d1650b824d9ac25c69f2b295f0602681ca90ab21fc56b44ad895612b442a44d589aa11349b58b0a9b1716e496544d5889a114458a84d5089a20ac4178d8b09aa48f4226882f16211356224844d160a6664920897f124e1e0426a95b7249a66ba6d0c54d0bf9135622684d515125ac45894d8ba49a368226ad999248225fc493878109aa11346c1924d1621360e2d2867b3095135606a844d08a22c54ab288270b624b2c92799990892113420a87c709aa362c6d08781248216ac33d897f26a6249c1de83c90f42360cbe08bd489ab66643e3924f0892113420a84d5335f113458844d5aaca209c8c185470b624f142d5877d0cf625fc9a98927120a1e8439d9687092a132c26a84ab00e250b458283c9179f15345e75999888611345835981962a2c4c9338b10aadf047c006956eb2ff20a41e49392a7cf20a49e2874527cd4bf608992fcb1d3044c9255333a67a4ccac19c8292725607e0cd865d10b554b6a9681ccae8f05dc62b54b9a9723e6c0a78eb2a973052c0a48ed6a4df16f40af51d7a9be1ee2819d24f0eed314e11b94b9048128de0fb917e89ef10bc3c0926f24810c7e33d90d082a3314c27b815115fe2a8c18f8a371af74b2c2c992a6946f0c7c51a8af7247a2bd457e997f0b7a65a42fc8aed0a8e43345804a3588ba607a18fd23d1af6475c57a831f076e0f0c8198d5f146e28d49a585bd026263a40af815b2fe6119cb5cc07f02124ca601494392545475e57b929710965ac42fe854715fa0f1c1e48ad517762f14217848706060c6ca4c8aec9af72bdc91e91d7252e212cb5892cb1af655942d18afd17862bcc5808a8701aa10bc2f887c72482049c2a985eb26a625f44c1890d22c612fccb251d795ee48f45e18af515fa16ac994934b15e62c04b5c87c7211719ec9a9503387820f0c5e04d7b8f021dfc6bd4c5382a22bc227bcaff09ee5ac46298af489ef666455e415195fe054481984f716024c0441e8af50f2e2bb45e1830d15ee12f433d91110646422a888c7cd306513de27b911126022bd491e998089ef4e24888449d89ee13cc24e91d6a22348f46bd5033a74a2c020a8caff206605448885351908e16ec9a84151b3622a8ccd79747178666cc57a818f02a166ce5518195335d554625585490db65544adf59b195465d1ccbf884b3195344607f85eb1a2166beba38a86b35b07f483253ef8eb24fbaba3d747335726844cf8abd3337117cc9f5747ad622bd49e7c191154540ce57f90332e8e4f3acbfd32915e95d1e5438aed2d622bd42de8af70bf2151c86653cf95fe444691e8afca0672bfc888923d206665fc57b8aed084e2f0c36e905ea2232bfc8198af5247a050cccd8bc302a232f2819caed17861b74819911115ea109c57b8195247a417c628511190961124a7850938a661bda819caed2066151c9e786dd17862bdc2fe884b15ea109c57e905f8efa0f6cba3991ea0672bb436e880317862bdc923923d31c266ac57a884b089217f4ca4911120be10cc15482b91ada424c819867b23e64492cd5caf715fa433621390ccb353178c28d59a7801e073a937c8d5024e0cac93759a58f1a0d1c1d759a3822615e2a53c9c5068a227a9a3c4452f864d1c19d92ab02e6529acd0c11330e5667e4268484b33b032498759958116102ac5fc2e306455f0639d989aa97b037c9ca53558b4e1d14be04af7a6d62bda919c2e3090935e6080891a978735e45e1882f160135e691d8afc997f04f43c493f098a756ec5514bc3a476) (ReplayFast.packedGroup 6 0x3d4eb4883789df70c74b8241edb26207b2769c5a728c53b3e22b97d2810700340414ec98b4e4c4a75dc8392fa93a7e0b9917c9bcf20a4b394d8b906e4c0a53fc83b30d129e62f4949494ef1e34c0d4a738852586a538c03d093129be03591ba94c71b1cbae81eb83d60eca52ec7db2869296601f920e94af0184af64a5588ce135423742f585ea574a529c639225d2946155809d2c25293e84c838f2179081e1038a4f2296087410d8ec8949f081c7628fff043e403a103ca4f14a208141038edc94a3293c767820d20c9293e101820b04123b4a524ca4f14926304101820b1fad293e5279997041e085c8014a4f9f823efc10e8fc6949307ec10099ac948f179c2cc8186948706940078023015a13e251fc1c9038e183c0078266942b6384130816d03110b3e4138a8515ba2a8457499d7059d021e2e0808702b1281e503902f056e3d4a503c2b305623dea502c27d140a0acc1588efe940b3c3c15b8efa93eb401484682c71eb90bbe17795d493e304f4bbb49ed82ee02e24f5c611271527a641c842722b5262e18b98028a8b1bbc2a245798dde04c423280df0a8a06342cd93c08197026406591a286f30de44c58579032226ea4f3c0150c421894011861b0c2610fc955833b2d0a10243b7837d13ce57dcbf481ca93cf0cecb72941d04c9270e39d8745334603524e0c1b722f5262e2bc8a0513820de44c59913142127064e083792cee26ea4e0d9cb06f11b862c893228af329dc1bcc98b0f2e0de44e180150c42009c30d8999222a15e450189e714ba27ac5258a5702321b849cd89c08dc344541bc857913d2280c4f5884b0dc127ae2bc83791316266488a89e714ba280c4f48a5913d635e452b49eb86f215e44e1898b133244544f38a5d140627a49f18a430b5e123cb43873b13d6123c1bc85792d665a1c1bb911513d226644c58023003a0f6c1e48a551b16291a4f5c6db2a79279e50189e9252e1b860ca8a548af3266492389c31316266488a86e10b2605bc75d8797004600744f392970886546c06480e50af227549b585fb104e27d44f589f913e227b24faca15140e27c636d89f493d7277436d89f51af229c22bcc48f2d0e44942bc49e79376262c88a89e7133205bc75d8a3f13d611c43cb884f091e005431280270c26559408c89f10ede43124f8d9bf13e128fe4cc87d9235527ae41b883114fd1b864cc92c30dc1279e1ed83c313cd1b864cc816f1d7644544c587972f1e168c2d886e1254e45044f58a6b1492298c537841532fd27d625593e1130224542a4852e8dc3262c3cb89992f1e16c42dc85a302de3aec88a89c32d92450420a86e1106e27d452789e714a60f6c9c949f5882a11c474f83c3106e00540138023003a4e4c4f8819513fd1b862f789f514f2294451f8de714e629fc2a981270dc212ac2c5897f323d44564cc898b0f2e04c4a9a96670b7a4452b33c999263654d61bc89b4a80b244c4bf955092471dfc0938922a51f0dcc1ba857aa24b123c2ba837708120b5423e4579891e005401381172f2215e288ad2472f1d3a7e5378e9f14293ede7db928e9f7750147dbc59f258529f619d949a92db1d1441b877d12da25724e0c6f1105e27024c5c98b1332672c53e4ebb8926156cb334ea58db620cc40549fb8bd267224c5ca7d06f226d44fd99c1131529f6ce689cc94f7087410b8eba94eb1b6c3c08804944b158c7d44a2182de546a505c6e108723dd24fdc023003a2acccb480e486f35a7c1bc89cc93bf1f1c9fc437986f2277ccc183eb106a20bc4fd8a11141628524fdc82f07d627ec50589dc93f720bc41a89f514fe4a5c51249df86f25a7c4e18015004e008c00e89fb14ea277c2d78a2113fe292cc648a11091e5a1c39d85b1142a1df4a03897f124e17e43d085512b5d28864e1837913f6188430d8a2114fa1bc47528a7914f6212c36d91029d4b29f451089c306f227ecb4f8a7513be16bc1f5848f0ab6009c011801d2d665a1c52591f10e765e3453f99c702ea1b6ca9d83c914a2362e224813d03160eac23e82db01c929f651089c306f227ecb4f8a7513be0fac94b8a0b144928864e1837913f65a7c53a89df14fa4a5cc64818f144129f63e2848f01aa5a1c39d93ab12d6498c9fc89dc94eb5ac4b4280d493bf123c4f889df2d0e292c39d89f527561f144b5926327f263244fc49fb86f25a7c4e180150c4a009c309856113f6046453a87e10f8a1d143b78a7d13be4eac4b5926327f227e4422939b2f12445253eca7533ae264253ac99113aa00542b0802713f604641bc969f07d6270c310861b1096282c3788d8b13835e2453a810113f259d44e04a759f6e3eec33d86db14e927ee1bc96b113aa5a7c1bc8a7d2d32285448d80fd14ee519409889fa94fb1894b5885bd07d618849a480fd2d5a5a643ef978f0262662a505d6ab33a927f64b697f08b671d14917437993fa0de44dd969f0b66264441d85b933a26774b34934b135e5ffc4ea496d92da45da2d9c99101aa26ecb4f85b32d0a67722d9c3790b665a7c2478015004e15d4943876b022e4d2cce849fdad3e27324f9c8333389270636d91248b7f04f4bed4379ad3e5e244dd89c3091e005401389c10b7e27cc4fe85612d665a1c08b837906a6282cad789df07b642c2505c195091e59d47f490b121ca00f431f83d92a6a12624fec9fd13e620eccee95af13be))))) (q (q (q (ReplayFast.packedGroup 6 0x39dc1018601234a3a2c71184972b723a1a124c26f0136092471f8e5d049f00cc19a424980aa0d4c005824904de026c73a8e611ca6579c0fd9636849309bc01a8249112a182417981ac849309bc04d855d0abe46cc45695e71d0239a410782a72b2a092430283eb11d6076202ace49001639cc1a98055049e09bc04d8e8f1cee395caf391e50c11093e1ba8e9080ab068c121855d0ab6180402a8e8b0cca089c32384972c8618ac74386c9232501560058601006609bc04d8353066a068c137809b0aba156c7408e5d1d4218243328895115a015434d869f0c5619047534055849e09341f582a900a918063838e8e80ab15742af8e752e463a62005ce490c0e00d4137809b033a0d4c07688af0016579c45888b3231a230c0d681b503f2084c0fd86010c060cdc42c838700aa398cb0f8e7a801722bc303800b006a09bc04d83530f6e0bce0fd8e62801722bc00583ed1cf222bc303803504de026c1a98e8105e61ede3db95d085e70bcc33581f90422582471048af8c0e00d4137809b06a618243dbc7b7113921c62ae855b28fd181e3038e5690cb1aec35388ba8c0f39dc00583ed065209bc1218303016e15742ad85990b1a0684432860710e20dfc7428e8f0ca20bcc335862b10f21a9c0ae9535053e2ed243cc2252c1121c619482ab034215742ad837f1d1e38e4328866b05ea18ac11386a710db3a2c3898e8c8c0f39dc137809b06a6181c1538e41006627b40a5817710e221e4c7b46079cee0ca42cb8599076221947328607071209bc1218303016e392414f8177189d181e1c481a106a615742ad864d1d1e1a9c315865710da228c46088af2b2a181c19b80ed1c91231632e81d890db080c1c481d890cb026c13795e7116621cc4624335866a579a19cc71b1d25002e0058e4704de026c019886501da00cc137809b06a60ce4303824f066b1edc459400b84de026c1a9800b066a21b4462ce49006627b245dc55d0ab6068c33581f30c5606fc1c086491cb50cd64568881049e0924a668607054e0cd419c838701da38dc47b8e408017002c7474865918a1ede43989ec801709bc04d82ad2bce22c445688bb10ca23e40058e488c1300d410781ac8017230c137809b033a0d4c01980ed126a0ce41c383890c12002c02a831503f21eda47cc7071d152196724809b04de579c45888c3231a06741a9803301da24d419c838707120efc30086090366002c02a87071cae3a2c3db82271cc91edeb0f8e648c77125c31d82311cdd18ee47c863b0b1a1664323826b039601340ae85590f6e158c73b953502ee2e0a3dbc64703960134724463b892e23e439d864703425a4431d81cb15aa013443287b7116b158c72447b78b1a16640ae8559177e1edc71081491c8d1ede2c6859902ba15645df85df0ab6165c1e283dd07ae35946ba8af52676271c93687b708f635dc6b58cbb086a3892432c58d0b3205742ac8e6d1c8638748c7463b852639ba24bc495016e176c2908e6b04de23e431d8489013606842ac85990b1a51f424b81f9044e06dc43288b501fa158c0ae814b177d22d611381f91cd609bc04d8e8f0d42579c45a88fd1c32386c1b9981f0e52387a47ec26f0136469473248659c423a048d28e62892f39dc47c8939092e0dcc724449791f20684a3e8e6b04de125c711803701360d4c7478e732bce469439488b11cca230c432866512de4a0425e8076892f0684a3e826f0c7600dc04d86470436080c7148e1b2bce199445888fd0d2a12f424b49398ac603f42c6859902ba156473b8e232a6a086c5d748f99cd60684b19826b2d220a4ca3e89391cde026c01d88f9115a579c7474939ad2258cc11980371cd6026c49c55e7855a579a49cc1a128fa0a4c135863b0912191c0ce8e491cde3a3c1b982ad0d4239cc1268729116223f449c84970cae12f434a5691892a02dcae1567f8f3a0e2459951c3acce0acc10291c2acef16642c6815eaceb12f48cf5673a3261934290566f8cb6630ab33c2b3303151f632f947caccb1d443a38d749abb357c3a28d5ca8fb15742ad864128f9586e35386f4abdb16342fd55d5829e24a2ae9c79d15cd570e2ed8520aa7b0164aef510d902e213a725c03f0ab6157c051910c9c4b392c0a68e24aa6b39240a68e229c3b390c0a68e1caa3716342f34fd18a4a3c76af288a910ee0342784d0711e4209dc81b4f039e0609e413e826f1fa13c0e7818f0904da3c72781c27104f63c0aa70c27904fa396aa4ac60d0c1e1bcaa3bc1c30541518e00e802301c150d632482a08a73165429c85e6a7f302b407053e196d620b45b64b4b969653847c083631f594f0664d875119310d761ae98cea72704d41d8538ba716372c41c8dbea71720ec41a8dc0a6fb190c3ba51a58d420af4af891a504994c8e201966e94af08a452b531381e60462981c16f28ed4b9ec278b12a38326ec18689a4a3771f64c2451a3858264221d6c47b0759173641b85cca2fb00c4ae1425f8b4e097a764c5e91d9124a60168928a2f717b4c8149df905e277a8adc82f27f1452e1db92e6a29301fcc295125826a65ba84dc5a932c918e631c909aa22b20ccc5a4a718c7e29c2528c27114a1431614691c0a17b08549be50998d4e4a22802c5a930753f1e41493e08f5f1cb43d74fc185da452253bc7db14ed3efeb3f83789ebb0a44b324a2f852e28ba35bc0b30d6d) (q (ReplayFast.packedGroup 6 0x1efc2fd927d104e33e42d392508f6f1a7c1db87d90faa0d2c20a87cd0bca061c098811b24fa1dcc5aa90948e0310542f28593030e1f6430184210b62168c3df8c3319ee041441c891c8d3f108420a87d918ea338c34f819517d11ace3a390b68d3f17949a744218fb2108420d819118e919ae8d88651318d181e3ec87d50b8604d4915975f02b5180e301860703221f34568465790322044871463ba0020b1c839402b876e42ac7b090951f36107c19681170056011c0208f271dae026402b88748c0f180c3ec87cd0bca181c31d818702620654601463b8f9a1f6440981952662300a303c6030fb21f542f2942306961f34303832b0cae204c0c381310c75195e998863b832a2fd2303c5e528461f340ca860717ea182609893311026061a303c7d70f9a1f643df83b7082e4b2484e88e31026206423288d321460e54303933117a9181e16382bd1ebe63b481e460591be23b2301c7cd156d156e10c8fc285d349f458082e90e76054455185ed24ae06442ad45898a9a13fc9fb939685d32a8c2c482e915aa0efc5e18191157a65a44208af31602105c920898511ea5ba423c460188a6497a2c4d3cf0ab766ac57842e995460ba4add44978e0245ea174d4530b8604c465f840b24e6010403f8b0115e2108c1744339876e0c56195909485d32bdc0a88bc3133e2c044d08af12866260448a85f90a8e153457c86db095614bc0649436856b1164a1d42a78236519a127c5892c9235ba109c7e102a1025e17598e080770b9cc7040338b2e16641d7400b8076025c0058e6b034a15742ad85950b2e0ce4356824f00660dec8e98671092d00ce127809700663a643838e948067025c01982b51d1d00ce1a9803300760a9c10982e9035a225c45e83032d9e0c52154c55d0ab20aa224bc62b0c920e12127c3392bda00ec1278641070a0d9e2ae85592bf90ce604b8e8d0e023a3a19ac2b311890ba601d8e5685531fdc3b7428daf36093e3fb838484270cd401dc03b012e23e474741b584fa3a32076ce511d52158c74d403b816e176c24b803b012e3a4c3858e8e8077002c73590c5067219941b38033012e15643fb8e651c4639247478e91005a599c02c88a3115223ec434803b01d900ce0058e6b03f200cc10182050426093c14681b4849f00cc0fd82031ca9084e0198203012e3a043808e7e836b562471040339cca07e404b800b1cd60d4c0da803305d2084cc918665049e5384154820f1cfe24bc380889d1c7a21ccc6242a98cca093c72e87011cb5093e0d2855d0ab60aa2109c2e90426093c72c4213841e084c73d42e983f2002c73581a5016e176c17483390c0621e4300825323261482301ce23043639da300c55b0abe010caf144978a42176c2ac919f09be147a19cc1a50aba156c356864d0c550ba633282e90436087c73d42e98cca0ba4713821d1c410ba6332860d03f2002c735804303960a341748e9d043a39fa174c665012e65aa0dac1b50cca393c10e8e46836b0d4c0058e6b036a07e41748e190436391a174c1a5016e176c2ad855f008621e4030802904a659ccc8341b583f215641538e3f04f2084c1088e4f1c32648cadc8e371c9a026431f889903690aa63569338812f025c73b42498322033a076c0772cea3a1a04bc00b1cd61acc0d285970b320aa40d482e904d609f4ae2860504920bb4aba826507f6005c04b8e491d1a38e47458e7310ca00cc10e819f01da39941d882b100b659bc1c48a3b2f2909260058e6b034a1acc154860505d209f413582491d1a3a2c17983388493002c73581a50d660aa430282e904d6571413e85970b1a09243dc86010c06125a302c55d0ab6197c323862a8c073a34301879d1d21180e0d2947d1d15125e18884968c030e3474244978b2e16640e883b304060d4c2ae855b1a720f840df88d70c5646cc32b82af318638ea177c8db114d09261bf8e6504920cec49d42e98552002c73586b3034a15742ad82ef0cd60ba431581bf0386194469492bb2ae90bbe154800b1cd61acc0d2855d0ab6125c31581bf0386191c1778ad4892f399432f82ef0cae0aa40058e6b092e571472480331c720264c6188a310de02f224bc00b1cd60a3443642ef8406087473342a9801639ac0d28303016e125c1358385054621c432b866b05520dec0058e6b06a60fec17786091cad0bbe44a91b31cca3a14157c2af2bd50aa6181800b1cd6069435983850552125c05b82a310e219ac524865704d60d4c1778e570c1222548d98e393186399224bc00b1cd61acc0d2830306f60e14124833b12760aa402a833584f2395a154c55d0ab6523a124c55d0abe165c2cc957506a20ba417683b280ab08e45248ad48017392405b8e7700160154137824306060d4c12483850532395c5e18609112a22b474982a91d1a0bce35386490fee1b4a154c26f0136612cb098a5105520bca124c0b71cee092400581a700aa090c1818375092e06dc14f947d0b1a165c3dc85591d220cd47458e870f3a08746a8449780160dd473b824904de090c2ac85970b1a3a4419a8e870ac618ec3dc8e8b0f3a35d219ac559233e144c26f886c85e73a1473298a91c710a9e01a80331c7d093e10e8e54849302dc2ed851f1d12002c02a81a728fa1c74745400b801639ca02ac00b04de026c02a8e75049e391202ac24900aa0dd4137809b048615647328e8f1d22) (ReplayFast.packedGroup 6 0x347c1e28d7c94a349f42ad8acd16464e6c6978697106a43ea51dca5114752b363f6802b0672156c9cd98c91156024c08d945f32423bbc8958ebc94a321140154a3b890200aa4f6d39b3192024c08d945f13d9285e5a5975f06b927b6c90896f9dde3bc43f18eea927720d493e8cdc927319f444348ab8f9a49f44554935a52e00aa497c1a3034a0be244ccbd117e222645d748fda896003441048f9b19200aa44cc3b90656226247bc7731a2623dc5ce8b9b22722e4247bc0ff1f2e3e7c1ea94f291d7063c50b48e7801a500245ec18f1515226621581d325c1221eb7893aa8fdb5a64015436f82ce17b4195842d07e6238c47388df1192221c447896b06de0db40bc98d70fda00d413f83b9013222645664785906a4d22380cfe306ae3f72335d76d0cd5106e20d8ec68843079c1d9402ba4fa00ac58d870108420ce401587d50f9a1f64baf87848e031084421802b117a1c02462d565023522f61958315212a0ef46064701884200ac2f287008f0b1a7c3c288bb820a03fc605480f801e4f72380d5d728462caa210c7cd0fb20ce42ad884302ce17b401587d50f7e22ec45e870101fa5d7cab28827101e204c5a68747260a10844b580b7118a237c1fb832b0bfe2caa462c243118a0fb487087712df619247f282a12ce22bd2462d0a50ee25bec792943515e922f645d87cd0672156c421802b271a17b4998882724f225d448f8b4d263e035245dc02b163521c641a9304908749f401587d91672210c3ec8339252e5a6466b818f17b5210e2ad83392d3217b43ec87bf10861d1c41a87e912ea247c98f8871252e632467b48718fb2063cc648bfe90871f646009297031e33e219cc87106722114998884324fa2e12421c55b106a210a455d8c90ee5210e438884526620ce45bb855b0fb22dec94b8b712a3a2de4977844b0e8e1e5c3e698c90ee6444c218817d16ea48cc7bf431587760c52304c8430faa1f34b5b860920650ce693e855b00561f543e687d9067231946338c6f108a4a5c61788bb0f22112c45583dd027230f40f08c55086255943b98c6d0e8a5432455c02b0672319c422855b0f9a63244558c6e91770ce40158c67108a31bc2ad87cd18c60f24c6488ab98da1d143b9883521a9216e42d88aa86731f3445d87730286046c19c886501a90ce63e688bb0ee6050c64c93c1067122eec648870915f19f487d487180562ab2436c103191921961ea81030e963e7a301c6032561216636f90a88ab71f3455b855b0f9a00acb4c8b4e9083191432192868ab721b4420884525de219442c855b0f9a49f4c64811b0ee621c41ea88758776378a438c0ff031e344c7cf486d90ca216401587cd031e341a432c8590ab600ac94b87cd0fb237ac3ea85e528460d2c6ec988d06292166420855b00561f346078859252e2e7a42cc7cd0fb2300c3df884525de2fd4a82927d184521063e6881110824cc454d48419022559440881430236156c07f881900561f3493e84810f091eee0c78ad08f0b1dcc9c68fac8ab700ac3e68dc10ab64a5c66f455b8f9a31c42ad87cd00565a646e04571802202422adc18f17c900ae01585710f0a49f43e685e5284636bc6e583c30fb236dc20b84712716156a3c2c02b0ae21f34638819119bd15c62f285710f0a1eec409934e8f774cc42b8c7bb0fb200ac42088372f96156c2b8841718ca06545ed45718fb200ac3dd8841106e5f2c3cb855b2f8e1f541a587d70bca15c46d348418056210493e8c6e908349f4015819517c51eee2f294230f0b49f4015878518de32bc61747858056195e0c88ac08c131e142dd94530c07190c3dd43398ac2046c7d681052a1100ae0158603067220dc1e7855b8cae42aa19cc7d90c0600ac93e855b0c121f542f294230696320c19c8c788c131f643ea85e528460d2c420860908e2375c84a819518020cac5f948418bda1efc41b83cf1b1625dc47a847906065b3c32bc8132171156e015855b0322195c1e7819515064cc440990aa8caf49f42ad860783222b3a2add27d0c06156c40987bf266255943038caf03262e12303cc3916e230dc41b94ba8ab749f401586030f9a1f542ad8c39106e1d1c32b90e121be1dcc3b885b1301a190c86e86fb21b5156e6578ab48837156c80d402ba4fa179401594230c061f643038a9f083632bc64146078322179401594230c0e1ede0ca8a828d3f16c48fb46078056105430187d90d3e181c3db8caf0322320a3dbc4150056181c34f85e52846180c3ec8c330bda1794a1181350f221f543e687d90f7e33e46c58975123e4c7c67b87012ebe0eba34fc5e50056508c3e687d90faa106c34f975f24d21c043b98d1308e642da380c5b723ed1a7e0158415245510862f68167260e4eaa015c4150fb21f543eb85e506961084015998524fa15c49a78ac28ae31054c5d96cf212a0fb4821857103120b54c764571986206545c8402ba4fa1edc380869f076e10843ec87d50696180c3e685dd23ee00ac943848f0ae2555ca9f884106ba03bc3299219252915c6943848f076e10543ec8841216e068c3a3993f19f100ae3e687d50f6e1c048fb869f08421f641a585e528ae1dc4b7d8643158a10549a783b7082a2104a9281170056003402081f503ee0b6c120402b876e42540cf80fd0ae200ac24490ac908342541c790088f6f1c0421086030fb21edc6198cf70fb2))) (q (ReplayFast.packedGroup 6 0x349621984391b4d1c067cc87011f05348e3c483b29a43007c00880c69a3f003cab64d13a742099a67bc651290d32ee02181c6994311242424c8d905e31ca3c7c60d27b11bae375878f31152ebe3329609175d31b622591248dc31b842fd4c6382b604bc50d4c1d89be175a5ead489026a4aac19d98a0975f04d49cf91650d2d24a64348928949b1e4409e83b328160bd40c5499b8226055a228d2192c110b3e33d8d48827304e418c831d059e11442de942d0262519499885f908f662c419c8bd52e89114694b830308a2105423d899b249a2b9a4cdd39b0bfa151c60e8aea88a34a5c2408827109a212c5738ae908a25cb456b8a4d17662dcca5887c112fa494c9678baf23064dac2a396af228911465758ad70f8216bc56d86dd079210e49a990bf2dde4dec37b42cfa52e112492398cb326249344258ae706722ba45758a85059e2a844cd8adc867364fc2de801d002a0de4a1684510bf104e609c831d067230bc51d897914765ab407e96b1246e2b9c627cae9186f035448d8aea985f112cc4e4c1d95ae5264570433986320c7456b8adb06722aec0959703108a2b749b585fd15c215344468ae286730c7455d831915ae10dc181993715d647bc3c0897f124e4dac9268ae115ce56dca4c8a850a8e5f7a09cc31d027211ec19c933114752ffeab2811e97e31794a8a4339827211ec998833897ab01045e8c05d08a3153c0484339867204e4228844908860c74c9b8add15d62b6c27b8a84976b312c4158c4c86730c7456c4139863a2b6409c8481104e0c6418e8339109a5c0c4258bb515cd2efe3a387c10dba56fc2f69694976b2aec56b8aa115d22bac5c1c5ed0e8e455a528c7c12d2a5aa219cc13906325494912816f248e4a9c2c9813b14a22d54142833916952d562049507081d294692395292a4a56f420489e3afc61e1243cc7d330b504e62408319063a2b645288b55147604e42de89e328820eacb2c860d10f1278e426884b13c504e60e68157270e010cb2c952d0c1a1844b048138839b0134baf861103992d5618e831915b254945c1834906320c7456b831d15ba2b6c566c42b24ed294618e831909020d8c5da8b55170621145288acd1a412ed66918bb517062d564228b54976b21145284363a1563f945da836306c243848f88fa2976b42ac7f2835521392e8e415882f1aa52e6e0b394549707549409e818b13e2505c8db4b55b2823282566c42f1a4d29465288433085634f2528cd37087234fa51dca3b150929365d18ba708722eca51dcabb031e2a82511c5b5250d27be4f7821504363f5a4f7d06504223f824cec5f90bfa16ec427499baaca209c8c185ed0f8e200c4ce8ae7133616bc3be93e315b227bc56d926d027a11240b6818b0aa25bbc917873b310e036406d8ad70dee349421990de93df530c2a896ee93db0ef49a149e5a5ba4ff24f1cadd15d22b6c56c8ae72a3a2aea4f0d8f32add24ee3d58970926b16f4a1647c3aae6055a34ec7c30d3a1faa0acc13102b123e62dd884d2b0523de7818fd9207209cc79148eb8bd21f0441683db0efa1d149b29176914304c4b5096a30a06636c072484382364c4c1be47ed84ca1adc13181730bcd0c261e5830908f11f5622e93028f0b02b4072477780ea2284af8471b86a6047a38ac633043244ba335c6a1057a0932304c2731cad156e016921a86df16d42d04339aa7e046a015d27d00561fb419c98c902350ce6304802b252e211449a836f089e1fb419c855b10861f543e687d90d3e4d3433587472afa063c60e466b8d3e1dcc33580ff1f5919ae2f68c1d17361c54438951d12e219ac49397c931322eba38ac835183919ae0c78bf08c1324d43f683390ab61f342b08751020a046c93e87731f590e5e3ea87d724fe54ba1b7c02b06de0e5c2259930872f1fb41b7802b06720e5c4f1929711d50e5e3f6836f3072068430a81a700560ce42ad88430faa1f341cb856106b71ddc1ad4397872e209c30498c913dd18260d380ff1f265594526439782ce17b41cb80ff0342069c4228f991f050e5e4f089e513de10acc0e994686df1fb447c811b126a00ac42183390ab619ac1cb818f06de2fc4a8e927d18390dbe082836f249a1e145f9436f820a1d443df836e872f063c22587cd108a18243b98397020a2f4460e84310e8e54321cbc39717a2307421887471f610e5e3a883971f7a10c441a8bd28cd71fb447c893500560ce4421855b11ee19ac94b860917362e7408287848cd700ac47b87ed11f2046c49a866b0672156c3ea87cd01fe211494b860925de344c3b98fbd1f2220d438a871b14463ee47da8641292123de3f688f9023624d4015833910861f643ea834b0f9a4a5c93e88f6926b00ac94b87ed067222ae45e8ac09027583c85f466b926a1fb401583390ab6210c3ea87d70f9a1f6451d8813089620641a5866b063a098c4559057127622f46588245198524ee8538899065644043608af091571f643eb802b063a1f541a587ed0672156c3e68bc31276226445586c12d16428244cd3d50da619341ae466b8fb21f541a587ed0672156c3eb87cd14a219ac5c18acd12761f343ea866b0fda00ac19c855b1086059c3df89ed038e5484026955b2972517c44c49ed852627b249dc8bd12752b3685c90a7220a415c1ac8b5515992e0e142826296ab440c121986b058258347b94acd978e) (q (ReplayFast.packedGroup 6 0xffc1508e4b26162082834c0c915e22bb44cf89a115ee0fc436e80db13022be448a8549277124762d0921932a502be057924711d2457a057c5e111d202ba296c1b704a265c2057c8390bd6275c59b80af164e04140c88ad332d2247458a40af966e17ac8af96d713ba276441c85bb08e265a4559813124962c54064815f021e0c3402e802901b6028c05780ad16c61bdc36f852d16b6022c5758325077e41a2296c5610a9214b435d86c11cc22c022f0c5e1032a491c3e4518f8db62eb22f0c7cb11d217848c74e618542148428f8551233d17862f08195151917863e088390bd615840ca89fb0846495c1f88a8b0e7625f44c2925311ea45ec4aa87c926c21aec543816f150a06dc4c5941d070a0d04ac888433012013c29082a10a46176c2f083fb2a526524730518f91d245960ca8a9ca2b305bc22c9158a2bf06445695157b27a4d8289ed3f5267d25de22f926a892f498c4bb84971011449641685eb0ea26294a54511ba39204d419d96d7076200a4b0482570cde66cc20850a7a9aa15a248ec30d03a923a689e88e9214e4d2c93e8b2316d62d0408287c5107224742d2936b16ad36262de9669026a1e44b698463327d23a693e90a711d216f4b3481350f225b4c6c4999b0c0d362693e90a711d214d430348e9a14e4d2c47488272662429a474c1911b1223a485385bd24fa2dac5888acf26362d0486a911b15ce44949b597e30bf22d5c5af85470cfe23ca88dc131139a27242de85eb2fe621fca16815b16ae01fc07e81090b4a00a40b694710a06030c0c28b5f01921b7c2a484ab0a5a14bc35d8911285614826c4d27d0322429c567846513922734c9f46cf8d9e576a474d11b227a49f46c48b4115fa2dac4748b10a27b429c93e931b0c0d446e853927d0c0e11c4cb4857908ca54941bc98b101b22bf44e4911b06221cfc193906aa2571f34acd87fd0ff61b14bcb9938a24b2ccc1df8ae69b1336246e8841f1b21446e59984171681444e087995ca1ab0c3458850bf9682106458850a7a4fa42960ca8a989e13152478450a38a9a4e5a83bc13d25e141960808be29b13106420b8d88a08f11942a2952506f238622a2c4650a8a037c2cf818aa06f3d6494890368c7718ec7ac50418a16179a81dc019025e51a21c0c11907011bd630c86f4a0731bbc1bc927ea0671254a064fe384860be27ebc6e301cd257e84a9009071e42aa35fc6bb0a591af62328f108adb0324166432f8bbe06120eac751083e0edc23c96ed11da23bc35f86bd119e231c8b1836d06e215a4a89856d065e00f499081d512551f2e0ca8a9a8f93064454146f58c3e1bd206dd47101b600a22e5c58d26150e5622d883d22a25e5c94c43699fae17e2123c1d3264260fa094c167083e0cac89f92c906d2257c1ca83ef025204b42e587c90f9618f40ea824702f200d49d84fe18efa44527eec83d0bf914b639189491296243c92991ff0a593f662f7877f079219ec2a492bd0956256488d890f2aa53f5e231813d0f221544a11940b0316177c2f291af268a17d42d04fcd8f1a0eba7dec67d30893ee6146829a93cb27944be4fb5a48652327d8c5e10bc653227cfc7c1087a3e662d783dd2eb51216422844509093e5e2f085e308193e4e26a94f097ab2cfc5ea4f918bda1d1c9174bd5887e2f527c6c37f053e03f4c074f89889211f27c3c4d5316125ee224993112f53e0e4b5895491d3059c2f688e89eff6564a464f5f8d2e0f748584f2384865c4a78ac84d090d181620b832b08f218141f94f11aa4a50e40c5452b877a0cac964913d07de0e542e987cb0b0e251c29548e9b0ae23a4c7c473f8262487c39f4f09819a1de2782d2692e762712781d22d23dd3aa62298ea7826a497ca5346c98dd6262cbf686cf0d92528a750c0df06f13a7628a82a29d370944c964e8f886a05a43e38a089ceb174473a4e89826a5b624bdc5bd288225ec02096ac9d031b6c9f69340859f0b3c6a94e7fa1ea3fa413f8f30874f0e9c1d498749ceb173c9694e69aab25062733c7c124b24a6c4be4e15887a03349e54da5a5a6173ca0d4d9f886a670a68acd151c2a1b7c6d24d158dba367a0acc5bd02b114e603485950bce14e468a4e61ad7a34542f346e98dd229c272ed6b30a2a4fa272dc34d069261ec39b99609cb30124c714d5dacca357245dc201201121b645d886d16f939567788ff1043243ea729cf39220209dc82b4e519fde41d413c8f369c9f1cb43ca4e4d8b1e164433842b7a0a60adc7aa4e478fa61042722c491092614f41bc4e43a0c63c9c13e90b29c830d048e24e3f814e481cc6887fc9c77029c13347398fa60d0c3ac990d0e7138de05391c69c5318fcafd4e279e723fc413c90769c4b004c01281192df1388683a8f3704de415270fcf091c3e38841378f329c43414470fc27d04e23c5270ec5590bcd386e0098025023d05560aa98df2d053866a1c84f89b6f07844f84daf8b6e34a26d3c13523da07846c5d777076603cc9c34d7faa364b2a6bec3c52b5535de01f9979323123de78188f69aeb059c6b24d6b84c2638405881849acb1f1c1228433306e52926a8c42f0876335a694d3a71a5134fe69f8f89208e0d7c81d4d3f9a7e3e341ab90409a7f0d941ac8f869a73098c130860f334d34a6c1892869a4f1a9c8af48f791ee349c13f8fcc9a4f3c1413a8f109a4b34946bf842f1af9) (ReplayFast.packedGroup 6 0x50b2293c7890bfd13f648e83b089830b9411b43bf81fa48c2166c45f075e0ecc19e81e932e90926211841d165104b63738916815f01fc9524005815e23a42f58553000a04b4a7687cb16862dbc3e3841d106617c40b385bb08e227444ea8b130dba52344be89810322221496e892511722b441fa83f309f604c4121832924e664fca1680fd08ce01040bc8789016e0ec40e88061059a03240c29161255104b600280af11d21f2c04fcb6f168627444ea809f166a666c8ff409f883a20cc4ea89d10b764904a888985164a23d40c8936115a22ba492581310816444cb5c4005813e20e405785bb11d2001412483bf032204b41c5897d13e6523424bd7e316190e2e9cf81350f12107496e925327fa2574194873b07621ee41168bae825b107412485f1107216ec2a9847120d2119c4be8983130a4b7447a93fd092e2afc561830d0f025f8c9b5847915962b241c584ab0259125e09898b3243e50b402e97e301c90efe12488390b7611c458389b1136a27a418686dd12fa26040c89253129a2b144ae873b327e119c3c4899d0f72151ca4942498b7611c40ea841d04921e240ca87c91512534409e89e90dba25f496e925327fa2574194873b07621ee4bf1936b30ea624c37b8e708493075420e81670f8217c441c85bb0bd6154c8348249032a25f44c08983130a0c3436e8a8d25ba249445c88f508f21e049fe838907165f8c9b582cd152a2a4c293812d8b4a2432002c09f015e16ec47482a5077e04b43c4985d2cc2666c24b819124d203f427e800509811786bf18aca89fb064420e847130c60ca49fe92dd098325f4bf189f31595125ec2e966133360bc60c88ac4825b0efc152809f0f8217c441c80af0b7623a42f5855308e213040b3841d03220bc456192410f0225f44c0898325ba494c49289152fc64dac1fa9857014226745658ac90d4a09342a386db09561694459852f121a21dc09680ce85e3130420e912510720bc424b8b1722ae2b6224bc131083a0a9441c85bb24960424a1680fd021e00144be93c30bc21dec06c8337865e534a002c41d224a059c3e085f1107217ac2a9888525ba458c929892502f24ff41fa895d30ae02843528741049a22c445988c310e613f405e89f3000a00dc4c283370ace23d42d2936126d62b82178c1310982107489288390bd61584205924b010a125c3278e1b162e26a408f9241327e05ac4be8985030a4b7447a82df05e24ff423c83892001193e07e8131081601fc0428167021217844be8885301e10740b387c110724b7492983f522f6615c12186bb05d2134618b829e892f130420e9125249603f4098840b00fe02140b388390bd615841818311092e0ba40bc80b709a22c5c08f96cf248205ac4be818524a60bacb89917a89a304c40db810909a225f42f0c3f113e626ac4d79473165d134620e81670f824b7492983f5329645ea24bc7c11072220c4448496898320e459489b1136a27ec21183f11632261447a819126c22b1456e81312fe6102c260807f26510efe152809f015e09243c481d5083a06543e496bf027a117c65f80df07665bac54a82f505b61b6c83c42498f8217c441c85bb0bd6154c0ea8167083a065454692410f0225f44c0898325ba494c49289152fc64dac1fa917b30ae028454a97d91526584c36d84ab0b4a22cc486852f10ee04b412441d5832a2a3a04fc0af11d2027c8af8b45162a10641868195153a1f140b389d7107216ec2f5856102620efc59381050ea249440ea94550b4a2cdc1948b5b0f1227141d899950abe24721dfc195153a2c5418689dd13b220e42dd8471249664fca16810f08ce1e241df832509a10206040802889a32c54bf1936b16c61bdc04886df1ce246621dfd24b021e16eca1684c102622c544ee89d90bd6158443f807f16b6193c014816d28e206145b188210a06032436f85490d7e148204fc8e9015e027c8af4393920a134204fcb45032a2a743e2816713ba276441c85eb013e2c9c53c925112d6160c2c088cf227e666c59b409f82622d143e289dd13b6275c4ec88390b76154c92584c1327e666ca16810f082a2cdca1c81850bbe05b49988029010201fc03094d316b62bac3bd87830f5a1ec42d2867f26c20efcacb90cf212e39f480788ed11de23c47b187410e9a0e4c48092530b16027c34e84ac815f02bc2f088e916de3aa4781924723fd3c0e5928833166a064421183b715a265a4a768b131e0611e2754cb6f106611c475491ff83222b428f2d33506f547162a693ba9d535b5c4ea89d116de4984cb48ab30262492c59a8b130192043c36e91ef01b626045b0891526d626745ac8e4b8a8e4ee2236c3172e9902be2f088e908da02ba300c1350c01037606e97f488db11b48e28ea91c96109c89286569d5347942b08ea8a3cb064456189fb158147162dd856132d22acc09892732fc62782236c7c1107216ec2368789026a491c19d925f0762114c72589e912fa0644929895d12aa1cec55e87b9283a2eba725c191157d11b62dd84711c964714236819115862afc21186dd2fc61bdc86f51c58f8220e40c88ac308460fc44be898524a623d48bd895526c21aec174898b1575392eb6b85bb32d248945598131249650b4087805d20d225f49298e4b26d60242834c3f113d22c12725c05d02de1f0441c895d22f6255439d86bb20d206dca0e81a707f6)))) (q (q (ReplayFast.packedGroup 6 0x2b9c0b6957102bd1b1e09a868788be3c422b6c79330851346a98955905390e5e289910087170e5c37242498d8e604a069d56501a9027e0c88195000a16ec91e80d309a21564ab2918324fa209c04f856d132a26645688ad3157e09242f689e9158625f43c4813524d24e7c929838b22ea466426d9227158a582c39d86868adb027c93e99a1230615642dd819108e209245618789026a49a49cf91752de6466426d960b3122618cbaf86192fc64e02124d27d15a648f456899a1158226644ca91830a8e559441385590b76108c1f88e712a220edc4be897f130a1cec5629253120a23d4bd7968722f64d8423c8111092a2aec38987612fc64dac283988115962b242f384ab099e47240389220813f027cab2882724fa66848c18471049215b483c846731661e0cca490df0dba2c145839511160515b604f8249334248f4923856d166a2c943278b128adb2acc923816f013e09240989565104e17b4834852f92fa494c913873b05d35a1c24791830ab216ec3b097e30a0e5d142f3878723ae45a2124d565104e49f4cd09183247a16ec5938b6f049241e42b642499c362c542a3924715662cdc3a680c9076e11e4476890f2fc64dac5b1877916b5027ecd0923d32d249f404f9011054a04c48c185472aca209c2dd856d04920ba45948b1702ce1f042f681912fc64dac5978b2d0db627cca3684ab12fa2604441894912d64b7448a8ebb22f6489c1fa83f30a5e02741af961302f2666445942e9a47a49f4cb4809f3342559441390110ada1f0412481312de6460c1f88e7112fa261439d925311ea5ebcb43917b12aa4d84085848f0d760ba47368515081539b656e951115b1102e205831700fe5d3cb13829e8adb17b45938b37168a0edc0b384170656651c39d97af117e4252268c00501a9034e06a8a832306151cab2882724fa48f42dd80d309a21e242b68a8f153653445448a9d0bda1b74a46897d1302494c4a69227277a1c922b6d27d337a32fc22f82cd151e2a745428a8b083a0f2c85544d1a47a034cab2882724fa66f423884d108ce2a3c4c38a9b29a22a345448a9d02ce105c3e290691ce2193c36e897d1302261439d8a8b25ba22e447a97af07e611e408a83890ada13e2268c0d3247a5594413927d23062a3c54d8a8d153a059c20b87c50bda0fc4738915712fa1cec54292dd24a65a1c28a851307ea615c12184d1150d034e73680d3248e49f45468a89153a193c5454e6d81a6491c0b791830a8e5594413927d337a156491e85bb0eca261c54d94d1151a2a2454e83f10dba26044a687250ce61ee43b0878681a7491c93e99bd247a1164b649395130e2a6c5468a9d2a4a04ec06985ed24ae39b439d95448c0b059c3e28604a2af108c4199156a2c3105c8554e1b861a2c5252ec5bb1c351a1e52e97af2d0e013c3c485bb0f721a1c8b04e1b9c3644948e44b9b8bda2e6a8f2d7af2a8a550407783b0a2c3472470d40dd81ba4724985515f908e559289fc0fd06d9449608884a49d471024a85840e92a31b7c751471f8e3e25444a585d32535425e81c988aa0f304c4b79918331d215642dd8789336e6174934939f22ea042c19b84db30ea41969c098fb0761404609899b730ba666a166c789027a117cc118765059a3d8e08a97ae8eab66f43aa4f03b1e6451a754c4bb22e91d5690e98390b764e6c2a8849b25161d543d9988f1c3539c62f692569cdb16d43b2928c856b05bc22c97150569386e2ac87610b8f45a42e34df582160444a1c47878f0e4a748b493d29aef4c2c3ee9169253a610a527cd930dbe37d24fdc029021603ea4d7ca4f20210b3609e82cc92031e2491142cd8f120b32474c6ab0da5001648088e9000a06544198827266230923e4c1950f91240600289af1c3635dc4fd8e71120204140c885eb159e2c445a090d5026252340b387c712fa261496e916311ea0fcc184847915ce0d6443f85690b4a2d5a6bbce711c3624044d780051aee27244e68b412a22666c5994e1b920206444d780051c362b3c58892470c9e2cca70dce7132d235de0028606920300145918191135e00142f5847112023aa473885bd0bf2151c6bb89fb139227345678b1121aa2d0409886dd291a059c3e3897d1302221496e894d07ea6534391824315fa1aeca16815b008203f408480af02f20c9405b829e9aef3aa473885bd032226bc2f880050bd6154c4e489cd159e2d04ccd813102ce1f1c20e8b3324ba455c4be8ae725ba249470d97f307ea13eca16815b1aee090c03f8109005250e48b04901832206544d780051d522a647368acf120216f42fc85470fa649d40b78ab30262032458890d516661b748f7898111722534165872304861aec2089647229d3aa6738800511d239f6238971c9203105491289009ce306540028a989cdb65a456740af826226a40574e1b82620c5c0db911302b650b4368810900fe589415149a9826226a25d7d263278527ee213841d1b21275e0829064935f00144748b6c9353444c0db942d01b61b4403f88210f0a0a824aed1e506f9245e19d927b07565cd40198259243257da480c4270852333a461c16502ce33e2444c25905351eb608781c106f51e0e213842316090cde098947101b60cdc014474d966e107c58a47418b4a52a2002d23d00091afe29c85a08d3b39b4bab8ffe8c9f109c419830d23de0edc9ae45ff80e2) (q (ReplayFast.packedGroup 6 0x535c59b8313257a4b244ac85d3119e14a436c852a8a670e442998129257e228432b456d8b6204d42ac856d14ee1f4c892854d261613fc36691c90a36147cc3085d710f255aa450c191000a22841e7853323fd486e1869115084e4d728ffc83b149943062d8848f06f23d4c94387f72b05362636d87251292243e48792632aa1228645081290a6606449d68ad291430644002883b0a6604a41c892bf24362284526d1830a8e16c49b597e31499228609485b125822b4c299c1290fa60e442d88559244a65a45599183218222821c8c195072109269ad8248872304a41c8876b000a14cc525d1830a8e16c4943849525165f8c5498a950b5619ec25597b1280914ce09493c915390e460948a4b0b621564299939b0aa2127c90e928b09364e3c40788e730721d5c3fb851b2a6200a428080ef072129365649199159514ce3e480050a660f3c1ed8a8a8a67027c0028129032a2a4c41d867b09622a7441e911121a112c641d877d257a25644939263280a573488a8a95151e52f454443918c5612c4a6f84ee8253027cab28471109e492c09481352de65a141c889d123fe04d429a84631e210e46ab28129000a027c2388caf07220f3c2998979109e36245604533800a0e441ed8caf2aca04a404f8471109e2a0c3c891830b62156409e942308c614ca1c8d565104e04a41c8924b149a00146579095158a221c33d867d159252fc55d524b8f922936094813d2aca460c2d88559013e11c4427942308c61e44299d40b02da062c2d0853300d20394bed8a4c93fb17a44fe4a098f8e28221b6c36d2af946ae8d597c49c8b3914a9b5079a48e41e2744c7891d1129362318a4c8c071e24301496d92da00124e4c5e9139148ce2d398328dc320f437041cd86e6073238ac02f0e290aa632482a886cf190c1b34f9d86ea3e7284dc5eb213544962db9124813f1e5c04f5181804e6372256c48d0959417e2e099349ecb115cc944ef3b02a4faa4fec83713f93b3e2f493549b0720bc82f4cdb845a649a504c42f1411248e2d78922939f20d46c149c9906e5fc2477c3c926dd1ede0d1998c8dd302748c0441380e23bca1b6c79719b504a6094800525c60f0c0c88ad10bda06541b687b68253104c09880050dd20e4420981312de600143cb9565104e460c2a385b108e2213c4e689c9166a27444e789d316862c943bf9047082e53b4589847911da23bc47888cf11be221446387ab02525f345ac49c9a6d617b420980050f2e11c4ab2884f139a0e4409896f3104e460c2a385b11d9e5f8c4e44ecf96522cb458b87470cf6221a4e4c9c916762c742e6c4170b9927263bf85ab13924c244d38b1f208e19ec4798b02939326c458c90470cf61d1c9118b07061a3d92209c0050826258e1e183db1519104e3e583912aca209c8c185470b6200143cb84710bda213c0ca8a8f151a059c20b84130f56241e9b58a9288271f144c388f111c625c4b61847907ea1fac543830329a2090c35d84d1208d0e461c88413026a55948c185b10ab200143cb8471109e3b3cbe1965f0cd24e040af47b7953632bc54144138722491c3db85ee872300141c883c325c61e5c238841302621ba697e91aa87230e444e491fe8bdf2b440c78a9a872300142f689c906da1eda1b8cfa702ee3cc21b6ccaf2aca209c8c185470b6215849b597e325c62b24565877f0b561eac33d92bd0bde12ac478895b12c2231c48384cb092a4a1c2ba873b01fa044c917951715821744360837106da258c374839126c1425639d874731362b023dbc9c9000a32bc3db49c9aaca00143cb8471139200143cb8471082755942d897e3109e4254209522d8cfa0b3a3a6d36b2fc661d2209c7d902de491c3a692c308ba0624aa1813b0f0a104a3a6d2470e9948ae3c9941e8fb71f6c97c4ea9a8ae5d6475451e7901e3c0c8f380e4a447105c20f8b06a4370f0c1e78cd4a40f17b491393ab19f926560c88994a3af475c0c8841f157d475ec4a8ac2a3570f0c1e78b16a2f72d1459d917b167946663d59404a2f74294a0250d5a74e674a84ad07708ba05bc3ec8559212a4c2c3a68f02a14b16c42a487aa86131bac3ec927f212e18ac3bd97dd0d76545a002c00501aa0c240c8809f214a2b3c4e6c13125f9272698d884e8c9f30045f195111849181636f90fc8613559441381910b620c2404f90a516662b3c5919125026218149608b6d2a22193c5a096c91621181604f830929ee42940c88acf0262272459989cd2aca209c2388b6b109e4c6c35e8b4121aa181285fc46507150ad69e382b4a12b15640b787d90bce1404281845d2e2a46ac2d88783278e00a4986806922ea562c738c76d09451d3622c816f0fb246acb8a845932d205bc2d885590fb21d342f387830a064f1ca1d810d1ce141a620285e69df3179c28396869ce30d049da474daa861f6422d840c8613001406a8309013e06540c88a990e9a2b3a736c8410d211e0e08a84a48e9b117c2d8912531625f8ca928379139250e2278c5592736126cc128551271e44cc27846e5821653d2184c00506120352303c6db1df10c262d88309013e11c430385fb06d2213a303c09f0c0d0c2600280d5013e429497f809f0c0e027c0858111257e04d42d893312712491c41385f90a8e15342a8837916ae27245918b6d16222d0485f8b5f291a1f1c2558985279623d40648309030a) (ReplayFast.packedGroup 6 0x4d4c4be897f130a19e433a92dd124a249c47a976907ea123435280a1290a5b0c126c73d127a0932295d36b167512b62f580050b4e154c41885f1095a059c3e395cd083a25f44c0888525ba458c492894d07ea1a94295976902b603f42b481790ace174e39e87490f3a00dc23b892b0dae1c92295c77d1062486c9a98b0b0cfa2152256cb071676109c7de887f15b9125e1848081032a03542f580050aa616f42fc854702621df441885f1219a19ec24b852b0786056c07e8ed30e7a1d242df81670f8e573420e897d12fe4b7449294432ed20fd435280a1095916fe4da89b133362ca2295c005032a16f4184877d10624af44ac892724c65014ae697e31679125e2a385bd0efa17c458395cd12fe510c255849686130654cb492470b7a00142e9852b26d605bc04387d3010214cc0ca8131248e2acccb480050b7a489420a85d3061259142fc854716163ef42df8ae086132c749bd83088ba717e42a3877d1062433458283c3257a249ca0284968b7f5b5c0439969156666ec2de87e108e226a40a88323060a418a295c3d9078650b456d808b16590c264f092e4832b0654184890683ab15240ea44b1924e5012184c005010203542d3877d1062021c3f08309032a19ec2588a8f02ce1f1cae6841d12fa25fc9a992dd124e0f641e183f30f422a1454683290e7650740a88d651512117c8f644b1a4ea2a341e184b083ab19ec6c4409f810e027c295934b0b7e07540ca80872d4a2a0a2dfc08727121f220eac1d5000a020406a8087032a169c54494d1151a106441d86870e7662f2295c09f0a660204002852b22ca16f406a85a7168a2b4c4ec8b2713ba04c4ccd8b37082e03645759113285a5ae40ad4579b1623a84c9f452b800a45945698b151c3616f4238936b2fc62d6c37b8b630cf61b7c83990f7064a08d4a16446190865d9204fc08708c24d2c04f846132d22b4a04fc09f08c2386c98d830d157d027e04387d30a66001404f847108c216f49a58b2715a627744ec96d724ea04c40b78ab3166e14e41e1852b13520c8c831452b962a0c94575960d0cfa074c72f90030b4227acab14461832a021c3e48a3515390e462d38745214d0c260ca85331515021e1848087013e200c73e43098f960014043808101aa25b423992e8810f064404340d9907616fa043c391000a169c06c83090a5611842998b2516de27544e88b4315a204c4ccd883b0d7a2cd408797f3010e1dfc1e1841715d25bbc2bc87a88b7f60fc2bccca726c114ae00280d908c20c245b78b4315a22c4ca768419026214d441d8b350efe0f0c23c88ed11e2233c4938247257a2ba443f8b5888c3064418480d916de4c6c56843098f9603660c880d885e31524bd440d9800a0e443a2853305e21a342df80d92d960c24002883715822aec2b983d90cfa221c56243098f22118409a98230b7a59a4ccd40d98b7a001441b87450bd6169c29980d9158626644ca8ac10efe0f0c767942113fa1aec07e8ac50d822af436482512fda0d0c184947726d60314a2640d9854a20dc3a285a708ca4c6c2bc98b12a4a0de406c852b139225c449387a514fe26ac58b873f15b514ae9a785e306f25494c588131106e2ca44d88b190a561dfc1e18ecf0e7e043c0438ec90d76056424a92eb0a4116fe34682f10722065400287450a66174c0028837150621642df8a8f150a0f6449c45d3906e2a0c54688a11d360f0c76786c1150d0bc61c8868d0e020bc42e985350b7a001441b83bf1589174e1c8868d0e020bc43c88195000a20dc3a28a8315122a3c09e846308322e6c19483ae85e322fc00288cb05e2174c56148cb8b7a001441b813111962ca49b19348919720dc3a285a70efe0f0c911868713fa0c3458348bf832a0014450ca8d0ba62a3a380c68d07220654299870110b24c6c2b98ac090b32a2c83b8a828e0300140ca8701263620dc3a285a7157e2b0c8eb88588e0320dc3a285a70e01216618686868e032a34544841f29a21a1a1dfc3bf26911a1e1e186868d1b027c238884f26624592343d3270f49195e281943c893b1a342a894810939174e3bf83c313f914ce0c88005079e0204299883b01aa169c2f581050e9623344658ff5025206a4194867b0cfa1dfc2e981950cae4d2ca6b8b5b297e2baa32bc3530236195c5d08331172d195e32b93891539195e59b883d0e01174e002809f010203541a987730e960f3c85b4533800a0f3c04088310efa04a406a439181020352094c5eb020a619a040c1910ba6020429981290722001441892bf0b6211c48608b19134e2b04ae6897f23064dac2a38b1d0f5643348d5999b1605174e040812907224afc998883d164d02060c8936b010114ae4da89b11e222c1a040c00501021df441883cf2436200c299839102524494860852b02ce2824ae6897f149a249c09892bd165a26f43438b0a8a5716c4bf1917a810306442998391025216c4002852b0ba620ecc1283cf257e4cc4098883d23064dec5a289d913ba151c5b18081297e2bac33e88f30d0e2c52040c9dd13b22d14098847125ca2cdc08588bf0656105c32b8df5030a05b4040465796c62c5423386f710b114ae09485b10a56174e9608ad28a57001441d812921820e4489283cf0a6616c49988131107a460cbf18b4516c627645ad85470cf612ac85288f311e2238c4898b151e22105422f96c308f2))) (q (ReplayFast.packedGroup 6 0x37ac7058d990f8e10ccb54897d22c64c7cbd08e068d7b1f2427e86bd0f491f2609a85bd0f1241e493489c50abe03cc3d7c74d07611e960028d971bd210cc3a497a11c091d26a548a790b022ebc4b546bd8f2e5c7227ec1350b7a00147078ded2f3e1af4706878920f249a470489c524a2157c07985a509fa52fc6fe46bd800a383c3cb80d912ea247c98f97a11c111a9618480050d4a2f745c78bc717b62f9c5f2926d086605ac9268be30d7a1d2434646a586121a143528b9f17422e345c98bbf173a5adc39d8fb5240d1a96936816b0d262a6c92685ed0d4a30045e9948d12fa494c9138a790e931cecaa280d48d4b17b43a3922712d625d4931891f1f8e4c7c06a91830dba2f2c4ef8bce8d2749b4926813d0892062c0b58c2713f227dc6028c250e8e03644ba8971123e249c98f80d50b6255148ca97c902722ecc4f883af00ce1ebc7348d708d0b001454843098612491c5609247026a1a9421f96ad08fa120418e8139109a2b4c3498d1719a20f4c36e867d216a1a1485846938b7a12044268ad30bda1a4c39ec74707a6489c85b897128ae5db4493989f1fbe22ec3d146a5a48e19d60028ac68caf1e2409a91750ab216f41d783b3068e48640368a5c86130c249238b8e86130c2421f9247173e2e845c68bbf24b62e72184c005248e2e5209bc13706121a9439e846f0cea195c3a4925b19d51d2639e86750cae36143a4924d19b91d26a8887a519f519d668d8cef19a6338467e85ed10be059cca387470ea219d468c473d8e921cf491b8b328e7b1d2439e87c9246e2c8a3e4d5110f921e949268df68f4b54442f687a5286603544be87512d251f26098841508724d3cc588d91134a28f4c7347a5a49e2d023a4c73d026216f43cb978f0e922c5c3c3cb350bda1d1c3469227082a25ac9318fc70dba28e4c9f47498e92349459285ed0f821a34a19873b0e8a25f406a888525ba494cbd796870fd603f435d8b1902ce0fd40bc8243016e0a7c18e91b105411d263be81312a2204a406a91832de6151c5a1873faa2204c42f687470d1a489c20a843912d662c4a928a3d28da036c6c7473d966e1c0659387010e7a493470b473d826217b439280d50ea21cf40b3832b28aa1054215934f316226946d18a4131cd1cf69268df88e4b493c5b6470196de1ba63a385ed077a1dfc9b58b4502ce4c24ca385ab08563672352c1370d4a0c2235fcb9117422e3ca888b928d4b1a9435f86e9249a2fca374d24d0c9d1afe35f8be917922f645fa86d788661b263a3868c8d7f1afc6928be50d7a1a3406a873b14951afe3cb95112ac2300c5e584390d191af65ed93e717c91a966138bd717ee30145f385ed02ce10acca387470ea2193c33ad24f01a90c2600283090cea33946788d092a22336233ac5bd08ce0014c58934f02c6178c0b585f91cb6652433a86a50dba437c21984391b9d1a966c38d8d1412360233ac4671b36370c6ed8acd1bd90c260028bf917ba2faca888c10826f04dc18496b50cea1a4e9268ace8ceb2b4c32bd36b0a5e195c6628cc3199616ac4f68cd08caf10e4561452f95a21e5c346909506d90c2609b83090cae2e745c7884d249e0a9e15380d48613110c0b78a21254e54645aa813b0b26278a09bc005158e04dc1748ab30192489420a81310b7a05bc002971d2fc617e41bc97450a8e48d44f085590ec21e1c2d0830909521efc2978d9927963802297c415000a17b429787c12866202436e8d8685d300145a841378cea05bc0028c0f181a2f745e68beb182217b42dd878108724f0c4be9253244e1cec3a88c0b2a7e04dc17481848ceb1e5c33a9225082a5e8400296e11b7a19e43468e071b8204a46ec468d8bda294233cc0052dc2370c6ed8e0902530ef40944657973e2e445d08b8f0cae2e3233ac005181e2f745e68beb1822195e2f6874708725a54a1944218f261082230c1b708c1178639d8745313603522e9c77d29624b64c1f45bf8832461a2b4c68126a5159e084833d276914ce8bb80d48a571e7483744ad80422482184c1310ab216dc35f424d925222720cac8410d250646007865681b317b498240a19d0a027ebab9014810f1f044aa400583220012040d4950b11001618485bd013e0654002883101020f641e1847715762b0ca5f8ac903aa1782040c087010203542f58553013e06542f88005132e264c56281670f8e573420e897d25ba24941fa86a501420932043c0050a66027c0ca8309158216f42fc8547095a021c1ec83c315765b945614087800a027c0ca8309010e16f42fc85470a662b0425687e101b20544188852b03f25b948318ac3084642ac17082d905a60b7c85a900920863d8436b86e88a57021c3f080d902a20c44238832720c50366002809f032a0c2404385bd0bf2151c2998ac1095a5fa456180d915761b444c540d9813e108c002808101aa169c06c44ad957e109c186949926d62b2224bc4231d490c2604f81950f910936ae6898511ea25fc493841d0b4e1df441887a924365214b6186790cea09320cac3090102065406a85eb000a169c2a985bd0bf2151c09888310be2125c256852b0786056c2df80fd02ce1f1cae6841d12fa260444292dd22c624944a681792ed20fd42b485670d4a174a295c1950b7a04c42fc8547010203541848497095a0a942f580050b4e154c41885f10a56059c3e395cd083a) (q (ReplayFast.packedGroup 6 0x352327c64f000a2d3a327c2e90c9e1a060028789027a1f042f685590b76050c8c197e30e9a151c5a4946d12d61fa439d91e48c9f0ba42ffc7c10b76050c0028b2b0f02544459c816f0eaa2d1c2d691832fc6151c5a485c58db612ac6d241d1826e00140a197a101aa046c9c6877302023eb209bc1d1026d150618585408aff10fc23e432b86321a2a123c3c7048d074691e87e102a20cac0e8457da6d636ea2bcc77d0db615e42558e7486570cac00296b1158d15e63be85f10cf6501425594428aaf1d2c27ec67b1da50caeb58832b075f00145a6432b86565ac400283af000a136e9b58b46875f16f42fc8547075e0fdebf18b48875f19ec2d59405095624142ff84d286575ac417441d183a21a1442583190eba0caca5a86be8657212c18c949683a300140e88b95171a2e745d08b8f10961df41958b93294a25f48b1931f06d75a7406a432b97422e34b3586dd22061bdc69397b5195243ea0e8c1d110964b2c2fe8e930b22164c2d885b901aa046cb9c8faf020a275c5ef8ba50d02136487d41d1800a2f346068bdd18221df40e88bf90f8e10cca52897d12fe4b744938161049e4dac603424f8b564af433d83590f4107460028c1117ba2f343e9816f0dba093c08d886d1c923eac0e885e6849f05bc3e980051c3a491c5e68c110dba2f746068beb077a42d40e8c4ff0ded04de09b8aff000a2bd40e8824f15fe0dac57b84bd065632f465883af19810cae0028af515ee12f4cb486bd089a0caca92831b0692347434b8579145a427a1b5c00515ea2f045e28b8b176e113457b95250b5660444f68ad51772491c1b541d1826e2bfc0028af515da0744127c84d2662001457a8bc5176e493c57b874101a9074657f81d107ee136c65e8cb11982093c36444db800a2bd457b8aff0d7a136c06a85a509fa52a46af8d2527ce356a27ec00515ea1af43808d6889b72bbc0028af50d7a16f4098978f15fe136c27e95110f0e359a27ed1830a8e04c4b798d6d0e7e358226dc00515ea35a4374872487ef2f045dd8bc50dae2eda0e8c00515ea0744b5a8af7197a32c466084bd075f16ac3be87c1196e3e420e8cbc1178a2e2c5db86c9248e10e45dc413783a204da1b5c44d1b6d0c2609896f30d8d07460e8836b06120ebc18c884d29690ebe3c48005075e2e546788cd91a0e342409a83f71a061d2420a8f0487ef04d40028cf10f1216ec2ac917509524e7c934918300e2534c26d854719fe582c6d3964d082a0ca48f893fd2d0e1ee447184950ce6241426743af800a404454843098612111c1fb84fd0b7a04d4b5694411b4e03f402081e901aa0db408f85eb01e60ebc3bd85571a2e337c65583d32841155e9038975123e5e94a89936b1a1507a6b5685bd2882111c6d3813502165ddc0f498fc89fb2e4c5cf8ba1171e2e7406c896b12ea498c48f931f01aa16c4a0397e317310fde35e96bf01be0fdc26880d5153617b43e084fd17c62f84966896b24c6501a27ed4a90b4e2a62268d6bf01be0de422395250d7a04f418c85b12aae55147889195075e5ddc3c682e72a8e13421fbc6bd0d262f9a184c00506125c745ca4309800a0c245358a693336303a184d71d000a2fe45ee8c0d01b225d448f931f06110dae0e8845306d60fdc18c999e87ef114c0029247172a3a9c0028a1d143e195a1b5c1d131de114c002924719b2341c6848d050f821df43a3852f12d625c49318927100a1b541fb970b03c20daa1fbc31706d75f2465241d189fa1e9418c81d1249a0cae19585c506d6335466b8cdd19be35449f3868d212a03521b5c36b19da33ac67187c10efa03644b59263280e33a49bd8ce7073716ac33d8f9086d71e04a888cfb19f217b43e0874713da1fa42d5896b19e6498c9bd8cf510090cae15285c519fa346c6778a271452338468c81670f8a0cac06c85ed077a1dfc3a3896b12e24c2444388cf11be155c464857f0b0615f41fb836b07361a8c31982010cb6216a2e2c2a51f0e113406f96bb0af1074635f844d333e193c0e887cb0bda1f042e280d50b4e4b34a54896b17b253045ed464f8c9e2fca3e5cc0317ea54445f245c5889a5494aa2873b0b8a1f04297896b24c6201436a885510b249043e58bda90b32fcca038bee90ab1134a7d80df2a9d1f2e327951113da16aca038bfb26f62ff20e8c44d2a4a309c5fb8c0517ce30942f681670f8a0caca678129077a036498480d512d6160c2d59545119e237c1cd8c1728ae5cc41fb81d126f61bc47f147a589fa1e9417447c98ea214ba352c0051bd61a946e047a5800a1f243d28b1a8f93001459547a5800a544459c46a5aa223762297c5ed244d13f627e98ef32d219d227ec25109fa3ec422084090a5e2e445d08781249a2e3c5c88b9d2a8604a406a452faa32396a27ec00517d6303c5ee8c11172a17b43e08459272a549406480df181214bc605875109fa489a297c5ed230655142a3873b244e50a44b544fda48629d2184d7a1181504de09b83090d4a13f43d286bd246e335c6618ce119ba10cc29747a5800a36cc66c8dc11b86360421987c91b7e1a34bd0938c89fb13f435e8ad315a248dc5678747240e25ac9318fc70dba2afa35ec135089225eccdb9685230113f609a85bd000a13f46788cc91a0e342423584331d0a1b24682889f0f120ca41d9836317362474113938289fb001427e87c90d7a) (ReplayFast.packedGroup 6 0x2d320bfc68505d200145a685bd0bf200148d5873e82c3127c3d5812189e2042c90e40cb81b2032c125840b249a03640b080d50bd6048457f8af71aba169429794a9214e25ac07e92632d5a4b6c6ac412181aa16f40bf96ad288203f4020811f01e607a40908b6b164a4c7c48c9263275e2d0a090c5eb07222c8ca5487510b021694090936b1bdd07a609a85bd31de10fcc51417f82fe2c9406a8b6b020a17ac3be81290e963b4c9b5969a82ff03540bf81e922522c8cb25868c83d303540bf8b230e8a1a34c77843b30dd05fe2f5810529521d441c885a50a5e25ac93192db26d637720b0c0d92306151c2668aff02fe2dac592877d06be07a45a18b13275e1f1c21a8fbd12fa25fc57492dd124e52fc0b0824f16b10d7e2de835f288105fe8c1854702ca2dac5928b350d7e04ac21d83bd31de2c4c8f78fbd12fe260c09c88d3111e0e740bf82b120c5133606c87c1099a2bdc57e8aef07371df41cd44cd8f8217b48c185470b7a134cb56944101fa01c42c281e9099a1af458c8b03291a10d47de897d02721ba2266d1830a8e05945888b41291a10c44be897f1306494c482888f0a5e1cec2bb997b02fe4dac24a85830b0e13345ab46bd8efa1b243a38121087a2c1a2c2c5bd28825ab409a91830a8e63bc21f857f063a04e4bb585850e7a2c0c32bc43d1f79161658886dd087a437c85590db14ae082c80a44d3a306151c2de84d331de592c2c28b2326d6153458e8579163d16163648b331d1e2d02269c16509a604ac21d92db1306223c0bf85770d922c0c066954a8aef2c4406686bc89a72ccc58b8b831609102e065924d117a032c543840b099f03543b9811b020a517c6118c1f1f59102e2d88a9915361b2420a8435087a10ec5478a89151a0c641288409068e55047ce95470535092e59380d90196092c42693311539092e06c80cb153a092c06a81050ee616f420596ad2882010408f80f3099e2db45b793491689133e21f835d08fa10248cd83aa881703545b68b3729ae04a2125c5bd02ca460c5b68b0116de151c3a385ed04965104038835f168a07a44388b1512ea25c42188909124e2e6cbe48aeb297e2d6c2d5867b09a61614127435f887e11f418e81392ed60f4ccb9424ba306151c5b78b6d0b7a2cdc095951d168a63bc58a84372fc64dac5b1937516b5032e0028b1b000a032c174824b0d0a2d3c1af800507730354a5485a509b50d7e3c4813522ea15642dd832d24d24e7c4ce874d2fc6042c832432d8f1204d48ba84a90f826174b3085bb000a195c229899d2fc62c242a38e151691092e00282e9109e2d3c2f680052aca035408294a9072216949cd8dfa819704dc0028b4f05d2213c34280cb000a2cac7478b388197001459587c10bda16ec0028af502ca399c96d80cb0d7625f41dc888524a614bc39d875106ca05e405b85bb30fe4dacbf189b715be03544ce8b4716921564bd7997b224a1d842a384ab1c2a042c28398811612102c2f38133239104de9988684819710ec2f68165000a04ac96d87811cce25f44bf898113062214929890511a62454447852f2aaa0e640bf873b0ea20d7c3a1874f065a05e41f58af526d65f8c4dc80d5168e26745a4997b1e1212ac2a380cb092a2c240168251099e1c4c33f867715be092c18b903481b304dc06c87870aed1eae9cc935a8f4b16bc33e98408f0f212cb4e83bb82860eea153d69d054d15de2bb8755800a2c6a2bbc0d90aee04da3a0cadf00e62d1a2bbc1430e82046c0a180ff0aee3e6c1ea83ae8e83050c00280ff0aee2d343a082e88e931b7436d8d948e830f5400291830e7f151c2d885510a9a2d1c8cc8b488e4b050c1ea8dd68aef211c2bb811b1f5d074636d8fd881b304dc06c81d08e0325fc46989688dd3059c2f6888525ba494c0bc83f50fd602dc79143bb81aa046c0808fae81b3493406c8ac101b22b4406c8acf27c62b4a06cc0d907762c92268c0d5023604047cd43bba6d60eea259d7af2a8a203c47391d5336a54921ddc5ed01b2050c1dd9247096603542d4810109a244a485344d19b9a4d246dc44b388925494923954516462bbc5938b190e761a34268843316050eee06c8b270bda0eec06a810107222c8a1ddc7c123062c5c58e85470b8a552a06cc14301b22bfc1dd870116de1ba4224937b027a487c0c5924709a203948f384b30f1a1a7a380c3bb16de4dec59a95111686110c0b78a21254e54645aa80650d8f09443c243bb87762dbc36386e981aa2dac36bc77d1a210eee0a18b6f0776035408d877310ca2daa1ddc5b123062cd45b58b590a8e54441dd8b430f56110c0b7951912fe2d548f7825116251b1e2249525248e050c268954516d62d0c589873b0b5e0f543e386dd2a751afe59a95111685193e6f195111bed03669b580d916024f8c57e40d98bda050c3278449248e549406c87c127c652ec06a84d12a8a2d04588873b1f6a49e206cc1430d7e16c48c18b6d16b62d142a383d512760362327c64f0f824f8ca5d80d523062d5c59985470b8a1af62a68b5e8c9f17b432786bc8d7f035408d8773297621943e28df88d7b2db4a6b8b450b5e5c62327c143088605bc51092a72a322d5403282510c9e1a8e06a811b28c1193e8c1854d0f09074609b864f03a11a4e2a485c48c9f19d4002864f163517162d687810b89193e002864f169e0ba4345c7c12976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x519224fc6110c3e1b4a205c6b50fbd0fde3be87c10b650eee5219750877316c4bf143af99b60ec21d6d2411ace4ebc659439da48210bc4f240d98be22494488897d152e14a2065c0cb01b255941dd40cb81960ba4002884b16350e5e08b98b72e8104862809189238e3e5a065c0d905d20484065436d9e4e05fe7ef82732085048607f8143000a212c4238121023603540bf836d1f1e0e741cb8fa8873b09ac13d827d04e23e04b0299331f150db6425826b064e0c8c0a188470242035408d80ff000a0db41cbc7f71f5a1d2c5a6436d854a050c08d80ff04d60db49d38b31044654847d28fa71f0a634c759436d8286046c07f8fa901aa3e0413a8f8b05aa0ebcb5f86d70cf1048642580ff028609ac86a812106da0e740bf83970f4d0e762ac87f30fee5a1caa280f10a190e5e425826b028643540908847072e1c94793839b9fbe09fc8594397909609ac19190d52af60b54b5f436daf5e1fdc20542e981b2032c17483bb02860db21c8c03f27ae031a1b6c26b27d243547f88391101e4fcc79c827f04e60db488090572d0e1ab49ea439184d643547f893e92d660db472e8f3886db09fc1cb42e981960ba406c432d807e509a174c32d109a0ba41c880d50b5217ac080836c872309ac0a182e9065a0e4407e884d031e2b041dc839c872309ac86a85b10ab221340a197af23ee515cb98872f0e624f54ab587a72af611ec3f6831b075a0b440ca8e7f1462257c1e495ac865b1d54174c14301fe0ba408d832d109a1dcc8948fac865b0fdc174c14301fe0e6c174884d077209ac86a936b23060e4424f826b21aa16c4196449f828609ac40793f32e6251649ea98711cfe1e9cabd86b70636063c34c43b9a48e0ee2174c17f109e0e6c17480050d022d3a1cdc0ff02860e6c08d849f109a03543b9886528be21d47cd449f87360fde17480050d162d3a1cdc0ff02860fdc1cd440b9f023ea413f8f0087ef0fdc426954304d643542d897e326d6460c1c888e729d23aa41ae43f7909a09ac1cec39d0773460c13590d50b625f8c1c884b3101e4fccb98826727aa55ea1ced54308864f9423e439b85d205fc427839b0bfe1a921c8c5b12d66144c1c8439b81fe050c427816f04d643542d885590ec223a41c8880f27e61e9cabd832304ba478c9ca43919f023ea4252827b04fe09d47c78f0122e23e2a1b6d129164e429c592435f831e2b3a153d80d11d107ae3e094ba82ff063c33a41379976071c026815682531e4c0f540d981b2032c094817f026e0a9cb5888bc854f48f4153413782fe04dc926835f0b7a4dacbf185f90a8e0db46e38dc90af2372a1b6c7c112aa25ac9318b2322b62c7a1afc5bd0bf2151cbf1936b06be2dac5b0857916b10d7e2de85f90a8e5f8c9b587c112aa25ac9f68b5307362d7a196d54106b905fe0bf923d02fe212cb58832d17c62e3c3be8d7b25965a749888bdb0b26046c6ba8faf09aa05dc0c38f390a2e59ea196c17f054f212cb58939b2d3a03542f5810515320d7c549417f826e05fc2de97e30bf2151c1538b250f8225544b58ac124c60de409896b512f651b46da92411b550a9e2de85f90a8e5f8c9b5924d01aa17ac082832d054e0db468b8d0d0efa13f2153c1050b7a5f8c1bc936b249a17acb5a897b0c9e0a9c1afc77d0aad0cb608294a90f92246c2d2896b1a163844098946c82ff05fc592817f15821f044aa896b0b7a5f8c8c18547026251b458f417f8b7a5f8c9b591830a8e493c0bf832d1a2e34342bc8d0e865b16f4bf1936b2306151c92796852d6a25ec32782a70af23784a888df2854f377ca888df082ff493c2de97e30f8225544b5926302fe2b3c8ad8aca82ff1f044aa896b0b7a5f8c8c18547249e5a1409896b512f651b45979511167904de09b924d01aa17ac9b584cf17ca2f8c5ef87c10efa1d142d3867b245d04de9278a8b0b622a6454d87470a5e4dacbf1896b1526243c54a412981b2032c0bf8137247a04a2125cfeb06aa428209bc137000a1a141258b1b07722d3a127c0f32acd092e2dd8005169e17b43e086c112aa399c4b58b2b24c60cb459c8d9f07ed04de427813682ff0364065817f0d0a48f41278005049633646838d030f8252a43e485810b4a25ac67f9263100a1b5436d84af1a01092e09885bb2fc617e42a3824a849f457c0028ac72306151c2a68131049700145a78b490f8251b47c1417f81b204a634285bd2fc600142fc854726d604a20b0cfed1e6a09cc8294129969a2d242bc8b46824316c4690956b0fe2551206cc0cb05d22a749268b272d62048406a8b6f01b22db2090cb272306151cb5885bd16da2dbc9b597e30e8e5f945ad8b6312ea25c42d5867b1212249ca24933f288a2cda06cd31f249225c4c4240cb81b2063c06540dda6460a7a065c0d901960374b5888bd10965ac415340dda47a1f840a8812905d2001434280dd1636048406a8b4d000a169c59c936b2f6e19ec5a341218ab204d42de8165000a1b447a98b4d136e2ce43be93af0f8e10d44be897f25ba249c1f9824f02c22d1a06ec00516361f840a880dd01aa04142f5800510f22d3439d877d1da619ec26d40dd94ee15643e98135000a1b447a98879224a2d344db873b0ece1df40908b470b5619ec3d08927280a2d2485180dd2dce15b4b88862b064a2222094d23d000a2c6c174800502fe035459587810252) (ReplayFast.packedGroup 6 0xfd4194873b0d76090c7c64541a62e1502182d60d03de04ec98642cb8dba20220b1c2450f8e106418286dd291a25f44c092dd11725bd4165816328dd337620585e699b304c4997480d885e1e043e386dd1019335e55280df156133561ee931c999719f4a614cb182d232c22dac7650b6a4682664d4a1275533163a280d4998703f4089934901a932f6ae796351ffd32ce39d87451ec60352658c43131f132be80280d499532a6c41a8a98994f50946df4ca5a47a2ad2443c0052bad20e641c8886992f1f043e38c84901b2034ca64b95ae922e52612c835193d308e3c49392983f307c611882b1849316e6158d16907320cc41c8b6e98a31d142f497fd22ed29ceafc8a7298732b4c4158ad0986b32fc5544c2b9056346260fc835105e309a346c8290d19305e41a99d698235b4caf18858981f16c48ce8c0a981b467490e8c0b9806023a404c80910161f043e387811ba530263e383f4980b0b7c1914c0380be018c8ba4b9b8e8a2e6a5fed7e3168e1a4c5a44bfba6d6024a5fcd6cb16552fd64238ab697d72b2c5a64be9967200145554be7958e001454f4be596aa2d225f1cb47000a2aba432cc7310ca2e225f0c5f128b52f7e75f87c5190d2f760c78ad297832f0464d4bdb95361eec55b4bd995320d7c55a4bd792d62db456793ed16bd2f3e36f8fd889e313c45664bcd8c1e54ca5e5c7491c052f263608eb6978f1f1cc1b4a7394e657bc6ed4b8f96322d42153c559054d2c6658c8ac694e729cc5c74865823621925e0cc7110ca2e1a5dfd36b28b12edeae29528975f16ac8454b9f846e079c7364b9ba5664bda5cad687048208dc26f866501d12e4ea928e1897231f1c7bf4b8fab8233925c6c5bd28812e0e36d8b8096cf0014214842318612d560028ab096a700141898aa089b710a426d4b3d8db64fb44a4965496772a340c98ac2965f185c30c87de965b1074bdf4b1f800a2a0258ed82d2fc52c6621a8b38962f001455c4aef8bd2429a45ec00511792b5690c99ae959b17a49664acb800a2ad2564c2c1058e3b02560cb5700e62a6254bc00502a231446578c2a94ff1934be04a7986a60fa253bc8692bbd287e17783de8043008450f4a698d4e480a52ecf5504e63d2a52bc00515bd29468258f8b0ac64152526cced105633ba525cf0d1e623ab4c698f2c9483413c1398fe8945b1ab4516971a9473005ca5b4263887e111c1314a319cae39bc13c8e30945b1f4c3f6400b801639ba514cf011e5a158c79b4a2784de3d5250fc02502e9182673586091c612876324992e93f33fa47988273209d27de7f2904904e63caa4f8c1fd1fc909fe13f8f389317262cb1a472d8e5a5bea155c2ab206d0ab6156906f20c6088476849ed844e13ac02196fc93c7561c798498b8cca580c036898a93bf010c030885b323a02424eec2212165276610b90b293af0034b2749d589aa2afa4e8c49b01d12716053828b232126f640e989725a926d63e69514936321a4aea49ab9612001455249a980be462a4ccc26b018d265680e8eeb13270824859498b80d647f24c1c6470f6925b6bbc823c92bf54d473b493d8e061c3c87e493b807e5bf249cc1fd21651abe35786f29257410c85982751fbd24a6acc834a92432484cc99008924324840ff8b671fbd248675e81fd1dad1e1603387848ceb19d4544491380ce208215fd0f5209e09dc79842bb857e0aea476c8ed21e90afe15f8f5105723d5215fc2c3057e3ff2488cebd1dd609d4766435792223f6c1ab8f8092230d541b08f9485773d9c80a82bb209122fe45f90ee921f243c7f48ebd04423f7a487c90f042a085c774490fa162086476b48cba0923f9413a90dc8837232c20d49099eda3bf413f8f4a920f2074c5698b891db3fa413a904e9197568c100820d1d7923267a582751ea90dbe2ac836e917f413413a8fe690db21b49f0883710622dba45eccaf153d22d6ab2877491431f7cb9997610e6e0dfca434763ac76071c0e587630f69227e5a68835169d152e2a58690911f1384a07488984d6098a443cb5110562d3a43ac28b2b3d21b65a88b4f10522d32196c32d04811cbe39784030815216e021964090b345741d84805a38a163cac140c18092014429040bf817e000c060406581c601948de47cb8b1e1644338948a8017002c718406580ca038a3e4ce91116a3a1a15bc8ad000d0ab61568ee9043642c2156c21f043a3b5a155c2b7055a0aac7b747ab84f643d23c3c2b32bb91d5632c865d203512860be8ac6807700ecae584a102de46fa250c2e709411d3e0d890e68e871a9c320865f046a0c9c84c8fc506425bdc29f86f08e8300bcae4889d10d254f2068c05701a11cfe143949e8e7b08d433282d12c1108b611699228e4b017404846e980c208b436bc03f2c451b2632682932cf91afe1c693a28d7b10bc87146a5b07a3242342c6852d82321c2118c748d1709ac193468598fe32442178c768d031a0420c8427190d1a0662c841d18c119e6552830d155915de2bb86db0dba316a33acb0b00e62b5a327cac7161203345a445ff9562033455245b3aff62e122c3cc390cf630d22c2cac90cf62b3a2bbcc610dbe325a2b6c2731e71155e22384808a5f1ab48e8920104d113c63a296f089b7107456244d38e822a42267ca9f155a064c54044cd95721b7455244b3a3a246fa257d6870a26460a252d6ad250a)) (q (ReplayFast.packedGroup 6 0x5d5c1a24c6d878e65ca62fc67d201d29262db8c3118da29222e9d70303d2174c09c8487104e370c618c5b70226235490e944c93d74dac62245d3ae0607a42db855931de174c4f595652eae11ec6188b329083460c2db8840986316dc5b68b110dba62bc616d7e30ded27aec7781e92e06174c2db855923065594bab8547104e11ec1fb885c908327ac34b976b09be21044cd8771250d21765828657166d0fde70b83f68ba716dc2ac847d090e209c8c197570ba62ccc588830b03a640022e9c547082a174c6ad8b048ba70f1c1fb81d306161a721fbc3c7162a2c4c96d897f124e5ecc3a385e116050d1656195a7157d07a61fb8bd5171a07a4b56834510b90fdeb5a8d5f159e357c06a96b531de169c62f81392e06316c6168ad30ba64dac34c83f68ba733442e98cec87ef17ac2d383f6985b30b461885d31875317e6af98ef090e209c23e84452d6a2aec73480d484bf169c612825f1b7639d463d85d318bd39d62d38e749cb7169c1e392331cb539d633e8e1884bf097c64f4d5fb1de357c73e813926624dac2de88272fc639d273ec487104e4dac2de97e315ce39d65888b5716be35c4185980a9abf0354b5a98ef1abe04e4b81830326624dac2de847b0d2e5f8c2fc80e70a8e19f4baa83c7166e2c146df91449c2f0f1c0e984372015357e2d396b508fa121c20a8445104e4dac2de97e30bf2151c6af8ae915d63864346807c9abf039c34b8d5f1cea1a3470b4e7580fa17fc6ed8f5a9abf1a5c6af8b1484bf097c1e38c7c9cd3169c5688ad315862afc33e84391c31399e3ec91c9081d397e4158b6a9cb7174c5894e49887636fa70dc58f2fdd38663be87452d8a4f1270bd2e70dee1a5c9168d151eed384641797709c1f2c443fc8b6c9c171f14a5d4e09a6d61a5a703cccb193d34d669a80d52aca209c6e14d35885a2b9c89c8d3327ce34d2701cbdd1539332e4178cca9b8f2aac6f08a81156a332c5544105820a3aca466c105119a3acc10c8fa696e3063c54c456996e22dfc21a85689b7320ac54e4d9396de2cd45b58a9b1686540466548299b92032c4138ca1105123562d8878290bf2d146e38b4090532f74414835e9013217c6c28d928b0707e454e8a8911aa160c4044b29951e2ca45a28b411b722c1a6fecaab1bfa2a02700c82b171137f65548ecb154d30966128c9b10563272612c82f1849325e6418b7b190a321c62c8db918e9320626f869698cb320c6429233190d21566418c8718ea319433e8c970e8e1e8c4ac92631f8e4b6c8ad86d5186621546404df9954a10cc55c4df38b5e61026f8cab7153e2ad4555951d154d37b66f6842b0872321a6f6cc59085e31826f5c9eb26f9378655c882f1569377e5d8882f176537764178a9c9bb70c2c5524dd98ae24e726ebc0f317fd097e64e8c61187631f498c88cf12b2097a380c82b0e01373e5738ad915d64f8c5744dc9953a2a6c54c8dc79052032a12fd5030cfa097a6e2c5131d391eee0c787bb15a62afc561882b0ff1370654e8a9b151a20ac6e04a0b953e2aa45528ab9156217fc50541f1956e2aa45528ab51b722ae20f7c1f103de1ef4336959100d645d2646cc8d18dd370e1748aa092d318441a648d5951a2a74544843911aa25a26e0ca890e022a0a6dfcb05087a2b0a3f2c77d0f8220a43a287e522ed36f6095843b253e4b6a3fcc7f90872235646a94328e0304ac38092da9b7710f421d8c569b731fe421c88d312fe4f122b4c5ab0ad136de02083969b6b008c6da4d2f8b6e31b66978c6c9b6b005c007801f038534c61858b0498b7316c41a882f1a3534be8d8976d0ae931b68d8997a95cb518c7df4917826a1e4448e8c6c8fb70d1cba942599a5e34c433f8dc48387605457241c1b2aa3b42086c33b0756043400e9784821b49ec12c825706761f6c0e0837b06fa0454086876d03d9070693d8257302a07040e1915d122d36ce8f891950ae205726d3c2a3053e070c9084da583f20f1c0e9998f202515c600c85709b471dfc4e7468d8e8a1a326cfc10f02ae367602180410709366e3af8d9099bf337c68d4d6d9ada4bdc5dd4d9991b60f7a6cbc7f330a9337e66f951119d924b62db892d222655c2683c10f1a0d15062a091ee9b2b491c5954d659aca055a6c8c1a726791ec63d8937e9b1f2db4a888b329b1b11345c94d89966a2ccc9f38b369b0f2d149338b429b0337446e992671ba935f634b89eb2ac6417a6b8d6ef29dd359e23d90129acb056c2e080910022010c50d4d5fab9e356e7de8b369ab31bec8414d518c1e59b2197d60d065e5d5a693c1a70c2a0684313876f06f9349630c878f2b3134762ac930a9a231b7421c90252151343eac88c52976f11745db4d0d867e3f32685cae7166635f45884d0996d242e2683c1bd070934163e296a91a0725f4680c88525ba494c1fa4cff876656625dbcfb7176e64b2596cb4124822cca58cc82f1659136e26d8b188243140c090476380921d8a67dc833243533d63e3996299e704f49f84681800a1a02043c82b010d075641781d499e30014c13493b845224ea3c2c2e70f09244e16d891290b7089442d4ce9a57e36ba673d7e92235298ec988a6298c748c46314ce58abe40ea0aac04102a9156e106855a99c3037c1bc9438917307041c2804705311f763ee947490132a645468a850ba710e42e943f58f82059c9fe922730fa) (q (ReplayFast.packedGroup 6 0x7c604986750d2e3b72050ca9d01422a220f4cdc1078e2a620e6c1ef013e07c40e681e918fa31ec3e0882b048e0c6478a847d18f210547cc424798fa31ec4158c7518ae49349b58c7900fa0f746f941e9813e07bc0f881cd03d20c6478a8dc7157107a66ed82cb03d2493461241e99bda07a44268c97048e381c64d41e9878a12040f481d314a9091e1e283f703a6091c0f443f798c2332c62e4247878a074c3fc83f7193a11ec65e41cd96f62e1c5bc8b89085e1f1c700924112fe249c46981cd06323c5423e8b85089a0f1c9b58568839b2dd412381cc83e307bc04f98ef03e22aa22a0c5af0cfa0ce62b58fc683e32a041658443090221340f842cb878a2a7c55b8ab90e022a920f7c09f252e2114c6495a505960ce40f7839d831e2b0a0f7c0d5020212041e2818f13aa074c80481ef1f350ce65468845065e4934654432f9512074c85c90231d260f1cbab85bb15310b2e554884515020f1455281d303d22adc41a924d156907a680981ef2c0e3b8a0e6d24d1709028621c86dd0a81027e92680a115ce028409c809f03d211f422596ad090e209c5508ae910ba2b72050c09f03d25ab4b9b80fd01420734224844b067203542a98ab511862d042f58b6b04bf10545b68e5f0be21f14588948d12fa221496e9253124a05e460487eb09f602dc12186bb1cc10736b568b8d0b7a04d4c4e832f16822db40e684350866333a0e6d0ab1d0a11441d59015039a27c2050c09f2d5a5cdc0f482cb0892112c19c80d50142097c43e8ad10b7a0e7212fc2cb08961054b5680fd1b0d0286165844b08925ab4050825f156d0ce604f9737171a16f409a85592aca2104228847b1491097e07e825e85975ab42de989d0902209c19782cb06722174568839d96de10d458993791f790ce65a182cb313a5ab407e8b4510be25e448d80d485970cbcc4e82cb01410cbec98833885972adc54f989d171a5ab402080fd059610d493380d52306210408985470ba6195a165c481104e6274b5680fd0b7a3184218867d059631cc4bc80d50bd21d149b58ed30ef657fa165c3d32155097e54f8ab91bf236ec933885481435ab407e8c8718b23214501897b123630cc06a843d1b85027e04f8ae7013e04e42438845104e11f420a80a103d2097c91a8aa10596217457442cb83d2027c56e425f994632ac6148cad0bda3414174409f8b7a02840f4825f0d3a027c09892972f1e202420a84d5065e37446f18de50bda20ac17482cb12fa4cc444292dd24a611ec1fa432f83d2028412f869d013e04c42de92972f1e2024226832f09aa074c73290091afa406c10e821720023f0c23d829320461c3c80e409f99f2345c67585ed013e10541ce8319089e30ac68c82e91a0649021cec09f2d3211ba04fccf919d616f4c4e847d1856346418c8d85073a42ac7428389013d1a7612f85bd03d21a7491a8131252e03f4bc78809082a113426a832f102619f469887b7166a21f641a885d99860ba23dbcdd51b021eda42ad82f01a9204e09883c703a6398c6be8c5e901348d449a8041026264fc23e98b1243e006c18c80e526f6024234ec0a1158607a4050825f0d3a10543bf83c7158a5a6462d880919be346c61887c70cfa03542d393529013676c42a469db13a11f418c869d19c633b4677867d1b0a4f9c86d884101a91a76c4e83c71012204c6688d1b08561a72409c3c70efe627462d99db01aa21046364809998e33f4404869d8dba204cad5425f956a07a434e9297184a097c55447b781aa60bc8a2425f826216f494b978f078e1edc22684d51bb60cbc0e9825e8f6f0f1cc9f8a0114265e0c2178c548d3b028454f43f78f6e402a12fcd670d3902860508ae704be028409c81e902f6121c4138bd108fa113c20a83f71a6e34f448b8d3a87ef04e423e841503d22b7469a8c3101aa2ba43468aea84bf028409c81e902f6121c4138bd108fa113c6248c4b187e3134620972d2a3a490461e897f1862249c06a89cf13d502860f4825f07ee660c59980a1063211f420a844f085b2dac5a08b6d165a363c2f6897d1a022c8a050c5bd02f65a64237887d1622074c05043f7956a097e12f831908fa121c20a844f104e0fdc2168b351ab6035473a8b36885b0fdc12f8319090e209c23e844f082a07a421688559ab60352216c3c70b4e10b45a18b6f0cfa3842216c3c70efe676c73a8b4487ef2aa412f831908fa113c2438827082a05ec0f483c707ee10b46188df0885b03542d3842d2eea327a216ce7515710fde18c8487104e11f4227841503d2321442a8c651862035212fc1e904be660cb4c83f7085a460c2a3885c885b05ec06a842d30a23622216cdd51ba6361473a43f782f65a6423785bd085a03542ac975707ed10b61e3877f1abe10b4ced8e5b16dd357e0bd846f101242aa12fc17b03d2357c63a8c5708625a6412f8c7d01aa370ec178fbc9abf05ec1e3969908de097c6f680d51082315633e90ba97a311f4243884508dd245e2f68d0501950d162f68d0483d363bcb5a81e90ab216dc1a2843f12f24bfc2bf9441122e12040888139104e460c42085470ba62f441748a9e97a32f441748ab497a30ba432bcd5f0cae2f4462a4dbb8cae2a926afcc7317a319f41e997548ba72f440734345ae0607a4b5a85d318b60d146148d5b98620ba21a2d6b50ba62b3cb5a85d303d216dc2ac98ef1082) (ReplayFast.packedGroup 6 0x27c18e848702da0a944268845104e02d404f831d08fa135417481e882db21344228827016a027c18e816d06ce550c9b584850ad206ec0dc842d28b21a4433086630a8115a61a2945706b914b62ac921d2516203cb98944f31e209a4902966c890b0ba45534367813e0c7405a816d01aa211441380cb1bf90d16c7586912f3a35420b6c84d108a16f45e8936b0bf25f8c0c89235126a04c4bc08379010a637c1a2810b005205b41b385030c2e1864b44436789761684bac87950e663be21a2c9e123aa047a05ac09f063a3c5405a83450107027c0db831d26d6020c2d888d51df639b43308665181608da041c09f036e0c741b3965d01060cb49ef979b2e850d9e0db89c127b656440f793df301214b462940898d1216e426e8089108604641b38e4f01de16821fbc7451bcd0d1605a809f063a1214c77847d090e10542218827068a15ac0dc936b085a15a41fb442d8ab216c421694572eb2160c6018a6f047d160e0478a36885b16c42ac95452f5e006407794032a7208fa1fbcaa701aa1dcc1fb839d085a040c2d9456b813e0c7423e844331de08e4c7594570cda19bc2a0811b0a7b2d2c29e4345813e0c74243882708fa110c20a80b5090a19cc1a2801926d65164aa280d507ee15a635188aa8a7b22ac5534345813e0c742438827090a0ba4339809f063a121c413848508fa63bc20a80b5068a08cc9b58a3728b21984331853d0a835514bd780ef22e914f606a83f7873a2ad46098e18873b219464e434598a64dac9ef945907e902d604f831d0b7a064424296b531de2b9406e80b5090e209c1744297964e499c59140dd836e5b5cbf98c5301165e04014825732560a6205ac09f0b7a064418e84852d6a63bc5728345016a62aca2b877331d606ec0dc8f9d01b9064603f922081bb47248b5825713f502d604f831d068a62ac24296b531de2b941fb81b926d6150406e8133025e00a412b80b502ae047cc95839c816b027c18e84852d6a63bc572834531560fdc0dc936b0a820374099812f0052095c8e4859d0a7a16f40aa97af0ad2095c14b97e30322142407380b48ad364ac14f40dd863a121c413847d082a16f4242946502be03f4c6f807f01ba10b621692670f0231e22a0cc7d18e6327464a83bd0e8e19ec867453d863a121c413847d082a12142cf85970ef64e1ca17887f01fa01fc21680dd81aa460cb43810b325612bc28380dc885b10b49e1926712fa31bc64991630ea2544a216c5e918fa31cc64e83bd0ea250821fbc23931d60904336866f02aa0fd21a2c09f177e0c7424296b531de2b942de8345034206e4119815702be04cc0978029023e095c8c196870a2a0e76257829e868b16f41a2831d073a04cc629850507eb2d2c553439d8b7a519443f815f00fe055433197e309750d162cf85972ac621fc30897868597392455f84391b7d091e59b8ad3086e2c520f8d601013d07be1c280f306f907a66f88aa8832b027c18e857e821b044c63140e587ba0f1459940a19fee434410a8ef4813f02840728139013e11f42248a3a81cb043405080e5104e07bc04f84810892091c0f4410d81ca07bc55b882b157103960f780a1013e07c4b9b810d248e112409e926d08fa12040c5921f249a177c2f180e50b221dec3c985f915aa151cca483ab06520b2c17a819516862c4c1a28b6a832b0e745838b1107ba19f4ceb90b1032a03521cec39d08662794a52439d96821b741ee90b485eb2a3c544834515310b2e58a8a9d16da0f7480490ab058a42d2086c1f1013e17bc04f81ef03e20284b9b810d1c060bd40c7924d05950bd6b9b8e030f8217b45478a83151210d436e91b505d225f444292dd24a64ff41fa93ab0fd60ca439d86bb06fa5adc9b582911ae21a5c85186f721ed04360f781f1013e0284b9b843f09022134174843f0fb604344e392ab14fa1e3cac881f285972b3c55f877d07ba16bc16541f183de028404f973703e2491c17a434588663ef217ad24d067103961d982f500ce46dc48e80e5096a17d429e433995562ae45408aa5156a0f743d241f1a49a07c2165c67d0dba0ce20f8ca9f156e2ae45408ab51f3e2a920f7cc2f014107361ee83d118dd028604f80a102723c54243847d104e211420a81cd150a07bc6e78ae915ba2bac1a28ae683df027c050813908fa110c51d41cd9542028604f81ef039a02840f883191e2a121c23e8827082a11341fb839d05950fde0f8831908fa113420a8487104e3c5405081cd03de027c1658d93085a16bc1fb8959307d0fde931818f28662b4a165ca8f153a2a6c6e48345085907c60f882cb249a4dac5998d711ebd0b2e0f782cb065f4934182d5011cbe2db2165c1f1014207340f7809f249a0f146c98e0f1652675c664867d01aa1cec858918319025a1a0f8c09f151a07bc04f81f1249a307a0f8ca9b065e213454c83c70b0502860e681ef013e63bc05081f10596209c2408443031e2932165c0a1166a2c1459b86dd0f76110c240884d16660f743be854083e3027c0f781cd31de02840f888270902110c123c18f187107c604f81ef039a63bc05081f1109a120422187ba83e3027c0f781cd31de02841e287bb08860c141238d0b2b5616bc33e8b13307e23bc0f887c112b20354931918322b6153c5864247878a2c540e99008814307a40508a8c83d336e454d40a1a49a07a451080c90141)))) (q (q (ReplayFast.packedGroup 6 0x105426a8a99166602d45ab41cd81065ac45ec8105810607a412381050142209c10692cb0b62121c04f98cb01aa37840e9873b0bd60734a6b80e5020219f49b641d383a62002106c20d03d208e4050420d810607a40508de1031e07320f4cedf01050736b588ddc820b02844138083041a5ac40f4831d039a3784129825f013e5a749cd80d5023637ac0498ac102023ad4082825884bf094c04180a1039a3784b588827013e5a741ee84d084a7020cb588a99014207340f4831d01065ac46ef820d1bc2209ca6e83d32d3a4e6c06a811b1bd6024c4664247810602844139966839b07a418e80832d62083405088272d562bec980974b31b20a4c04f969d0236073445597932b5256b41e88bf2839b2a040e69793154d08e64178ad2841b020c05088270ff61f3c94c98bd2d6220040f4831d05260a5450b8c8d2d3a4e6c08d869704b20dc20f8cb45105e2d020f4d6530141074e1498154837752b443541b98596091a0b6cb1508622d120aad2b52b3104e639d876b195d0286041923d014104362d78cd48143020c09c810d0142020c0aa816d26225ac4425939b0a8e027c24097390d2e0bd422480e51ae243420b6c0a1021a05546bd808282ab020c5678abf109606ec20a8480821b043404196b110964e6c54e809f2e722d6c04986971ae25dca086c0a101065aac980883f159e027cb7b8ac31b4a2afa050c083247a02840418ab52d622dc2050c10d01060284b9b81550372063c0b696b1151105b6086808302da10f40ddd3111096151c7de809e8373020cb58884b0672027a0b6c08315725ac40c78a9c82ab020c42596788143020c05081398632212c24340a1821a05ec04196b110964e6c243809f09025ce434b809308de59ac1498d7101410436041883f090e5d2c149809f063a5ac49cd8093247a2d9472a40e9a2de518c7eb40dd8cfe384a05ac1f9078a01cc0e980931db23b144ab99912c1a3aba04fc139090d022680690c7041a3b6a041c09f063a3c540b688450112027c18e80831f1205540db973715ca02d42ac85b111aa460c9b58e71284e2e54bc097871472457205ac08302aa5cdc04f831d08fa02d404481b706cd02d604f831d0afe020a044c09f063a020c7c48155036e02d4b5681350b7a06e4089810f021221fc23e84872e6e0644693844b073a2b9411c802927b6030c1be97e32e8645e419f86cf29be2b4437b92e716de2c4c36e8e3c8107027c0aa81b7063a037404180e9252e121c23e844d011215642d888d523064dacbf18b952f020d14a13837914724f1ca6f40e9813e0c74243808301ba027c0aa82530b6203a446a876d08d902260db8d25068a63ac4e080891a1d020e06e808302a9037604f8155036e0c7423e80dd2d6a2734098844d1a4a21fc1a240dd813e0c740aa8487036e037408681e881bb027c18e8155090e21142de819131de2b9406e41b9adae10fc19d927b13ce64c495587ad2e1105560aa809f063a121c0cac827108a0ba20aacab7016b097cab2809f02aa06dc18e80b51f12097c2d88559108a213446a8e712c0210fc223810d15ca460c9b582972f02509c8ae978682ab097cab2809f063a02d47c49737109a211412f85b10ab202d404f831d15ca06540aa955703e2141c407842d037606e48ae8484896712cc1344485a6d65f8ca0197870909141e34f86190f1a5acc2d88559243a5f8c4e88c0d090b0e9c11f442d8b6214b4a018b9f048105560ca884d108a097c2d880b5013e0c745c696ad026a0644088810b297e11f48c1978100520a5c112815523e21cb41d84155a30616c42ac96870a26141cbf180c3053e02c42f3840b0c321e3425d8154852f211412f8559013e0c740618dc50532531cb43872f0a5d097e04f831d090e027c18e80b51f125cdc426825f013e0a5c0db8195016a0c7423e836786ce5cacb36979b2b224dac9ef974886cf0e141be8843074a0e8c1d080412559097e4228ae5052e2134693809f036e065406a85e90aa602d418e85bd2d5a064408494bf08fa03f420a839d04724f6c1b3837d2fc664ac19f97430532102c297842d24ce230c12f8b40885b2db437b887d0e8a293c755439d88fa04d42de884d07520e841be972b2cda0aa43a64367813e0c7423e8415016a5ab407e8297021216f40c8884515ca21346938827032a0354c9597430d760d9c9338ab486cf2f7c64e4297813e0c74243884d0ee6211441380d5016a027c18e847d082a0a5c414839d156a169c48d8e192466052c9b585b2852f21343b98845104e03542f48b8d2d5a04d4a5f808501fa047c14b80f30ea20ba41ae822507621dec1b393c324ce25f464991632a250d9e64e84fd192906560ca80b5816a05b6b9c809e816b02d40b6809f036e0d9c08685b10ab20c7442688d51ce210b48c1936b172a3becbc3805f27bd11b6236842c81d3027c46a884d036e0434b439599251618640748efa88db39c42d88559036e0c748c1936b172a3bec2829786885b15640db837b1436487407b97871df504362d8810c86cf027c18e8487013e05b40db80b5063a2134692836708fa11349b5834486cf05b405a825383d2027c0db884d1a4a0c745e8847d04a656449b593df22fe5d2417288b91085094e0db8fb913825dea0f4c84d1a4e027c0db831d0b7a5fcc6318bd103220424bf18379005264ac129846c82db) (q (ReplayFast.packedGroup 6 0xd5482143ad8342069ca8f437988f664ea1b3c87901b50a5600a81a5295d0a3eab481c700920a7a074c7d33171009e6d58dad1b6215e46d44023ab324ccc91c81ca803b003409896b52fe6043c6b24015802a0ee41bc4015803a008c0028625078a184c1e8876f0c360054507883b004e1a44ad79126804f0074bda8378803b3d4c00e8023000a11c431283c50c260f443b783790922009c1d691c501d20a3c14a86ef102e64b400a8679134a41ec20c8a0280470f44011836714d5008e011836781060076310861307a20072011c023078a676453340238046009e1e883790c42184c7a9854d0da6020c4ce40238c4a0f1430983d10ede0de4310849101d23d4c1d6917301be1b4c1b3829520e900763698f52802b0f441e28015004e008c00e8a11141e1d144ff442d8f3a423a1e8c3d106f2212c6d040e986f2189431484910c2647148b9903901d1104e838847721650f161e283d1932200144dd43c591f20de214fce1f053e036a1d6c379091e124ccaf439d8ebe21e21b3c9a52382020c18380da868b145c2fb43278bc6154428e42a1854255ec06d42138a021aac28d41518efa4bb2091c1fd2035036e551800515ea49345518bc301b6084c174821301b62a8c0028af53192001457a884515fe2f0c3b98d5d2209036e5518afd01b615841938345024605443f08d2706ce4cc43bf85bd000a036c57b85a70aa6054457a8845073a35bc6d196b512b23304bf1812b25ae35ca1cec77f0b7a036c57b81510e8a169c5e1839d0cf638643d0841512b2498cbf1815106f264fca038cb8873b10ec34643678b7a001457a80db15ee05446b097031ad21df44e789272fc650146b14123800a2bd40918bb91ac20d9c3bd877d1ad221149ff436782a2036c97b916312b6273c57b412381b62bdc0a88da306ce1dfc00280db15ee169c2a9815115ea2f0c4ac895b24c6458c96d8fc71ada4bdc5c586d5254e5af409192d717790d9e00280db02a22bd41ce895b22c635b497b8366873b054406d8745178644dc5dd8367ae062f121a2c00501b62bdc0a887450bda2bd45e199d726924eac07e896b12ea25c49318927068a368c5dc434582a21f145e185bd246a655c1d683452d3235a21a2c15101b61d142d3891f0aca2bdc25e855317861dfc91784bf121a17cc65b432795460c9c1a28afd000a2bdc57a8c2f02a21f8406d85611a4e0d9c224839d1ade28ccc9f8d7917750e760a880db0e8a2f0cceb9349275603f44b896ad124e2f143be89ce86cf036c0a88bc3196a675c9a4990117150d161938aa3031e2bf40a88aa317862bcc5438cc32d590c9e551800515ea0c9c21f92ab302a0cec9a3927b295605443f08bd508fa271c8cd837b068a2b940f28320868b5cacac98264864f2a8c0028b3f15e90c762dd97e2856b096c15a40db81aa0c9c06d8af5000a2a8a06dc1510fc22f0c94b80db05d22a8a06dd29716021df40a887c115ee19ec4d0899f2306151c2d58bc3063a2a8c54385ed068a2bcca61922f15e21cec224813d1f125a1cbd7952503160c0c02780db03aa2be21a2c151252e2c043e0867b0b562f0ca558a2115e20f242e2935315f210e406f8aec864f03543cb8a9715ea2af45519987063b632458091830a8e2bdc2d88bc30af25f8c57c42cb86060c74195426984e2413c82a879d208501a629c80ab00d203820f4cde9000a320a0e9ca6d0db62982050cc45188e31240ea8c4c80ab01542ac85b7026a4e6202ac619257e02840e98269064e07a40508055059604d42db85590dca0d142298324868b1f4c3c9861b038612e42d0432783d20284193805484d337641a741d38f2604d42db855903a507a605087930c320b2c09a85b7257e0d14134944103d251321a2c0a10b6e1e4caff4269961e5132050c7930c3204d495f81e708420ec40508b0f25fd028602a80a1045e2e32050c60d026a028402a86d10f2645d425c8669062e079c1d884210c3a186c30c8617257e0d14baf834f246a007c23582690f9a20f44de43458f2604d40f383b10842187430d86e507f664ac15040a18f2604d40f383b10c3216dc95f80a12cae5d7c91840a1864601563c986190c2e0b2c09a85b7257e15640508ce924320ecc1d894df0b42015425c834507f6344a1a2c61d0c3616dc2ac94eb26e21464cbd85750fea042c95b40a18f26186409a85b7257e156436880a1229e4bccbaf81d3a4320ec2050c2cb0ab216dc09a87930b4212e490c94df0da2187430d8617257e0284151829b014e00a437295b1026a16dc1d8948303a502862ac85b7026a1e4c2d084b92432187430d92bf1a5e0ec41a280a106ce042cc954367826a15642db87930b4212e430e861b0aea143cc9580f90bce1fc49f440a1818664ac28a80a10ae90d162db81350ab248643c983b108421b4414f83fb23e248c219cc33920fe421437f908686730ce4388870521190ce66ac908086575a043868717223d0c76383871d22390c6600280be85eb104c77342cb826a5bca14bc3070dba0914a4684332f71097e16a832084a71e9cb1e9370848f02b435b916d0bcd08e63d3920f26e10836323912c83d34fec1d841d3b09a36ca0e6c1351b160eaa082c67f227a670a05ad59314350286008802701e6216204fc1652f45020e041923d01065ac408282470142209c0e692cb0b72027c24098cb0656) (ReplayFast.packedGroup 6 0x9ac3f64a0d84d635aa501c26b1a4128061358a1493ff09acc2a49fb84d64a224f8c26b2c79238613588e0812f09ac04b42f384d60bca4f5c26b300d2266135889891fb09ac47e49e784d6571a4f2c26b147d27861358a588caf195c06d49d584d666c24e8c26b255d2736135967c938309accbc49bd84d64e9a4ddc26b317d269ecb380da934b09ac59849a184d655fa4cfc26b26ed2646135948692f709ac8e3481b9036036a4abc26b31a124c613598b8925f09acc7046b784d61ada496c26b29c5249613593d4923b5b7c06d425584aa036a48dd70101b5245e1359716921b09acbb348f984d65c6a477c26b2e3d23561359632919b09acb1548c384d658ea45dc26b2c7d22e6135959e916b09acabb48ab84d65712442c26b289521f6135952090f309acab4486b84d64f92432c26b29c9217e135933290bb09ac8a6485984d6478a42ac26b232521061359188905309ac498481784d6469a409c26b23092026135916c85270a4c06d41cf84d6073a145c28b01b50a4614880da818b031406d4285850a036a144c28901b50a1e14380da8187030c06d41b7836e036a0e4c26b0391072e13581ca838f09ac0e3432184d60c82130c26b04c10c8e135832284cf09ac133426584d60992151c2a301b50a7614e80da85330a6406d46d384d61b4a18bc31701b5094612880da84af095c06d4807b0b6036a368c6d101b51fe609e93988e671ccc06d47ef887e49ea3edc03f008e3ada371c4232a45186e2299720818f275c06385c5014e103a00ec61b003a1c02233c7cb08ce1b8a3e5c1312226056c0c8810919c24a8c014426d9cd639bc1368e568f87123c28b959c8f775b445288271144a439a23fc08301b6136405b87c30f7611fc8318fd5042a085c0fe8ed12b3a585c800447f89b21f0c7ea808301b61eec05b87a708fe2124831821703fa5674b14900088ff020c06d80b729d61e9c356826308fd1eee3e5808301b602dc26c8a3129d61e9c6cb808301b6136405b94eb0f4e1eecb8d47cbad6235ec51d47c39096020c06d830f016e020c06d84d929d61e9c5188a2d0f771d74b588a3a8f6f4e6c34b47ad95822b9a3d5ce212da228a41378f8b0ac6412a295d8650a56418a044c0890412088481446aba9ca1944b18815689b30684041884b2596493498899890902121c2c6858f0b22164c26c87ab089a110417082d90ce21aac40087fd0fa218aa355d989034219340e585b3001e00443fd81750d5618aa3d5c08306411e961d5919706e648c23b8c43f24f6201c95542b7a3660ada1a4c0f9080a286c1a44769841257c23a6d6d1145209f47d490e70ac643fa15ad62f0365005600a82b48e6700546d3472d802a5c1a38ec01532551c5e00a955e8e0300546c646ff802a5b1a372c0151259070e00a81c28dc7005466c46cf802a3042366c01517251a8e00a87ca8613005418445c7802a171a34ec015217d092600a8248893b005424e4337802a0cda057c015015d1a3600a8df48d13005467342cd802a0b3233ac015333519b600a912a8cd300546bb4395802a0e52331c0150f85198600a943a871700541c54657802a298a31ac015327d18ae00a97ba8c5300549e34625802a46ea310c0151f41186e00a86348c2f00547b24615802a3bca0f2c01503c9184e00a97aa8bef0054c4045f3802a1da212ac01504a917be00a915c8ba700543f745c5802a472227cc01509f1170e00a86e28b6700549ad4583802a4b522bfc015252907b600a81ec8af700548b44575802a459a2b6c01522d515ae00a86cc8ad300543154029802a00a21dcc3b920ad14de1b88f3101fa14da167cd9d0d92210cbcd40dd81ba0b3a2b2c14f21651506b578c150cfe2ec229bc08301b63e9c53f8a408a5f2dcc61e8c4b176a07aa06ec67d01b90fde2f483f68a5b43f4287c70721e910b6842842d20cd141e30a94c489a3134410b88ba89a33f0c1058fde824742c40918fe8897f3dac0be90da89274464815820b2191124600a8e66891f3fa43d5906e80fb07e403e867f192512160418e3683e70b940f942538106094c06d447787f611f2236c353019511261a9819486f30a6c041837901b510f68a3930f2b7910e62e187b887db598caa3857a830354a4523818122810f4614882232c710f1623d808301b6653c1dcc56d1fe109fe7f8827f22010c36186842726ba27a21dac00514190d6e3c881a3034e118c09e83b483570d6c0d589b6875b2fc406d436390620f3c9ae95cc86b700144c64355aa3617e217bc1a503425d3ca7580da85370a6c9b880da8357189c0d08025002618540d389a703560bdcab28bff06b50bde0d589a70c4e068430a81a7109a1dc41ae41ab8356269c0d081a705ee11ec1ae86270c2a48f445a42f78106036c0d281a129d60ee49b841ab934e0d540d281a708124bec52d86230c3a06ac3798a3d075a1b7482941ab834a4bec0d181ab2d760bdc4978537262106ae1b181a5034e102404180db0342068c18d8a2b03563f947e1838f326229121d6c1a5034e102452d8623034618743798a3d0dba437c15c901e86c706940d384090106036c0d081a3213a40f48038fdb05720eb40d58a3d063628aa1aac08301b606940d081a706aa0d8c7928fdb04ea5b741dcc51726210d8e1aa89a7034a069c20481a107da0d8a1aac9a7034a06840d3903d1f9e))) (q (ReplayFast.packedGroup 6 0x2cf433782db05a20c6c23d808314ba2cfc0ab94b9150228ec1b8884d26d61f9252ec9f7121e2aec0be87bd94ba3bf2337c31b145e0b6c16e83030106145c28c8543167a1ef452a8849107e2b84a4e893b0b8219ba570c90f09e62b9c5758ae303aa2b823decb3d05ba0b6c28b85430a320c6c51783031686243c2798b3710962114426918315d62b9c3de94b901fa313a59bc5190a2e2cf45a184f3166d2d0e9b5893a9683266405291330fe623a259fc64d009a072a59ec84d23f119be33785170a3213ba59bc31b166b16f44f29677285e2e34c8d4949ab6a062c09d81f48f7b2eb40ea8baa857f0f741e382d1063611ec181808312921ef447682bf12db0c6c26c808310aa5c9c0248a4d073a183c30887710fbe280c4cc80d530121f2489949498d76209c3cb808307ba0f1c3de95b510964dacb5e849f2e1e5f64393894924c625b45d08b9703aa2e624b6cf7912da2cd4613874518412cd60ea940716b125b660d874518311ef63de8bf728622fbc0ea936b17d900ee05686b7030200ec4b64b2d8ab22c4a1cdc39b13e223b43cf993a96531adc9918b12873709fc73f95870f3e0e6a3cccd0916d242c43cc90b696271adc498920104c12b669b5857c944b1b04592457d94aa5e72147c83118cd09e6147857d04f127ae4188a2484f33824147827913d62ca4589809293d70a3c13c8a2913d639fc345827914520a841478ad9109a2cd24f5c28f04f228a452a936b0afa0964345809326625a6441389e50246239a4f2c09300c24fecb5681f491cf032c61e457da49a1a2a147c27914520a6415186ad106211fcace828f1e2a2b62147c28f1a5911fe4fd923d1c110a3e33f857c84f30a3c473827908fe0a8c35689fb26d6567412c8f1510f320c458d447f947243144de89a114921d3406a4279851e09e443c89a1229e279213cc8e710622cb413c8f2713d63ab213cc27908fe418c76882151a592cb67ea8f07061e11fc69649eb842a053c69696b11749239e4f5828f0d162cb447394b916ee065459ac48116630b4c19048e79492239c490890f05a2580a596c68b13d62e9461e81952aca046ca5c4ad9a6d609624f5c28f06420b4409b892115b10a3e14789eb171a055c09b82a11652127c52a936b22624cc43458f25109a482c23d82592b0a10244878d2a96535ac43454b138b724b2c34549eb851e4dac345924d0d2e09644f58a4929720dc45bb49eba6d60a3c345924d0d2e243c56c46e7a1465af427f86e713d52c3e356897a92d3071c0e4801112d12c3601f804702ad28ae515800f314d094e04188f904a50a3e1478298944b032c6334a17810659ac51282a2934b16ecac1487d937a3c8443e89a50446292a418c005154d125e3c08496905b1e7486d45f7960217da044c07101110c36416830c82a320c40a84015834a005242ec353142d1f960fc8d708c3720bc5d7413f827e186a35fc20b0d7d0d8e20e8362832b212c0ca47798a921de23b1c5e90fc9048609080828e6f1d8c041435b86b62172205c73708152c1601e97ea94fb068c53e426384c6020a47bce2503550a7647b829c92f725ec0414299a9d60a62580cd9103552bfeb7c81aa8fbb114cc0a857b081a1f741a38568815f5fcc05741639066058a57ec82b167900ee056803a8af320bc2bc449d8b7212724efc1e713bd2be691e8ab68f4f16cc3fe42a38f4e0a8a066cb5f159e03345884aa38b7a04c49128415154509c67358e6f04e23a3257bcdfb000a324a174c35305d12bd62d5946a95e701bc0144af186e62432576d13314212b965a5835d023603ccaa24ad59a4e06aa100c20123c1102e203840a958b114c93d4abd9cae3a3413d8e6e84eb39ac74682751cad21b64368aac955745542b88e4490db21b41744aa58b1e5f8a551d36324cd2a5e7758ed104f63af2443c083099f221c2674a87956e2ad455c83f701a929fe11a832494fb028c03380288b8b171420844398f1210e2537c005079e0f345c249ef9d2a1682262c4c7098a3b6a219cb3916a210cc58448d393de234c10c8fd28a97197c2a586f091a7087c4f746e3a08a432c13b8f288217042c01446b98d7215a2361c9bd0a4118de17a8ad88b97193436944558c9a299a19cc6370d850cae723840f08aa56f2165c33905961c4c19542ff8b965f8a144c97f11a61b8a135c2ff060227fc14440c784d6031a355c26b0d5529b61358e3a81d309ac074402384d6008a535c26b176d299e13591ca8a0f09ac283428f84d60a3a1cec26b2af1036e1ce80da84bf09ac12f424784d6091a531c26b1a5108e6135823894c3543c06d471d8e3a036a52dcdb501b5070e0e180da826f09ac09b40838106036a52cc26b18090e46135839094ab09aca3c4a5184d64caa153c26b054d12b613584ac93af09ac4eb490784d6241a131c26b04c5293e1359630949b09acb1c49b5936a036a01dc26b007504861358120893f09ac24f4a4984d660aa522c26b310529061358dae8d8f1b1c06d476384d61d8a51fc26b27e51d0e1358742914309ac45043bb84d60eea51ec26b2ad528e613590d488c3118406d4a37aeca036a124c24901b502be05780da8d131a2406d48e984d623a2519d41d01b528b68ac80da945709ac9324a2984d632ea512c26b1c7d2886135920c942b09acce94a1384d633da508c26b2321283e1358d388fdb) (q (ReplayFast.packedGroup 6 0x23407697df15350236426884b104e11ec18d8189003a151c422808916d62dbc3be918301aa169c33e83030f5225844a687210daa1b6cb5e8b608113460c06a80830112023433e874521121e8a046c5f90b7216f434b8ac10fca024c76e4089811217e42de919701ca2a62044d18301aa17a433e85a70e8a0f74b7197df1539017e00e854723062134422884b0636020c5738ae915d62aec61b97ad01aa1b042f48de701fa1d8c21d814b15b65ab4542401d8112023402f801d03120c6c23d8303104e020c4258845109a17d409b936b0126028486280c7124228ea050c0932fc6048c0508ee91dae082c76340a18126020c28380a114762b9c3378701019632cc3c1899f1ddd048e0918aa115ce5bbc29b4123958219f485882092035022602f831b01122fec77340898636007404681890606020c4258845109a04dc9b59183133e022406a86e715ce19bc3a290f2818f0b54a9483ba811b4dac041831b0312007402f8a2f0a2e275c9c8808d008e209c06382f5154221344229183051a212c22488e6818f0c6c04186972502212452a408d810600742888517110a2c7400e8083110a062423d917106020bcc4cc851700be0c6c4eb9391145e031c4078b4b26d64a0c31b405f803a062418d847b0106017c0468b0d22e2266444285170602140c28c82f332f6048c0638d1f02ae64443a185c109de16740ad40c785e612b41c282670b32165c2ae85dd018e33fa133c6a71682288430688110de1048e28191530a7e644470d408d81060c6c00e805f0d7606241818827011a0b5c16a86ad04ce212c422884d08fe4dac36989250e4e1d4c251894b01aa494c0918ae70cde1d14bf24267a6d6023400e97df01060c6c02f81890b7a5f8c28484d10d5a020c4258925109a0c6c42282d505ae062423d8303014206541be840b038a41a413541c59cee574c748408d8106007423d808d1096141c31a408d81060c6c00e805f011a27e418d81378106212c4268a5524150236041831b003a017c0c4830309a2212c422884d0b7a2b9cbf1936b0cf648b434c8d4b15fa351202fc6c9167e055a00ec189063611ec04182bf034221540e2813700be1aac3d2801d1b3e072c306860f0c220234133808308f6062418d82bf00be1aac0e281370f4a068400e8d9f0396191c16a833f073a0b5c21786fb216910be041847b03120c6c15f805f0d56071409b87a5034200746cf81cb0c8e0b5419f839d05ae082c37d901e873b406c85884bf21b60e34561433f84be43d2133c18908f6211442685bd0f2a17e4290854d0bb6140c37880650601023604182bf0636071409b805f0d56367c0e5860f0c1a21540c4847b138a2664442808c84bf42cc105901c81db0f745b5405f86360afc26c80830342017c3608bdb0e02013402194b9153502361808503108a4d5c378405f831207144ca831b321e0afc0e2813701060c6c42a818908f6010c52788d50126023402f805d00c6183430786110ca2124c2748845109a28542a780d52b221bc407683010b42099c3b88794826f0c6c0418a49073a2684514813713a2136442a884d142a09e422480d517821b044a441c586360afc26c808310aa071409b8a490a82211450a844901aa14bc62641c5867e0c6c26c808310aa06840c4847b0dc621144268a150d7228ec380800f008601240e283ab06fe21acb9582672972563c5d9842f174d07160d0831b0dc628ec38080490086003c23d95250106062426c833f108a1ae40e2825f102e0d4430f82672972563c5d9842f885e2ea240bd395297a0b8ca5c90b5231e2eca35cc37307561ae456d46e38636020c3558d9f031211ec3d28adb067e13642de86b906e61b8a35cc9af0d822ba219fc31b01061ae409b833f06361364041885508f6209c35599a306fe03f406a8845109a2b9c40b8ae90d825ca240bc85508123e5c4e28520867f0cfc1c3831b010625a440b83730d72367c2de86e3a6d6513235cc33f0636213457383c915090cfe18d818908f61b8c12fc31b01062b6c0e28137038e07240088611069e491c51d41c5831211ec18d81a10f4a0cfc0e286cd147507160d0831b0106071451d95b524da04f4171825f0bc6179409486b88dc70eac56d4541826e28a45d28bc91a650dc62cc85950abe2bca15fc2bf05ae0c6c42683710a8217d4426831b26d65f8c34b8ae706365bbc041830310962114426866f0d8243d2337cd491a9e354c0ea8d568a83382487843718106062418d82bf109a382420d84d113c239fa15fc189063611ec04182a1125622fc465884b109a0afc1b8892113825dac0fa94fd11da05f433e820b042e345c3608fc886e32134041831b15ce4dac34b96ef11d90afe426808312560c6c9b580930d2e23b42a0814f122107d64648f6c83130dc416d82d103460c6c23d8083109621349b5869703120a8447680dd0d8243747b6817d0d3218d427c87db0a81062618d847b06e2212c422884d0cde4dac42f808310aa285434b82dd05b60b440fa85210bc6062451d896d0d82037437184bf1dd2053c15f8b9c92db1a5c4a48a3a83eb0c6c04183d112da275c30681f490bf020c0ab8b35026e1aac306837310bd252687a89dd1dd519be168831b26d624ecb7e804305410dc618d83710cde4dac4f2466f8cde020a1b8c08306e219be4258a5486e311ec18d82db1292) (ReplayFast.packedGroup 6 0x15f402f847b001a01ac07686ad124a271c5728195154d03b604189f908121fbcaa48ae509ce2c8a035c01d00be00ec4258845109a4dac041857d11f227e403584af0b620bccbf180ec80d7020c00e806b0076212c9b5884514d25af402f884d0afa23e44fc80ed81da2c2c33d8b1081db0584036c6dd0dbe2d8a035c0830076212c24f805f109a267c42e801d11f211ec9b5800d0afa0c8411e9197059e5f8c58195b30575003601d80831096295424f884d108a1e549b5857d003a0c8402f847b104e003411e8c0f133e0b3c57280cb154d003652a849f0f2a141c0fb806d00d6003400c806722ea046427c899f070a14f2050d5250e2e13e2046d787047900ee05085f5108a212c02f80ed003a11ec413808d010611ec00e805f05420604425936b17b61b0401d41818d6e28045218809030100ee426805f0542020c00e832108f63a3458981d710b21ad45e6803a83af020c00e805f05423a3458980ed21fa11ec484952921ba05f41648abe811b0a840d28083064218d40c893f9214624240c586c121fa3a342bb8b1301962f54046418ba5ce2b42076c01d108a428c37b40bb80b6099a050c08300be007415086b70a3d01ee85982771e4d017e050822f01da3b5c23d805f014201ec11780ed003a3b3405d8083045e088c763865b03f23bac7728277071a0ae475681d90092229c46d81dd06a6264450986111dde0d941ac8eb31daa1becbaf80f3069a3bb430b949481db03b423d805f014201ec05d82230106062c85990ab201209dc15c8f2731a642b428a8711215d062e03d808300be03b423d80a10176088c117823103f2053c0c5901d04ee3c340eb917d202d075e050822300f6407402f847b0176145438890188317053c041847100b201e40c589bd06a6099cac790dd0a2a1c4486c418b810611c487390d704ee0e3415c82670d7e292c1a988a71426236c874879d07cd03b623d805f014201ec05d822303f2020c23890431ffa41240a7805904ce1afc1a988a3137a23ec770904a80f3131c770803100f102ee111822f046207e486d8ee9209e020c23890f52162406c13b814f071a016415c8f3103ae03b402488a3114e0d4c47d88db137a073c50983e721ca18b487c80310e96126203dc0a1045e08c403d8ee9017601ec050823103f2017c23d8059031600b482790b121b6053c1c682b92e7a01d20c5c07b0c9a0284118805f01060794735818b1e35079603d80a104620794a6c8f3083cb01ec32680a1046211ec04181bd03ca3cf474a8b4083cb02840de8353017601ec326823103f2020c23882b901da3ca473d8b4081db01640a7838d07be0bbc0eb40bb80f602841118231203501ee0508223045e01ec763807b014208bc02f8ecd0cb602ec03d80a1045e07e400e847b010603b4772838d0572076445388db03ba0d4c486815729723acc0bb8b7483bb020c23883df07c252e43ce88651ddd03b603d864d014208bc0418e2303163ab205dc07b014208bc76b407b80be11ec03d80bb01da410c85582b931a6156c85684c90a2642ba076c0bb00f602841178231003a11ec04181dd01da3c9a0eec07b0c9a017c0418e6b1e26062e0248b4081db145c28c84f301da132426290c281db01243268b0b057239e45a040bb80f60284111900880f7028411181f900be020c238814f03ca062c016917d01da405c7fe8513137a026c80c835300f6218c433886f11b602ec1f481770f3a3e14432902081db02840fc814f03ca062c8be802d0462017c23d808308e2196c02c807510c2219c8d988db0d7e0774499838921ae26f453c87970f3a082415e80ed05e6437a104d059207e1fdc7ce41e5829e02840fc847b08e2145c28c94d906a6079402c826704d60fa43cb879d041109ae46c88dd11f621a4770807b220d099e1c68a1f0d7d082628c80a103f211ec041820905e645f488442098a2e11ec104910b0e0a443a104c0490c9a09ac04141e5a9b20d4c28c80490a2e053c32680a1044607e4041847103ca099c1f487970f3a0824135c2a91681099e46c88dd11f621a4770807b204d082681887052059079628b85110092007404186a708aa20fc37b86f3096a221429f418b8142088c0fc847b0106062c1798f0d029e3cac02c808308e20e3435f88a3114e23ec46d8ee107be0f9c1a9879d137a3d120c5c14f0142088c0fc805f08f6079478b8f1f1e160b1449998d3114e22a478c88db10d2144c03d818a83cb053c050822303f211ec181808308e207947868f2b00b20af435f838d10fa229c1a98d9883cb020c2388f0f1e7e016435f838d0572229cc6988db1e860f7c1a989bc8317020c2388f411e7626f41c6835307bd062625393670231048e078811881db438441690aa81cb184452240c786e65d7a050c083003a0c8202fc083003a1adc0d0847b109621149b590c50642271404480c10a4208bc0df84a7165a07944cd805f003a11ec0418bdb0d8202360dc90dc81131adc51586c280bf45045218628803b00742a3847b00be0234044884b16c215249b58b58811b037ca7d818b0bc64f42044c7e100be00742a38189063611ec4138083108a21348c186c101aa2b5431a808915ce2a845428d7915d5017e425801d0a8e020c02f86c126d62d642fc85490b1e2d848e282e322e5017e02f884d108a212c00e854703120c6c23d88270112))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c39d867b0a9a1e842588a9484cf2a040028a9104ce2a0c09c8221247a17ec54c85a30efa4ebc6ba897d12fe2a2496e892704d60c6c243429389020a36006847c84d7099c5418169086a1f1c09c822109b22a14c1f867d151a4914bdb873b15160df419483f90486091400e85571511099e1338a8f150200146bd8a9084cf04e41108b1f1522212c54098cb17222a3426a86bc8443020c0f8cb1f1521071602e8028832b491c5544151ad9a054209cc0ff100604e491e8838827303fc419882f169903fe401832f105e329441380d3100620bccc1923d153204e459180ff104e158408d8195159e35ec98881f10a9a4b7c5af8b330db656d465095e11f550656417923d33062dc209cc139030f366c3104139900620bccc18083104e2a6409c92a1253207c40c78acf31964b2c5998593101a061a09cc803105e660c54c81391232237c0ca81f11af60d7a0cac083031e33d456784d52fed061e26a818682cb05944dc8005131d059611089ad131e07144e9924d139605944c49699032a1df44ed416581061b042f684890aaa122c24685af106a2e6c06a8267001a21147c489db132e17c43e0877d024a05942ec4267a1d6440428993e8838b263c425939b044226b491e89cb109626fc98089db010607144d9882f0cf62e4487d89a3308e1a5a0e2c221135a5ac44c49247038908864c7822113b617c43c081951312099c4e9826b0b5e16a44e5915f01a909ae09384890aaa122c485916321360daa133c22113b61e040ca89890be2263c04185550916021c4b58923249a272a0cac98f0912122cb5889d326d6493499889bf2fbe272c18281950cf6151c2f08af48443211411093311311088694b8997031e263a0e2c18f132d017e02f855901a9017e2c6805f0442177c0e286c922420a4c2ee85db0b32133c0c28a59148d017e02f85fa8443071402686c9041715642af9677023107162ac855f038a082c2ac936b233e071411083750f9108862ac936b233e099c11087c884cf15649b5919f2b8508865098290841701341b9811e838b176c2ac936b233e14840e28291009206842ef85dd0abe16542cc841104ce466c053860f00522734442806e838b0a447ae855926d6467c2ee85970b1a0a34735826b10ca1ffc3dc8e8d1cee3a1c7458e910f3a0aa4122820b038a388c26398d31a8e088c73241c5a6d639dc7ae8e8b0416165c2c6829110ca1ee411781c4841708841058e2312763992154c2911cee3d74745879d0ab24dac8cf8e871bde37dc26387e31c463a4c117800d0d150a3614880490342466c053894f11c2183c4e6837084d73d742ac936b233e165c2cc8e770f923a1c7398e8b0ca25df41e891211c46257c1d88e65098e0e245f642678bbe1774208840d05a61cfa0dac1b51cdd067e0cf8e6a8427165c2cc83b11c6a38bc7168e2b2cfe38ca0cfce3104de39ba0bfc3c5010627e40bf82e10e0605820bfc9f901ce1ef406689e30f3e05fa0ced04f04de41ba0cdc19b033a067c7fd42099e621c1c79a41e585ae485a0eec00d04c65decc7540518532020caad8051009a07663d580d483af2e0c5c44181874207dc220835082db1e4cc368670826f09a429540ed822666e205dc22114f5007600680830532007402587f70a322494354826d14422134b59899e80d723a43f991de8097020c00e800d1096213452a80272b4200ee9b5979c804f009c00682990a2e5f7c339936b0659009e041800d0532145cbef85192d0e213409b95a113ae280c013980927220e142798258804f0d4c1ae91dd1695007614d800d801a017c00e847b104e020c4258845109a02ec37b803b095a280c47e80ed009601ac01385bd0b626024bcd80ca80d723f403581f48097029c39f9171147e183c02596b32d4e032a035d36b11fa0c0c0c5806b0d8245c486e87db161a05f454140ed80be11ec41384f92a5256d40238a1b019502ee04180bb26d602062a696bd2306020205dca55235a5af2035c8cb03ea05f40c580cd0d8243f41648b0b19a60754666403b88f6007402f800d10962114426803b01064dac1c8806b0096011cb5980bb156e1b0475b8a8081770a344cf8ae5154d01ae01d808326d60e442bb89d714061bdc1908999014a02a455b86c121fa127c52a80270a2e14642be858d0b62546c109823d133e04643ef81f7138e0fd201dc6f701060c8458685bd03222084c588027007664c4a5f8135171a5ab4210989f046a0eac0798029014e232c0fa88ed02fa161a01dc8213162282a013c5170bf1003602f801d08f6020c190803b10962114426936b0a0e295400685bd0c6a5f8cb0d80e702da282c01d884b010603b43568925003a0c8400685bd03222954413847b00be2114426936b2fc6586c0b681f70a0e18d407385f90a8e050c2be81f90892009c0358e8b08e2399473b8e3901763a12013c37d16062c9c688802681db00342de803b0106212c52a936b2fc6127c4268845104e11ec00e805f0642586c0b6879519ca0644283857d03ee08f40428029097618d407389f9305203b42ef8173019616842828c6282db020c28385bd032218d4bf180e70afa295409a8b8d2d5a627c04283ab076603cc2cb802900d627e4c1481730b0a27dc15d816d086a2c1a076c0e70aee161c2ff8eff1e9a09cc7ab406b8d5a102c3f6400d80764dac041884b109a) (q (ReplayFast.packedGroup 6 0x50c5a8813d0f124684166917509ae302c58490930dba42d40a78eec81b32ab415f8b4f0bda059c5a887c70aa616a408099d7031e2bbc5a68ac70e7616ecbf1936b133a2d245a385470db61a4c25580d9165613ec09e91a128da19cc48188830e3e132c0bc86bb20650d6606982bf108e0d62069c2bf01a648f41acc0df1699034e0f88b510f8e0afc0698b2b248225fc493835881a707c415f8aad1d262d3c06994b3169a063cceb8799158e035409e85b127d25a1ca6f84df1cd9034e55682bf169e1cec9d58975123e40140694359a7362d1c349872b169226945a6435781aa07c441e98bd0e760c245959389099d0c26802916312b657d433d939b17c507463b581d081db0a5c5958135155a2d3c2f687971672059c2de83570ab20c24563883501da2c6c43688710e8e1e444b889272f922b7cb658b090862515419487ae86132d3c3cb89b7061203b429a886c86af0a5c5958aad169e2ce406a85bd106a0efa14bcb39169e2ab41ac835701aa20d49a480fd246a2b1c095829686b32d3c3bf8aad03e20f241ac931501a90d660f884cf169e16c41e485af0efe2ab42f68797136e55944138cc926121cec58d97af022a213c8238b0926d65f8c5a38bcf16910d5e59c8b4f0efe0e1c55685ed0f2e059c4db9565104e03b458d947b0e8e651ca8e9309082a10ac56385ab31622c240988be30d1a4b92076d565104e460c2a38aad0bda626c076873b092a49e44b8932526d62f8a14bc0050efe16f414b433fadae0644bf98614852f169c2a9936b2fc62d1c5a494f9139d07468af8b4d2f5e2ab409c81470226037a0a3c1391006032a06fcaad03e2133c0a38b5101be07445f44147907a62f49c4956527361cec59580d5168e1dfc08085eb09f9037e26781f10f8e200c9b58b47028e2d24bf1854d09fe163c29f80c901be2c2404082970da1051e3be85f10b5e152425586db280a4b4c49385cf257a051c2c541d1946a05bc92387d316a22cac9b582ff168e07445a4432f907a5c32196c5bd26e501ce26981f117c600140398aa085eb0b145ad42f39ee23da42b18f4885df136cb0e8b8e85930b243fe42cf80aa1dd2164c7d312ad0b16575807303e10afe09c8b508577295c55041858262061416f934e857301245088885322d0a0616a82a084d7210466e407ba16601ec13b904280f701ec7894245927e23ec770420d8f7641720bfd34d02fe62720fac96f01ba3ba20bfd27d02fe183c135820d089e112c1228083327624ac30893ff03ea0e6c3cd939b2222190c87f885d2b3228920fac245089e08340bf860f04d64a5c041927d0bfa153407380cd03e90916243844b089e05fc307826b27fe020c93e96990642191c3288799037e08bc4098b23118a52e469f8bd3048a3002135d3ff010609acce78888841b05fc320864d0c9218449ff879910ba49f4617828082ff020c0bf8013004a06ac57f9331041a141cc008118841b06840d28083095a0a820bfd3ff252e020c93e820d317a5d2c96896b12dee23e49cd9111090e4c442a6851702fe273443294b90441083610684868553564ca4d420d81060ae4154820d05760f447ae86a30bf5083615f927d27360aa4106808326620ae494b881f089e55942c486f50ede1e6455a835f04410afe40c989c85774e6c40e94132aca467a154c26b01060ae415482a085731b4c53387d710390aa61359297010649f4c4e844f0bfa153428b80e7327607d4066883503150a06acc8b2284d74ffc04188b51046113c483426786ae5e4a0f0c26724fa0a040f8826704d616ec1f597d715a610740f08abb07ae42aa0f0c1e121560eacb67814b029e3e8c77291f1046a4682140c1f104ce09ac1f582a92bf20a0459d42a9a4fa099a135d27d04d6001423883eb15521a14140c3c1215509ae0028cbf24fa2a8455c83d7083a42aa133c00508e20fac0f88ab7156a1f140c9883717ce09ac140826715710a060028ab7156a20dc23881f105020a3ca5d80d5282a0a0e2d895410e6247c434f4281800a1e4409e883707b626346798aa10cfa13c406a91752d7e502c3668053235d09ae0f88005156a0f6c8b08aa884cf107442790e283e307c4110c221153a02dc4c3844f04ce174c54c426784422a7442282671536020c3cb826b0d824e6c8808a930afa5602110cb1f1522020c1338a9b0d822c7c5488139016e08844b5926305022a3c9208a8d088e0a4a140c0b7163e2a442208b1f05262a42110c267153604e4c3e85ed150102de0f8808304ce2a6c05b8a9d0f8204e45448a810dba2554926896b1532498cadf41a98f8249c49218954816f02dc58f9297152102de1108a89060e2a0c54480b7163e2a4400681a9242a111491f8a8d153210dc13590e283530034544826715362a3c21882450f8a32c446f896b249a2a641358acd21c6654459680d4816f2a0c544826715360aa45478cb111ca22dc0f8826715362a3c54482450d820a0c14080b70352094c14c42a995062a243ec8b1f15220aa421b921315190aa691f8a9904d61114422907c84d7099c41a8a9a84cf07c4135822104ce2a7457d8a8f2dee2a2412296ab15064c04546812b107e1f344c388d1151662f43fe86490eb21b142c1939b103a2a4c2e1888d1529099e54080051522212c133826ba47a2a62133c77d04ce2a3c3e981390bfa17ec9cd87fb0b46) (ReplayFast.packedGroup 6 0x4182104c20904de1c1c8294279a0da122430588d707d2418a0eccb570bc22d620cec083093e031c00b949b337216dc28985f881cb067479840c7801a3c52047c3830355007628b85f90b1a020c047801d009219345a0408f801a5942033c0672ec501ae1b99834804f009c006808308fa10fc035837301ca031a035c00d08fa0e9421f96ad01aa009c07c884d224605fc00b800d01061d3402489f104e24dac9af806b0bea07c404794b881f34dac8cf406b8dee0b2c46a804ba97207c200bc04b01f2009c00b8049034e029401489d70105012e00b8083004e012c57899250a32193406a87c900d5005e4258083004e012c006827906e6076442a828d002e0d242e5849f218a1aa40cf850d01f20ff41a84017851a020c01381d910aa09e41b9800d0b96127c52a90c50d52067c28680f907fa3ac41a881750742005c252936b281e45fa1dec44d1d6263cc8ea4349b0e647ac8cf41d9804e09e494783730106012c0ec4279804e020c02589172ab624344de81d9801a43140ec404b90ca1cc41ba87f7311226f41f64027801a020c013804b04a70a6415186ad0fee249204bcb0f08f9012e006804b08fa532c00e404b801a11f4006829b014e020c55e8027090a0fec8e980971f821ad44f891f12d1a0d249e9402784a60034041817f1096009cbef8517053228c420591d9080a27fa013c04b10962134129800d01062b949b5857d03ba009cad041dd909a212c041936b0afa003423e8a5529961ab40ee827880970e14129800d08fa12bcac98b0f009509ee87f8fef04f641d2129c00d053611dc006829b0546020c1298a6d0c3e588449443bb821616dc0c842458c620912047c9a9011d0ece40a97ce8757017c576439d9e8e09dc82d417f908a05fa088c55930bd042e088810a873707e419243978092191c0e7438d94de323c1ea8b7c805b00b403a438ba9ee323c1de8c76870332640028e04802b05bc22c8e41002a103a1b8c34b019504fe0d580292b7a1e2409f40bb8176234a1b5c6290cc10da602398b731be00ac47785e7072e116c35b4245898e196c1228682853b02b4051829c86cb040c0f8435f800a64521acc6490fee0e2c2c1997680ab1d9c3ab80550ad10d5e45488772be50d2e91d82fe804b48f417f4013834e004c0128380866f058438189f885ff0bfc19b80050272383219bc2ff066e20cc64e433785fe323a184d39b26be15349f4943e85ff20ec06c42e98a2e17f2139d05504e63cda15fce951d321bec74b41d1862203620bcc1a1034a0a6a0a3c37302ba0894b0a413b8276036493e835328f6036493e8b4d169e0d4c359936b169a2d1ca2c867b216104ee06c80af2696133a080d151103e037e353858281b302bc04340d3815e133a043c4cf16a2021c91e97df169a151c2de97e326d62d242bc8b46810f0afc55682e91636021c1af80d4810f5c7455682bf169e0ba458d80d31656021c21c899d0ce616f4a208071026a151c2758cdb168e308c69185a506520cec20a8b392fc64ff45a4961111c5021e0698b2b0b7a2ab415f8b4f05d22c6c91880fd16a21cec1bb8527082a021c4be93c30b022bba043c5bd155a0afc5a782e91636034c595944124620ddc61180610e76043c07e878916a226dc8b192532a26021c9d58be3167252fc34440d3870e0402057caad136e036406a813b16a20afc06f8b39028e034c0578387248225fc493816715be040491e8b4d0b4e60fa0b3c5bd08cd02be06985bd02762d4455680df1672051c15f89b7165619d42b39441161210cc0b393512fbe2d342a38b911f7a02bc56f416781a604ec5a88aad01be051c2de8b2b2462043ca208567136e19d40a1835302f603b45a68789066e1bdc3a490b507c6065c44988dc81a7037c59c813b03e20d6406940df9b2a2ab406c80d502760afc0b38179108e2d345a880df0b7a04c4912996915665f7c20a8b090192151c7de91ef15be260443f8915168e5f8c3bc8b4881bf059c55680d901aa05e44238b4d02760afc06f41798fa64cc43fd81f10e760c2491e8b4c82cf04ec15f8b51155a036406a8b4f05d22c6c0bc8b4d24c2040455680d901aa04ec5a88b4f02f2059c5a64179954635e40f8413b81b20354556927d169a05e45a7813b0e8a4c6c0f892f722c6256c7dd8827226e36520bcd27d169a20f4998835682772ce406c80d524fa2d345568b4f01da305c0f840d98b6204ec5a8927d01b22d340f8931b258203b209dc1790276491c59c41798272200c5568b2b02f22ce4920814712fe074449380d305fe626c0f84179900605e40e8834b06bf6684b8e434baaca059c42742ff8272200c39d8765169a213c89b933103e105e609c880301962ab209dc803155a051c0e880d312f207c206cc5b101b20da459540d9828605e4c96845d02de1f649618a6b05fe54a409d86c681a7050c06c80d2862b0a5c5a64179a4fa2d341c381f116720a5cc5e87570ed60d2c18a8b1a82cf16ec0f882bf169e2d443e097e326d62d245a386931656491c26741018aa62cac55682bf169e0ba458d8b510f8226dc2de97e326d65f7c5a48b470a8e1b6c53a84ab0b4a25fc4c0945d120a245456393b9126a032403898b3267e1f2c33f8ade81b3036406a85b1155a0afc0658b510f8e213c3b2818f158e0404595928b17f904063b2968730e604548c185b10ab2))) (q (ReplayFast.packedGroup 6 0x22c4c8800b06ba2d2c0238dd681cb002cab2808b03561dcc3ba86190f4d037600582e88183002c24340bb8d5a1b4a045c00b02fe02ec04586510c9a20043238083137a28e4307860d26be1bc489490d28177022c32889828117022c324800b26622b940bf808b0c921904365800b249a1e64059cdcd1b9620ac0658c6e8117002c04540a982722c9a045c08b015102c61698292811752b492685fb0b1a022a054c60d0152195405885150bf902c605880828153183404180a9016309fc73f82a1054605fc0f2893c81535594307860d02fe020c184924d0de21dccb358a6d327624f4476408b80164e6c998817f01061a5c1498487004e08d41bc892b1222053c60f4089909a16ec301404d8c22186434a401d8e1e1bf41ce4017807a6412005c083003a01344f0800d08fa005c00682a3009a020c0058a4f0c1e00744bd936b3221009e307897b016202cc0418b292646179c22797608017020c00e80890016029c508400b801a11f400e802705da0134044808311aa005c721812120de002c041804d11aa005c00680a90106013446a8017001a213442580c116d5002e0068083009a022446a801708fa007401382ed08822104227844d008624b4432800b109a212c39782cb0bce02c40ba897b003203d405d9465111d009e02680890086020c006801d004e24b443280e5011621d4005800d08fa0074201840101061adc2f3408b803a003423e8083009a02240138043125a21940728443011602b4bbc408b801a020c026808911aa005c06e808b0243025c13e87131e610376006847d010601340448225004e010c496886501ca10fc00e8375002e271472180dd1e4240048308f8f07125d1a072c083003a1adc00689f104c224c4005920081bb0374502863a81bb281c4fa40c7a0ea09f479b4027810600740268089044a003423e80c704c224bc50780b101ba4f34041817f165a11bc0138b29026a5e6206ec01d0106222430f893104c2003423e801701ba1ffc426817f165a11bc01382a8815302a404140dd803a020c13080b112621adc50685990bcd031e006847d003a0fec00b804d01122714112808311aa0034041884d165206d410940c18f3a10b437d90908113003400e8017054601340538a51010501360448017001a013415180c10106090423e8237088210fc33289d703ed03060448017001a0134151801d010627c4260847c8177212cb59972a8113213400e8017001a01341518083152e11f4242976f091e02ec573936b2ddd013600e89c5001a020c00b801d009a022423e404d818e003423e80830116007417580171c86191c060804d0442053c0e08eac809b05e42de81571c36057c0268865148a5b54097989b005203e4a2840c78182003423e8415003a090c413823f040e031c2278447089a110456e8abb15d62b6c0b48bc72481031e26c801d010622ec221844515d22aec5758ad70106209c0d48aa08183003423e801d002e020c172808b01131adc06080891652082c005408b938a0072013c447004d00760068017053e0a6c041827102f20074509865106ea2194426817f1096284404580a52e561e3c899856d114102a636080978a5a41c200ec01d0106003400b829f0536022e8c1851514290076006801d08fa105406a8017053e0a6c024808304e221340bf884b01f228444eb8a03110a4dac9af80a92266146c3df85470bea025c1138647072e2f34bc3854b0d220bec30c87df088610fc1ff814106fe03f404583073301022e041800d002e0a7c14d8049110a0354413808b0d82062c7ac4097802e003414d80f9053e020c9af8049110a05fc23e8097089a135437b82aa812f003400b8083053603e4425884d01aa025c06387bb21fd031e041800d002e21344258097053e0a6c07c8a110152146c2fa854704e244cc3df935f26d605fc23e841501aa209c07e808b2b25025e360813716d5022e543808b16d62dbc5ac857916c1022e75f8bd712a9007606a800d002e0a7c14d8049010609c441384d91186007407e884d1422275c9b595930122288442f82070f7e2b9c29582691d7e2ba200ec00d002e0a7c14d80490106071c42a88c3041a0dfc23e8a4d0c22183c306884d02fe4d7c50889d7140622149b586f1077a64440c082f30d3252e40ab820705f6605a00bc0970116005c006808308fa00743568b0f2b26212c426899f0b9622641c181dc803b212c00e800d05321934041819f012e0354045884d01f2267c3d588e900a2048a04bc083012e1ab406386d3124a128a063c083001a005c04b81210ab21fcc70e89ff080211f204bc083003a003414c91830a262852045c0c7003a0034045808314820a6404b80e4818f022c00e8017001a020c0c4829914621ab4090884d10964dac3b9857d093e3944ace80c70bca02c43f68b0f2e7e035412c875101b9031e041817f018e179a04bc0b1012d06260418917121a656a072c01d0116005c0068083053228c409085e700561fcc24f80c784d6100c23e408b9096031c00e800d002e020c0ce8113133e0df4862808b15b20392045c017003a0034063819d021e044c041899f06fa431432681cb08aa38842e5869b011604243398209031213d48368ed1098e07620c4c5130311022e0fc835302860034041847111aa022c11280e5233e066c31781d90cf619dc10482790e52) (q (ReplayFast.packedGroup 6 0x15c0b2814d1f52081403b84bd03ee175c87f42059fd642cc10b8f33006a0664430886310a2225c075990506a64734b47414d842e00d41b0814d049a64120fbd0f52166085c85e89b1113907768598feb008a1384b7f901d2bf60d84b4781d98bae3ea20dac6d5036a43c20e3caab15c506d60da8eeb1eda3ccc87780990e7a071c80e41b59eda43bc79980990e0a43d429190ef0c8a07247b68e8d036a407411582d11315073e02b82c302fa65f449941c9842a42ca0e3c939036907160ff83572be1070602d82c71e3906d602d82c71fa106964c9901c833f1c34877419d91860a2a0cdc20500b20acc3bb4173843642ca0aec21d2165051e10190b281ff0f5485940d3840a087c80e992321e901ae063806b1559031e005817f220203fc55c939b26622d6c11080c701a60c6c3ae8bdc81a7024c1628eea818f44040638b1521ea034c37b860516c5048628a90e681a74e6c40289a5292a44b2063c93d0e321bdc2a690ee80d749f4034806b000a02bc5a680ed099d01ae96085bd000a034a034c0050fb2066c0cf8a6b036a01ac03480c702420a8c51886ad0fd9048606380050336067c53581b500d601a4862819d000a41c43608b4e818f01ac0da927d033e001409082a3028e28e49c68773018e43fa0a3c06b036a048415180050336067c535806904ba1bac22d82f70b7a49f43ec81470ad24a4c19f86aa828f00140df86530ca2279c83a8b4f13862d32090c0050336067c53581b500d601a42de927d0fb2431404580bb146260347288121080a4764bef412186fa4e32034c2f70b7a1f6414f82990c9a01a422d86eb093e11542078409104a184c17c8171069a167c0a3406985320a7c03480e70c9e3bf45138f5880d311548e280690ea501ae0cd85bd0d1601ac09083232dae1f6422d82d705aa622c2cf859b2226452430a4121833e00145a7812100d60694345927d03360c8c12d82d705aa622c2cd878b2292042c9c687730d8243fa085c5bd021647da090c06b0d1649f40cf819b000a1ab40908323011602ec4fd96cb05ae128c325988b271a44ec87c813b194d04860cd85bd0d161f64191845b067d01ae34581b5033616f40cf87d900d60484150980d0646141c24f82a708b65b2c84b817102e63a8c2cf86e48243290408981c080d71a2c0da819b0b7a49f40cf800502ba0a8402f812100d64e3482a90ff04ee3cda035c68b036a0574150819f24fa066c2de805f024206843ec8d07038201ac0c885c483832d74345412183421f64b9587730ca23e7443281bd0b0604842e2415da4fa067c4cf868b036a066c2de927d033e00140ae938d04e63fbc117890d16364dcc09d415d8336057428997de82bb1a2c0cd8b011a0e06d419185bd24fa1f6422d86eb0922103c204813303c601fc193815d2f3a2bc411e41b583361f64bef8517038206d44e28a1104e244ca0e0c19b0fb2275c501832308b62c3430a41b583365f7c28b850b26d616f4bf187d9147a49f40cf800504722af414d803f008e4c8c8fd94471172138c0da869727b60cfc9c6827a836b08ec3e18eb91a822b9a0cfc19b0fb216f498d883d0ff60cbc32481a9107a560c0cf41a988b66054312419f800a0c8c32780e71eb2067618389aa833729ac267416786b664b43ea816f08ba49f43ec85592a863a7c2f38e410d6e1e0c1b540c9a4fa001455c80a917ce001491e8ab70f8210a42de8139131a5f8c9b597df15622f8c2a386db095661e470a897d130226144d592dd24a624544a688f50a523aec2ea85c90b9e0324554945d0b4a03543b099a1224a21e4ca2914b24520edc5a98be90e7636f40c882510bee0ca42e240c9826a4e7c9348789008262445f4927907e61cec19483af087102a60028ab9027216f40b380a90cf226ac0ce8981122a2534bf1936b03365f7c5588be30192151c4a88579279a62c455998b30ce62ad42ef83a724d2308c8f88438833b00144f48fe1194a2ada0b3d96917d2001455c81390b7a2634bf1936b2fbe2ac45f185470db627cc2bc84ab13022ad448a90110a522aa42ea915714122a840b389ea833716f4bf1936b2fbe2ac47258be2810f00142de8be716a64cc44138087157249f40c4d2c106bd021e2de97e32fbe2d542a38e8080fb021c002807d154106061368a20826f029c052826d23bd02260c0933102fe4e6c17a8089026e1a5c41788ae811305fc038933127360bd40c0801101061cdc0c385bb1242275c1a2890f03120224b0f4181a66205fc008808327360bd40cd8137030e16ec57483450301066e0bf939b05ea1e5c41786972dde43ea0c4c07103022ba448792b912410606360882b2201050603881f9055a1a2cb93800d0f6a1e6409bd33127361eb2090c1331352057208bc36501a903d608b997b023d039601f80a3038902ce30c86110b66201a054c0d9000a1332045c649017500469268011001605fc0459311273615340608303015231ac6378c7303aa31a2054c01102fe02a4065408b8016559406a801102fe02cc0458b25106a032a045c08318e231cc36083f7082a0a4a008c08b010606ac06080e5148a073c0e489cd001e0044331804a81cb03d40059565011605fc04181210ee60444a93877501ca4c443e7939b0c3214242a68d7f29ce1bc409189ff08020a4a091c33707710486005933115c903d606e80e50106) (ReplayFast.packedGroup 6 0x19c01a80e514fa011c3ed815903e100d63c2853100ce0134a924017805e005c00482a3001a00d477580392efd00d600482a320e2001c7f580352ccd00e60048017005e00340bc9071054600e486e829b000e3a34c7f8531009900e620a847523863bac07295252efd00be00b800905460a6c003800d1fd60b9c175901d21ba00bc01ac8a3112e0272017d0710cba0abc8594017801a0024151829b20e2001c7f5851521ce00f431f801705ce40744e08eeb2cce228c0cd88970286052438581b31f5244041a9800b06d2074200bc00d000e0a8c14e829b1d1a24bc40489d72ec605bc8204009801a005c01a802f001100d632e86590071002601a8f33000e00347f5804121ea47cc80e90b30012228c44b95d103625a3c1b090e7183a3ea2004d0b3001a00d415080ad002e00247758feb2bd247a41c3838921ba42844b380f3029e055c0f8404d815a060c99184b2808300247758feb0e2a2274439800d006a3ccc00b90a30106039c18c80ae806b005c0048eeb000e00347f5802f013a0a1c44a9051056e40748f9891300ce43d401a90b301063bac2a78935029e301c0028b7e806b131c090402f818e0c8a00bcfeb00123bac0178007001a0a9416d82d5203a0a84af880a3016e228a004c0c7001a0174003800921ea08d436b828114fd002600690b300f2031c0038feb00121a2c52c83230452437416a901d054247a44518515112e005c87340099fd618cc00690b300f2031c02e81af112a226c8d9888110f601341928229203a0adc8f4905121ba02b414393f903063ccc020803500123ea2020c0ad00ba3a34020829501d603cc850838906660fac259400981fa052c0bb8107051e03ac004837b04020e1c4b3404d85b60b5480e82b720a1001e0068feb2166001c107821703fa01168388039a1ea47cc80e4007801a013477590b300f201747f580a71f522bfc01c800721da01dcc8581b321fe18fc87384e52b720114a07856f052a04bc0ad4077809a3bac006822d203a02b47f58fa9007201e444a889b236621ec44891e921ba0bacb92977900ee039479982a302ee08d4550407782f63ea40758107000a065a003cfeb014e3ea401c804d1dd61b54878829b018e001c11a88950d1601da053d0b3001a0134775805d1fd6010406890f501fe2254053829b018e08d4048868b09ca1d3a053c04d1dd60104006807900ba08b414a901d01d603cc8508389023a41c419a88a3014e2304b0c411d818e0b5453f40ff81a243d40268eeb001a42cc8778feb2366001c116901d23d24374175870d20e2031c53f4007915a46cc00690510536031c8f98235203a1a2c00340d18e0a43ba053cfeb035e06cc01a89c11e6501e602e8feb06a6092c1b081ab1f520104079829501ca0a8203bd0b31fd606c49db81ad21ce43d4b47836109ca0762026c00d1fd601c4017819f20e2013487691f3203a42cc49087410c7e18f487390ff00ee06b41a9824b06c2473c7d4407780b23fac0178a77113901360cf907121da013400682d51d1a238436a80ad0d6e12dc0b78246809b3fac00691f3203a07fc01790510aca0af4af888a910d2016403a400d801a41c40cf8f6d001a41c403b8eeb1fd608440178057009a0a6c0538079028601d443180b7912e027428a90e7216618fc0d98361147e3ea203cc0771dd615940f84077801a41c40cf804d007e00348388f6d1fd601dc80e805b03f61e1c451889700f202760d8812080f3003411c4077809a003436a86e9012d00360268f6d1fd60034775803f00ee0a1c82891f51162463442b809d21de01e480e86e92dfe43d427090b30c66439c10b803d225d02760068eeb009a01dc14390511eda47d438290f5046a22c442b918d007e3fac74687092202027433296172dfe527409a84ed09ca1ec487392092d1e2c1204ecf6d203a01e649c95e480ef1b540068eeb018e1a2c03b823521e101de0068eeb009a3db47f580c70a2a1a2c87381f9045242cc01e863f203a5794afd88a306a60d8412588fb1f52093c2b08a70801b01347b68feb00e2015c017800d013a1a2c50181f9016e01dc28a90f521ce18cc32c84c700f23b8447f889d1282641407f868280ef07e4115901d2bca228c44b88fb0a2a01dc8738fa90c7e29c402381b30ac21c6a05bcf6d0daa43bc2a1852517c902761439051013a0b048fa88b11166463443b81c90362439c28a90ef0a4a034203bc1f904561454859901d21ce0d84714400d9dd600349988089063642cc0a780b6809b3db47f58f3305460a840da8077009a3bac063811d3126407416389aa823b015c04c82a505a60b4486e81c520390136151807705423fac27582350e7a024c2b8976b009a031c80e81430f2e2334192805b058e197412882d31d1243741a890a1071e077c45388db2166092c0fe83e480ef3fac87a89d900ee439c87a8feb0c663ccc01a82a1054604747758057098e635415a962d10c20d4c8d980112bca40741688322823b0a84151811d04520b440638324823b01dc87384891fd643d43198f33006a026415082a303321b5480e805b2bca57ec4518353112e214c9db80eb00221a2c859968f06c2092c7d495bd232a010420297c3080e0fec0b6814d06461f7412d8615027e01fc08e8767109d053687a893d220101de7f590f50c663ccc01a8099054642cc10b81dd1dd6)))) (q (q (ReplayFast.packedGroup 6 0x11ac150829b064a010406280c300ae145402381a723e2565c38e81ed2d0e19548d49809046a50ba023c6d10542010402b851500661f4414d804d01ce031402380090356047c8ed805501e9015e8c197df30110026368832f01060a8414d8325018a030c0048a3280671b44150829b00820134073832f010611ac06198f1018a201c01c91f12fbe41040198046809b1b44022c32f006d0106368829b065e00dc36880f101e6391c077801905420a6c041936b007a57640228041008f1b44197808314e611a491e82a105361bdc01a8bcb0c9e3dd2022c6d105420a6c01e832f01064dac07880f31c8e011423584cf01de0424937893b0399011601e808326d603bc020c3170ae249bc267403d8032475441091d505be549201cca19023100de9b5854d09fe5af4bf1808105c660b201ad36b01062b2c01a84cf2fc200c201ac00526d6020c18180c50da22f8c55c898d03aa2ac4b5e808105c20282018c005099e2b2c5aa85bd2fbe151c58b8579155d00b65bf8b8103aa2e2200bc6f700361874bc588f72e8a12ec3ca85bd277e62cc2d0840914e60afa004c76b001204d447b85ee80130c9400483b10f2618ac4c6800501b100361da8a648013068c0f3862a8003000487e80090b7649f461680c7001249f406c8005157204e48808847156e000400b8aa1001a61e44be92530fce1cecc8185e901aa288c86e90fd05c20bb414f8515133900360028429084e108c5f38c3513550026063800121fa00b486e8035006244044278811102a00345a680090dde031c0578be7155a000487e90dd006a3a340be84cf1eda16f4076806500d2296a004c0c7015e2f9c880800121fa3a344d58437165605f42678f6d026a0022006c02d001900d619780d9000a2ae42148427083a108c5f389ab17d22aa440d816f0fa64c3c455840e805b031c0008415005a0cbc06c82ff000a2ad455c991f130226144a688f5006a11e439183db0a8e5f7c0f840358002031c06c8005002e2a8487e830303a219e4176829b036e20c41e790b2805b031c00090fd005a00c644f800510762ad2017c00b109d00b68869100802f005c04181f9000243f401680d924fa2d3433e90f50cbe48248dc90ff317a19145a79687198900b61899071000243f400b808303f20c94170800d801a437200bc1f9061e00bc838400d88e642ca004c8150a7616f42d0400797f20362001c2e33291000600190ef258a0004017800321de001c11891348003001c0048eeb01060004006822f0575003600192c68013000c8778009203a4b140038285001a4142004c009002e41c48f98003226a43ba00bc003033d00260048f33000643bc00080070daa3db404c85250382407400b8eeb00ae468c82882852589005e0d08043044a071a004c00321de001c14892c4800700247758003002e000400390b30826053c56f80d903e249f45c6947b00d606da00bc00301810026063800700061b5401a800900ba000c00b829f0daa1b5c04b40098006005c0039071001240744f6850e80133db482886a10002001c36a865d0012251a00bc02d002e4072016c00700061b544f68096802f001c016828b1e66000c36a8031114621bc00b80358466025a018d071056619748598001055e579486e8f6d05d6104c584402d800e000c36a800991aa025a001c00700120a140018eeb045e00ba001c0c7000e00248cd901d00b20a14000868b046242cc87a814f005a0a9416a82d30ed23db486e88a9039e21a40018074805b0c8c14240098012414200bc00106322b7a006c001000e0a448d2809b1e6500260048eeb0002001c0068231044642cc3aa901d029e016415e81db115221a401680751e6600c4090400d818e000415d40098002001c021822f018e00343458f33002e3db452b8008802f4dac3924009a3ea22cc43980be800307e400b80c70d1600247b68007050a41448fa88b310e60b040068f33013226ac01a800100b602e480e800505b202bc25090dc806b07e400b80c700123db4003800d1e661a2c1429051058226ac8fa88b310ee22c442b80990daa468c06786d902f605f426790dd05b240740ef8035000a021c064867d156900d606c927d0dc2116c18a402f818e1a2a00bd0b3000e005c0249071001207e436a8e8d043a086c10190f51dd640740ce885b2c2e1994b7e960905fa170409a84dd0752168200bd07103f2001c0d0829f002e3bac859821d040643d480e98e511aa018442d96170cca07ccb0481351a1a1cca00bc17320e100260fc800700123bac00b802f20e2034c14f402f80123bac01791f3034900be0048948802f05cc8388f5d02820a42004c1f9000e0174021809100120034838815d21ea13ac00381f900120034838815d21ea067400380432e5e0684072812f00ba02442e086d51d1a191c72c84dd09ca537c08485a1335254ac07d98970e6a15a2006c0c70d160a42004c1f9000e3a3400680091e66001c00681f9018e1a2c14290510136010c02e8091203a19ac459887304be43d427290e7006e02f2006c1f900865cbc02e80910b823a34838829f052a04bc006814720390036173845080130b6ccd789df2c19001e7f5800d000e00240fc80171dd6017401782a30542031c16a8324805f07e436b89d921e9005e10c821103fe0112004c00905460a6c0bc8007001a3a340178017203a) (q (ReplayFast.packedGroup 6 0x27e4acc86190075004e41e802d0fee000c0198609004a1fcc2869687001e0a64191803d0d161b144fb934f0026010409e84210be501063428005015d00f60b78459081d00d601687f7070a0092019c003005a1fdc0128a0300ae0e1200cc00515722c645f4400f907a00b43f987f7004a000c0078323053209b40c081371406477c1c1832302ea0cec1fe81d1037241aa007c02d0fe6003c28b851106aa00b400787f30fee009400185df0069003e41e802d0fe61fdc36586c5004a000c14c86090d16003c0199337003205c426785bd1a0e2c041be80290686078c099807f093a023200cc025005a1fcc0018609107a003c019933705321a2c00c87f70d961b148ec9645081e391c79782df06820d0c24e85c701b2000c14c868b004a0db41c2804509724524bec83c107b62cca007c003053200f43048019107a00b43f987f70d8a00944ea8b01070a0df40f785f30082003c28185e701560c041d18047273200c406c40478b7a16c498940418f260a64345804105be0e8c02284b900de08d4a0840458052043c2674041860246a4071403d807a000c00c883d0dee0a6417089f7004a010417789f680832b1406c800516ce33c461d403d907a006401686c50de2199c37b87f3000600f42cc85df04da1a2c17093a9081e29cc742403d8006009401687f30fee00d65108384803320f401686c500061534b5e801906461bcc14c803513ae5d8a00cc02d0fe61fdc36586c5004a000c376803d14062a948b989bb01ae09b40c0930b003215a439c8174807b153427f8003053226ec58e402d8536011401e8847005a0cbc06c402d805a0cbc9b58030805b000c9b5832f000a00f414d830304ea0a84012832300821cec3b587f122662884528815712222b2c01683db0292051455c80d529fe2abc3be84c280831ffc9ac914f0f9e25dcacc403d80060094b86993b2d2e0bfa01ac4ff30ed00ce539846913ed009601e80350ffa00440128033000500d60088003007a00d401287d30f9e48f417f993b07721fd4a6d8a03069d00f602087f7006a00f4bef8ae4808300d402087ff229e1f3c42e404180060a6c008868b008223b411a892b04ea0a844138035004a1fc43d9846d14420e34196838a8083000c01e88bf0e22000201ec827006a00440128547247a17d42a6855108da00f402082a1000609d40088039064617d491e8035004a011c098818502b617945104047904e11b41c6892a8083000c00880390d160094413803508da15442a685f5247a151c3fb87f30a2e144c943860923b200f40b58ae50262056c08f8085285900f626780311922323c6458579191100e614c8517053500d6008802506e20a3a019d23d05fe0ba41dc402582fe009414d82990a2e3f72012c1ab00060cbcc5e86c506b20c8a00bc4573349000e00b883d000500660d3808e802f1b4414d800300660a82004c60d0c320b3a001c083136a0d2c368880105420c2436880090032438c3fe85dd10020eb44da801705420314061829b010639749cd943f2a564cc44438025031a50240019103007200d4340403981062f2c01ac31700e63bc2012c083027a18a4342861d000a1ac40e9910280331b4400c89b505422004184939b00123974a1f8083004a0a6c00d80830fc2415c88180391f66000431c8943128a22b48c691f514a600d47b9403981061f847f98ff906721bec4a18ff7115a06ec8fa8fcb1e9e0adc01ac2df0735006e17086f68033005c00486d105420a6c00c801b006a1f34231837b143661640b5930b007900d636882a1053600ce0418847008d006e00b80090da2020c26785bd065e48c42344019802e0024368829b054200643688083065e11ac041936b062e031426785bd2899006604188790da20a8414d8009002e20f401b803d246a099c8ca8ae4802f1b4414d801701b60a84041832f008d005e3e980090da20a8406281ab002e00642e280f728ca1f4c00b81710da20a842af930b0536020c01e84ce802f0d9c0418017099e1b4415081ab0e3a00242de813302b5005e3e9816f0655002601980090da20a8414d804103560314c6f91db023e030c3688083065e457c43c97df26620bfc01b85150a1603d4b5191f10c6a0eec49b965b006a032c35240098066010436882a10536002438e80c3018a18a400d923d002d006e01c811906ce0df40598e71049248ac49440178da20cbc041871d01fa16f449a97df022618d40c8936b006e01c40728547082a2acc9e685df26b226a439d877b006a0bfc00b8af703d20e046a18dff1c1a1694082401785fe350400b80d5188631fc6488c8b1912169c082401781aa17ac76940098da20cbc01980410542031414d80830036069c3118627160200e43b5875f026224d49b5803701220c5c004801680671b441508033134e211c197829b0106011e01a80d88067010436882a1018a015c28a803300725a1c08c40338da20a8402080570a2a0a6c0198317247a4dac34b80c5018616f402381530122006c031804d01ea201c1be865501661f44cd98929074a07b2026c0470da20a84062829b00660c5c9b5809100c6054c99885bd247a1a5c0208057018663c4197808323e21fc482085970d9e11a4539807d13dd011e99885bd0da20a8402080570a16030cc78815f2cee04cc2f3871d0fe22c02019c0330f9e1f44368832f0106) (ReplayFast.packedGroup 6 0x209c3398cbf027a13341b7996d095225fc0a7839280030014000807310620204419802fa4fa2ae2000c00100760fac002898d028615642d8883b032601ac00d802f0106014c042873b0eda1d6c0438aa90f2204f423180450ff21bfc04a85a10aea15fc7818029015614e2043c5af000a105c343904700c50216000819300d64a2c00d4083800a2adc01d803310620a0c2e69415155100be41e90b8800300ec2d78005157204e420e87c72b9a4d4c4c288f52aca11e401783110e261b440004081832601ac002876524fa2ae420e915f156e0c3403382cd15520074bde9157065228cc0084073832601ac1e680050286457c93e8ab700e62ae427b830d1552019c22f81e080ff22349cd8022800f001c0f0406186160182003c32f317a192441e92d101be4eca001c003000d01f600180c880f7000c0434031800600c200cc003003101e600180a880ef000c44f4069800601a203ac003052d01ce001834a80e3000c09d406f800603b2036c00301b101ae0018be680cf000c4d540658006193a031c0030cf1018600198f480bf000cc31405d800626da02dc003064901660018b2a80af000c59c405580062b1a028c003169d013e0018ade809b000c5a4404b80062c6a024c0031611011e0018468808b1e4409e938480874dac01140418aa2008a012c0032e3a4dac012403fa6d6006a01dc00317d5003e9f7813d08be246c48e8cf3062e195c0948591001e0954736914308c100d6001899c805b000c5564025800602bc00dc0251076001401c802d00362aa2016c1f1007200145548003004a0f6c231802d006a008c01d81e10cf6152447989aa80770094231813d005a00ec93e803503c2000c1ed87c5000a008c33d84f113562ac406a84192dce16c473690da8077001401a8ab68037118c09e801a807300943bf83c3004600e4aa688f0807300b401283c3082e11e401c8003000a19e201cc30308ca5b3a01bc417078642aa01ac003015e20f493e802522224cc49c4883b0046258c18f402d805a28d4019402d804e00140168ab68067000c5f4402d800600b45f4401b8b7a4cc49a7801b316100b60018023325a1f54194931b004e00140128837248e258c55481f10efe049c395895912c2233c4a68399083e26ac2a2825115620c4436082f0804f000c0574025a4fa2b2a011c00317c5008612182a0802b60843e981150029007e22d883d065e62f43248024803b0fc41e081270511006ea0585df0765004600182ba801f00fc02182a2801b000c267400b84a6389a001c00b001e003404180112d621ff4b3587d1000603a41648a1710520a9418d82d5321e24847c98a3a8007004400680028023003c0068011010664ec0bf85fb0b760c12008c0110526020caf68b28802302c4060400f801a020c06e80112662006c007801d0d5a022c05d8265070a128cac9401d810629540bf939b001a00743538123249a5e7200eca5513f61bcc091400f801a037400d801d010629540bf939b26620c6c940800f077227e409187190d4e1bc42a68f2e801f4e6c52a928101261ab404581e505a2003c3cc8805083635543d68d4d1746181a00ec083090628c414c80270175006e998801101ba003404198010d8a000c00d84831462098c5878b29003e096c05a401b801a000c04182932596254c220858d1651003e50e86d2801b006c0078083001a215426c8011142a0074326924d0396127c4cf80510642002c2ab808305261104011401da49a006c007800b0106394c0bf800d09b20c1200dc083001a0a4c59880c0801f002c998800b001a020c526865111861cdc51784d901124e6c04981f4801b030400881bf001a0a4c00e80dd044608c402f804902fe008400581a10106221450880a5006e17ec1d5801b0b1e16442c98671057215ec007401d818205fc006924d060a0a4c060924d001a020c005956503f208c4117822302fe03e402f8021165200440de939b005a006c00e899f26623bc485c986b0f32053c5e9401d80f6394c00e90f50f3e00ca006c011037e0a4c111823102fe002c0d092cb262200342a6801b1c9900ce38787031dee445c122902e805b560c2a684ff0b6250f2007c17f010623a40078b2f0d5e20140c58d151ed63df43878f7a804b1f64080402186360302009c6c10001003e04186c1018d00362d9800d0eb21fea006c5b30ad61ff2001c00f001a002c01280032d6260049cd8a0307226024025400f801a05fc1508003001a002c1dc8299004a5ac40c393110a9a0a4c00d836d02c2048c3db91f9063608d4007806d09a9003e07387bd019a07c4417814f15922c52006c025001a1d7c007932d26a20552007c847001b00b436580250006003c006801305320ee4304832300660bfc3e681a90cda00848ec4033801e17f2009c00f05d200b2006c00f0bfa003c9cd802d0d96000c01c851706460ee417f869d222200344fc883b0cf6297a007c02d0d961b1401280030fee20f400780130072145c28985f50a9a1a2c1919687006624d401c836d006a0584057800515960f6c0eb403585ba152c11e40339b3a2c041c287cb1085004e01687f7004a00d40098d9d06fa011c2fc4013806a00cc016800f0fee004c2f1816b0a3a013c49a84af0231004e01687f3001e000c0198299064600f47978609107a1fdc012930b0026006c22f81610e0a))) (q (ReplayFast.packedGroup 6 0x296c09a87470f2201748d4801701c2042c3b98f7102fa4382003c001000e0024002800100da49f401d857300dd0026000806d000a009c02a805d275a62f4197883d0f9a4e9402b86492f4e012400493ef0b86013403f8125269607c2004c001004e01b441e85fd0f9a0014bd398bd065e19249d2879124fa00b402a8111031e07c42de813500125f44b0d400580020014003c027001900160008071009601b493e803b005a016401380550b7a4b0402885e10bda01dc3bf812b000a013c1e397b312b2256c92987e90ba24dacbf18023009a16ac96b4005800201c4025805900da49f401d85bd258201d4b6b87d9005a01a4013805500a2178403b877f02560174bf981b70322070c014841508b6095c02485c5065200143f3896b12e6222c467894d013e0e7c03282c70562006c39040058002017435d871d0541000600280130066001c0058aa9000201e4023807d006e00ea000c013006600140038ab90272002c554924112fe249c3c081f10782000406a85530b5200f45f0400b80160034005807d0076007400980070066001455c841d001601ac0b487c700fa00ecae6897d25ba0fcc194805f0f261e342cd85bd026a003c418911300f6019c4c6801510fe48c40c8958d0062042401485690e5a04b2007c0130066002c0358005000e2ae40c981f1026a01f401d836316422d4c43f8022801700140038ab90272004c019800b00f203540f8800f00760044418811b1c16045c0224011801e00ec00580d5000e01e40f885a9027a004c019800515721f1c20e813926a22adc2f48011197e019ca46830d12fa052c96e916324a62bbc3f5873b0d76058c0db895d06520cf451b83ef30120082008c01116a60f5c83190ab08be016a007c00b01aa001c03c81f10b52004c019800515721f1c20e8139131a1e5c3be88eb02a20f6c55b8831003233ec9a980670cfa003c0084007a4fa00ec41d8013006600144c6801f155200940f883db007e064c06a806b2712118c55b80071392019c03185be804b16f493e92c106be0094035401fa4fa00ec0098033000a1dfc1e1801f03e216f49608ab706be27f4035800b01a9007e93e803b07861dfc00980331076001401f819301aa01ac628803906622ada009c005002620cc41d802e8027001400f801315521dfc3c0802f805e00ea009c035003e0014020801315721df401d80850019010601a80050086007c3be8080806b007c0028067006a2ae43be803b00fa007c002803515721df401d8781155201041868af8808307c402983cd106100d600f800524fa00ec3bf8aa9275a2adc92388bc803f001400f807300822aa401a806719f62ae493e93ad010500d600280350087004c55c4035800a0104554845300e600d401d8043010b0014005996924c203540f888310236040c0f5804597ea3eba01ac00500822aa4039801f008a002ccb480d503e23b0c0868034808b114c021c06b085242aa020c073003e00140218013157201140f885bd00fa00ec95e80410bf1010e021883100e6007c002806719f62ae493e803f00763b0c06a404380e6007c002804303e202140338cfb157249f401f803b01aa44dc8bb873b317a2ada042c04303e201cc00f8005131a011455c927d072a020e01f803b0a662ada022c2a5024e064c035800b08b203542d484231d0617c4039801f000a54a466b8497008a25fa021c08100e6007c95e804280e700140398aa907820f0c0f8808180fa00ea039c08100e620c41e683cf079607c401d8011026a633403d806680e70204029813500f6019c0398601007501ee03c85bd000a2ae403e803b003a17e443f8547219a008a029c1f107b600ec930800c803f00144ac9263003e020455c911500f6019c035996903e20f041eb83cd00a50206002927d00760f0c1e783db155220c42b981f080f7007c4ac9263000a4454214806727862adc039923d007501ce00283c3079e0f64029caa9006b20c4b728010803f259447a800500e6004c55c801f0852108c029401f92b2498c0028ea510165fe45584013800a263493e8035003e004a039c00500ce018c23c841f084a014e554924700d501162c5803da6d6008c95e84ab00760c7455840358fb229ac516401d801a004433e807a803719cc33d92550045005603c807d00270d7c035400b801600cc009800103e201f40124013801600cc002915f007620ec9e48ab900f210743e395cd03e225fc2d783db124e186ca42955d0045002e0b78005131a006c22c996903e200d455c800b0fa62adc0098a61065200740ca400b800a263400d8035157204e4cb4845902de16c4ca18a2d007a28f400980152a8210f453182d50015004e2d88005156e0a9c0094035b2d216c43ec801f02ce28b200dc16f0b6200144c68559006a1f6400d927d263611743ea85e71a3a4cdc945849b243a154478186f90a020ddc6db849d26d100d6021807903e2019c0028ab9084e13340318d830076457c55b89e9130224544a680450a8e00d2022c005131a457c55b87c102723aec39186bb008a2ac434993b9333a2aa2022c76102de16c42ac90a30cd254c40618628807f16c401f927d000a062454f400180020f6c01d927d00020f6c01d83cd10621d940a19687092a00340028ab9083a00041ed803b07822aa43c483cd10621d941eb80110d1e008c2d685b51202) (q (ReplayFast.packedGroup 2 0x1bc03484570016000c530804f06520d1c33e83d32f923fd44ad80d5118e44fc34f400b800a0004036927d00760024028802700aa00b4003804b031e07c403797c325ea1d1c005804f00b619f4030906f114a41d2005c00100da001c015802d24fa00ec0048051004e0154025818f03e201bc034800508ae) (ReplayFast.packedGroup 1 0x201b40138055005a49f401d8005070e00240288077000e012c0c7874703e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39955 : (runProg 6 (evenMask 217) (s39955,get4 s39955 0) p39955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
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
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h72 h78 h92 h94 h102 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3210 u94 94) u110 110),(R (R Z7503 u30 30) u94 94),(R u1 Z3 1)⟩,⟨Z993,(R Z4146 u78 78),Z993,Z993⟩,⟨Z1506,Z5009,Z1506,Z1506⟩,⟨(R u49 Z2492 49),Z5772,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z176,Z3439,Z7674,Z176⟩,⟨(R Z1117 u30 30),(R (R (R Z4733 u8 8) u72 72) u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5141 u78 78),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨Z2648,(R Z6558 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z472,Z3641,(R (R Z7793 u30 30) u94 94),Z472⟩,⟨Z1200,(R (R Z4812 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5270,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2844 56),(R (R Z6908 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z761,Z3884,Z761,Z761⟩,⟨(R Z1357 u92 92),(R Z4914 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2213 43),Z5511,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),(R (R Z7193 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3261 u111 111),(R (R Z7537 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z1009,Z4232,Z1009,Z1009⟩,⟨Z1578,Z5046,Z1578,Z1578⟩,⟨(R u113 Z2516 113),(R Z5990 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3498,(R (R Z7701 u30 30) u94 94),(R u1 Z213 1)⟩,⟨(R Z1146 u94 94),(R (R (R Z4752 u8 8) u72 72) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1772,Z5194,Z1772,Z1772⟩,⟨(R u49 Z2694 49),Z6678,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3715,Z7844,(R Z511 u78 78)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4832 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R u102 Z1994 102) u110 110),Z5328,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u56 Z2862 56),(R (R Z6973 u30 30) u94 94),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3992 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1397,Z4936,Z1397,Z1397⟩,⟨(R (R u107 Z2241 107) u111 111),Z5584,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3073,(R Z7256 u92 92),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u112 Z3296 112),Z7586,(R u65 Z63 65)⟩,⟨(R Z1041 u92 92),Z4418,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1600,(R Z5077 u78 78),Z1600,Z1600⟩,⟨(R u113 Z2549 113),Z6178,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3555,(R Z7746 u92 92),(R (R Z273 u8 8) u38 38)⟩,⟨Z1164,(R (R Z4771 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1841,Z5221,Z1841,Z1841⟩,⟨(R u56 Z2749 56),Z6793,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z559,Z3799,Z559,Z559⟩,⟨Z1286,(R (R Z4856 u8 8) u72 72),Z1286,Z1286⟩,⟨(R Z2046 u111 111),Z5373,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2952,Z7016,Z2952,Z2952⟩⟩,⟨⟨Z926,(R (R Z4016 u8 8) u72 72),Z926,Z926⟩,⟨Z1419,Z4963,Z1419,Z1419⟩,⟨(R u107 Z2277 107),Z5615,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3108 45),(R Z7401 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R (R Z7634 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z1089,Z4562,Z1089,Z1089⟩,⟨Z1616,(R Z5114 u78 78),Z1616,Z1616⟩,⟨(R u113 Z2603 113),Z6358,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3591,(R (R Z7774 u30 30) u94 94),(R Z347 u72 72)⟩,⟨Z1183,(R (R Z4790 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1876,Z5246,Z1876,Z1876⟩,⟨Z2807,(R Z6845 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3862,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1321,(R (R Z4887 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2155,Z5443,Z2155,Z2155⟩,⟨Z2986,(R (R (R Z7128 u30 30) u92 92) u94 94),Z2986,Z2986⟩⟩,⟨⟨Z967,Z4066,Z967,Z967⟩,⟨Z1435,Z4984,Z1435,Z1435⟩,⟨(R u109 Z2325 109),Z5691,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z7448 u92 92),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3235,(R (R (R Z7522 u30 30) u92 92) u94 94),(R u1 Z9 1)⟩,⟨Z997,(R Z4166 u78 78),Z997,Z997⟩,⟨(R Z1513 u94 94),Z5014,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2502 49),Z5778,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z183,Z3458,Z7680,Z183⟩,⟨Z1125,(R (R Z4737 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5148 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2664,(R (R Z6578 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z488,Z3658,Z7801,Z488⟩,⟨Z1206,(R (R Z4816 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u102 Z1972 102),Z5276,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2848 56),Z6942,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z3975 u8 8) u72 72),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1362,(R Z4920 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2224 43),Z5529,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3035 107),(R Z7217 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3265,Z7552,(R u65 Z34 65)⟩,⟨Z1021,Z4251,Z1021,Z1021⟩,⟨Z1582,(R Z5057 u78 78),Z1582,Z1582⟩,⟨(R u113 Z2520 113),Z6018,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z7709,(R u65 Z227 65)⟩,⟨Z1150,(R (R (R Z4756 u8 8) u72 72) u78 78),Z1150,Z1150⟩,⟨Z1784,Z5205,Z1784,Z1784⟩,⟨(R u113 Z2712 113),Z6694,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3722,Z7849,(R u43 Z528 43)⟩,⟨Z1254,(R (R Z4838 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2017,Z5340,Z2017,Z2017⟩,⟨(R u49 Z2902 49),(R Z6996 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z883,(R (R Z4000 u8 8) u72 72),Z883,Z883⟩,⟨Z1404,Z4941,Z1404,Z1404⟩,⟨(R u43 Z2246 43),Z5589,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3077,(R (R Z7261 u30 30) u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3303,(R (R Z7597 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z1063,Z4476,Z1063,Z1063⟩,⟨Z1604,(R Z5085 u78 78),Z1604,Z1604⟩,⟨(R u113 Z2553 113),(R (R Z6198 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3566,(R Z7755 u92 92),Z300⟩,⟨Z1168,(R (R Z4775 u8 8) u72 72),Z1168,Z1168⟩,⟨Z1856,Z5225,Z1856,Z1856⟩,⟨(R u102 Z2770 102),Z6801,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u16 Z576 16),Z3826,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1301,(R (R Z4861 u8 8) u72 72),Z1301,Z1301⟩,⟨(R u56 Z2055 56),Z5388,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2960,(R (R Z7044 u30 30) u94 94),Z2960,Z2960⟩⟩,⟨⟨Z931,(R (R Z4038 u8 8) u72 72),Z931,Z931⟩,⟨Z1423,Z4967,Z1423,Z1423⟩,⟨(R u45 Z2299 45),Z5636,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3124 45),Z7407,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,(R Z7649 u92 92),(R u65 Z127 65)⟩,⟨Z1094,Z4582,Z1094,Z1094⟩,⟨Z1621,(R Z5118 u78 78),Z1621,Z1621⟩,⟨(R u113 Z2613 113),Z6390,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3596,(R (R Z7780 u30 30) u94 94),(R Z351 u72 72)⟩,⟨Z1187,(R (R Z4797 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1881,Z5251,Z1881,Z1881⟩,⟨Z2830,(R (R Z6851 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u45 Z634 45),Z3868,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1328 u30 30),(R (R Z4893 u8 8) u72 72),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2178,Z5453,Z2178,Z2178⟩,⟨Z2990,(R (R Z7138 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z979,Z4080,Z979,Z979⟩,⟨Z1439,Z4991,Z1439,Z1439⟩,⟨(R u45 Z2335 45),Z5714,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u30 30),(R (R Z7456 u30 30) u94 94),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3239,(R Z7527 u92 92),(R u65 Z21 65)⟩,⟨Z1001,(R Z4184 u78 78),Z1001,Z1001⟩,⟨(R Z1517 u94 94),Z5020,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2508 113),Z5799,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3472,Z7685,(R Z190 u72 72)⟩,⟨Z1133,(R (R Z4741 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5156 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2675 u120 120),(R (R Z6594 u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z500,Z3682,Z7816,Z500⟩,⟨(R u56 Z1216 56),(R (R Z4823 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z1979 102),Z5297,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u56 Z2852 56),Z6959,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1372,Z4925,Z1372,Z1372⟩,⟨(R u107 Z2229 107),Z5539,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),Z7236,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3271,Z7564,(R u1 Z39 1)⟩,⟨Z1028,Z4326,Z1028,Z1028⟩,⟨Z1586,(R Z5061 u78 78),Z1586,Z1586⟩,⟨(R u49 Z2525 49),(R (R Z6066 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R (R (R Z7736 u30 30) u92 92) u94 94),(R u65 Z237 65)⟩,⟨Z1154,(R (R (R Z4761 u8 8) u72 72) u78 78),Z1154,Z1154⟩,⟨(R u107 Z1818 107),Z5209,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),(R Z6754 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3739,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1267,(R (R Z4843 u8 8) u72 72),Z1267,Z1267⟩,⟨Z2026,Z5349,Z2026,Z2026⟩,⟨(R u113 Z2928 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z906,(R (R Z4006 u8 8) u72 72),Z906,Z906⟩,⟨(R Z1410 u92 92),Z4949,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5597,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3083,Z7270,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R (R Z7601 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z1070,Z4508,Z1070,Z1070⟩,⟨Z1608,(R Z5099 u78 78),Z1608,Z1608⟩,⟨(R u113 Z2557 113),Z6218,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3574,(R Z7762 u92 92),(R Z323 u8 8)⟩,⟨Z1175,(R (R Z4782 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1861,Z5233,Z1861,Z1861⟩,⟨(R u102 Z2780 102),(R (R Z6820 u30 30) u94 94),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z589,Z3831,Z589,Z589⟩,⟨Z1306,(R (R Z4867 u8 8) u72 72),Z1306,Z1306⟩,⟨(R u112 (R u102 Z2086 102) 112),Z5405,(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨Z2965,(R (R Z7086 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z936,(R (R Z4042 u8 8) u72 72),Z936,Z936⟩,⟨Z1427,Z4973,Z1427,Z1427⟩,⟨(R u45 Z2307 45),Z5660,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3139 109),Z7419,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z141,Z3375,(R (R Z7656 u30 30) u94 94),Z141⟩,⟨Z1099,Z4600,Z1099,Z1099⟩,⟨Z1625,(R Z5125 u78 78),Z1625,Z1625⟩,⟨Z2626,Z6482,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z437 65),Z3616,(R (R Z7784 u30 30) u94 94),(R u65 Z437 65)⟩,⟨Z1191,(R (R Z4801 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1885,Z5258,Z1885,Z1885⟩,⟨(R Z2834 u120 120),(R (R Z6855 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z3876,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1333 u30 30),(R Z4904 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2201,Z5478,Z2201,Z2201⟩,⟨Z2994,(R (R Z7143 u30 30) u94 94),Z2994,Z2994⟩⟩,⟨⟨Z984,Z4100,Z984,Z984⟩,⟨(R Z1488 u30 30),Z4996,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5723,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3185,(R (R Z7460 u30 30) u94 94),Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3252,(R (R Z7533 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z1005,Z4206,Z1005,Z1005⟩,⟨Z1574,Z5036,Z1574,Z1574⟩,⟨(R u113 Z2512 113),Z5962,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R Z7693 u92 92),(R u1 Z195 1)⟩,⟨(R Z1142 u94 94),(R (R Z4748 u8 8) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1756 u38 38),(R Z5180 u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2680 u120 120),Z6618,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3707,Z7833,(R Z507 u78 78)⟩,⟨Z1229,(R (R Z4827 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u102 Z1988 102),Z5311,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u56 Z2857 56),Z6964,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z3984 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1383,Z4930,Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z5549,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3063,Z7247,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z3279 56),Z7574,(R u1 Z43 1)⟩,⟨(R Z1037 u92 92),Z4374,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1590,(R Z5070 u78 78),Z1590,Z1590⟩,⟨(R u49 Z2529 49),(R (R Z6134 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3540,(R (R (R Z7740 u30 30) u92 92) u94 94),(R Z268 u8 8)⟩,⟨Z1159,(R (R (R Z4767 u8 8) u72 72) u78 78),Z1159,Z1159⟩,⟨(R u107 Z1830 107),Z5215,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2731,Z6779,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z554 107),Z3769,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1279,(R (R Z4849 u8 8) u72 72),Z1279,Z1279⟩,⟨Z2035,Z5360,Z2035,Z2035⟩,⟨Z2942,(R (R Z7008 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z921,(R (R Z4011 u8 8) u72 72),Z921,Z921⟩,⟨Z1415,Z4954,Z1415,Z1415⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5607,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R Z3102 u92 92),Z7288,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,Z7610,(R u1 Z91 1)⟩,⟨Z1077,Z4548,Z1077,Z1077⟩,⟨Z1612,(R Z5104 u78 78),Z1612,Z1612⟩,⟨(R u49 Z2576 49),Z6330,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3582,(R (R Z7770 u30 30) u94 94),Z343⟩,⟨Z1179,(R (R Z4786 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1869,Z5237,Z1869,Z1869⟩,⟨(R u56 Z2793 56),(R Z6840 u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z613 u80 80),Z3858,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1311,(R (R Z4874 u8 8) u72 72),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5431,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2979,(R (R Z7109 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z958,(R (R Z4046 u8 8) u72 72),Z958,Z958⟩,⟨Z1431,Z4979,Z1431,Z1431⟩,⟨(R u45 Z2312 45),Z5670,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),Z7430,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z165,Z3415,Z7664,Z165⟩,⟨Z1107,Z4688,Z1107,Z1107⟩,⟨(R Z1647 u30 30),(R Z5135 u78 78),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u56 Z2639 56),(R Z6538 u92 92),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3632,(R (R Z7789 u30 30) u94 94),(R u65 Z449 65)⟩,⟨Z1196,(R (R Z4806 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1889,Z5265,Z1889,Z1889⟩,⟨(R Z2838 u120 120),Z6882,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z696 u30 30),Z3880,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1353,(R Z4909 u78 78),Z1353,Z1353⟩,⟨Z2205,Z5506,Z2205,Z2205⟩,⟨Z2998,Z7165,Z2998,Z2998⟩⟩,⟨⟨Z989,Z4120,Z989,Z989⟩,⟨Z1492,Z5002,Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z5751,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨(R Z3205 u110 110),Z7485,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,Z7507,(R u1 Z4 1)⟩,⟨Z994,(R Z4148 u78 78),Z994,Z994⟩,⟨Z1507,Z5010,Z1507,Z1507⟩,⟨(R u49 Z2493 49),Z5773,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z177,Z3451,Z7675,Z177⟩,⟨(R Z1119 u30 30),(R (R Z4734 u8 8) u72 72),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5145 u78 78),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2652,(R (R Z6569 u30 30) u94 94),Z2652,Z2652⟩⟩,⟨⟨Z475,Z3652,(R (R Z7795 u30 30) u94 94),Z475⟩,⟨Z1201,(R (R Z4813 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5271,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u56 Z2845 56),Z6933,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z764,Z3885,Z764,Z764⟩,⟨(R Z1358 u94 94),(R Z4915 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2214 43),Z5519,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3028 107),Z7201,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3262 u111 111),(R (R Z7538 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z1016,Z4244,Z1016,Z1016⟩,⟨Z1579,Z5054,Z1579,Z1579⟩,⟨(R u113 Z2517 113),(R (R Z5994 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,(R (R Z7702 u30 30) u94 94),(R u65 Z221 65)⟩,⟨(R Z1147 u94 94),(R (R (R Z4753 u8 8) u72 72) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u102 Z1774 102),Z5197,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2699 49),Z6682,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z512,Z3716,Z7846,Z512⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4835 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R u102 Z1995 102) u110 110),Z5329,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u56 Z2864 56),Z6978,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z3995 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1398,Z4938,Z1398,Z1398⟩,⟨Z2242,Z5585,Z2242,Z2242⟩,⟨Z3074,(R (R Z7257 u30 30) u94 94),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3297,(R (R (R Z7588 u30 30) u92 92) u94 94),(R u65 Z64 65)⟩,⟨Z1042,Z4428,Z1042,Z1042⟩,⟨Z1601,(R Z5078 u78 78),Z1601,Z1601⟩,⟨(R u113 Z2550 113),Z6186,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3557,(R Z7748 u92 92),(R u102 Z283 102)⟩,⟨Z1165,(R (R Z4772 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1847,Z5222,Z1847,Z1847⟩,⟨(R Z2759 u38 38),Z6794,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z565,Z3810,Z565,Z565⟩,⟨Z1287,(R (R Z4857 u8 8) u72 72),Z1287,Z1287⟩,⟨(R Z2047 u111 111),Z5379,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2953,Z7019,Z2953,Z2953⟩⟩,⟨⟨Z927,(R (R Z4024 u8 8) u72 72),Z927,Z927⟩,⟨Z1420,Z4964,Z1420,Z1420⟩,⟨(R u107 Z2278 107),Z5616,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3113 45),(R (R Z7402 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R (R (R Z7643 u30 30) u92 92) u94 94),(R u65 Z118 65)⟩,⟨Z1090,Z4568,Z1090,Z1090⟩,⟨Z1617,(R Z5115 u78 78),Z1617,Z1617⟩,⟨(R u113 Z2604 113),(R Z6362 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3593,(R (R Z7775 u30 30) u94 94),(R Z348 u72 72)⟩,⟨Z1184,(R (R Z4792 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1877,Z5247,Z1877,Z1877⟩,⟨Z2827,(R Z6847 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,⟨Z1322,(R (R Z4888 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2175,Z5447,Z2175,Z2175⟩,⟨Z2987,(R Z7132 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z968,Z4070,Z968,Z968⟩,⟨Z1436,Z4988,Z1436,Z1436⟩,⟨(R u109 Z2326 109),Z5705,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3169,(R Z7452 u92 92),Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3236,(R Z7523 u92 92),(R u1 Z18 1)⟩,⟨Z998,(R Z4168 u78 78),Z998,Z998⟩,⟨(R Z1514 u94 94),Z5015,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2505 49),Z5786,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,Z3460,Z7681,Z187⟩,⟨Z1127,(R (R Z4738 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5150 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2669,(R (R Z6582 u30 30) u94 94),Z2669,Z2669⟩⟩,⟨⟨Z489,Z3665,Z7806,Z489⟩,⟨(R u56 Z1208 56),(R (R Z4817 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u102 Z1973 102),Z5282,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u56 Z2849 56),Z6946,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z3976 u8 8) u72 72),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1363,Z4922,Z1363,Z1363⟩,⟨(R u43 Z2225 43),Z5530,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),(R (R Z7218 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z3266 56),Z7553,Z35⟩,⟨Z1022,Z4270,Z1022,Z1022⟩,⟨Z1583,(R Z5058 u78 78),Z1583,Z1583⟩,⟨(R u113 Z2521 113),Z6046,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3506,(R (R (R Z7733 u30 30) u92 92) u94 94),(R u65 Z231 65)⟩,⟨Z1151,(R (R (R Z4757 u8 8) u72 72) u78 78),Z1151,Z1151⟩,⟨(R u43 Z1789 43),Z5206,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2713 113),Z6702,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3733,Z7851,(R u43 Z531 43)⟩,⟨Z1255,(R (R Z4839 u8 8) u72 72),Z1255,Z1255⟩,⟨Z2018,Z5341,Z2018,Z2018⟩,⟨Z2916,(R (R Z7001 u30 30) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z894,(R (R Z4002 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1407 u92 92),Z4943,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2250 43),Z5591,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3078,(R (R Z7262 u30 30) u94 94),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u112 Z3306 112),(R (R Z7598 u30 30) u94 94),(R u65 Z68 65)⟩,⟨Z1064,Z4480,Z1064,Z1064⟩,⟨Z1605,(R Z5086 u78 78),Z1605,Z1605⟩,⟨(R u113 Z2554 113),Z6202,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z318,Z3569,(R Z7759 u92 92),Z318⟩,⟨Z1172,(R (R Z4777 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1858,Z5226,Z1858,Z1858⟩,⟨(R u102 Z2777 102),(R Z6808 u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u16 Z577 16),Z3827,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1302,(R (R Z4862 u8 8) u72 72),Z1302,Z1302⟩,⟨(R u102 Z2076 102),Z5389,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2962,(R (R Z7073 u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨Z932,(R (R Z4039 u8 8) u72 72),Z932,Z932⟩,⟨Z1424,Z4968,Z1424,Z1424⟩,⟨(R u45 Z2300 45),Z5650,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3125 45),Z7410,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R (R Z7652 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1095,Z4584,Z1095,Z1095⟩,⟨Z1622,(R Z5120 u78 78),Z1622,Z1622⟩,⟨(R u113 Z2614 113),(R (R Z6414 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3613,(R (R Z7781 u30 30) u94 94),Z406⟩,⟨Z1188,(R (R Z4798 u8 8) u72 72),Z1188,Z1188⟩,⟨Z1882,Z5255,Z1882,Z1882⟩,⟨Z2831,(R (R Z6852 u30 30) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u109 Z657 109),Z3873,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1329 u30 30),(R (R Z4901 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2179,Z5458,Z2179,Z2179⟩,⟨Z2991,(R (R Z7140 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z980,Z4084,Z980,Z980⟩,⟨Z1466,Z4992,Z1466,Z1466⟩,⟨(R u45 Z2336 45),Z5715,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3182 u30 30),(R (R Z7457 u30 30) u94 94),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3241,(R Z7530 u92 92),(R u65 Z22 65)⟩,⟨Z1002,(R Z4186 u78 78),Z1002,Z1002⟩,⟨Z1518,Z5023,Z1518,Z1518⟩,⟨(R u113 Z2509 113),Z5814,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3473,Z7686,(R Z192 u72 72)⟩,⟨Z1134,(R (R Z4742 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2676 u120 120),(R (R Z6598 u30 30) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z501,Z3683,Z7817,Z501⟩,⟨(R u56 Z1219 56),(R (R Z4824 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u102 Z1981 102),Z5300,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u56 Z2853 56),(R Z6961 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z3981 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1374,Z4926,Z1374,Z1374⟩,⟨(R u107 Z2230 107),Z5541,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),(R Z7238 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u56 Z3273 56),Z7565,(R u1 Z40 1)⟩,⟨Z1031,Z4328,Z1031,Z1031⟩,⟨Z1587,(R Z5062 u78 78),Z1587,Z1587⟩,⟨(R u49 Z2526 49),Z6082,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3524,(R (R (R Z7737 u30 30) u92 92) u94 94),(R u65 Z239 65)⟩,⟨Z1155,(R (R (R Z4762 u8 8) u72 72) u78 78),Z1155,Z1155⟩,⟨(R u107 Z1819 107),Z5210,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),(R (R Z6755 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3756,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1275,(R (R Z4846 u8 8) u72 72),Z1275,Z1275⟩,⟨Z2028,Z5350,Z2028,Z2028⟩,⟨(R u113 Z2930 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z907,(R (R Z4007 u8 8) u72 72),Z907,Z907⟩,⟨(R Z1411 u92 92),Z4951,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2270 107),Z5598,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3089,Z7277,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z87,Z3319,(R (R Z7602 u30 30) u94 94),Z87⟩,⟨Z1071,Z4512,Z1071,Z1071⟩,⟨Z1609,(R Z5100 u78 78),Z1609,Z1609⟩,⟨(R u113 Z2558 113),Z6306,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3575,(R Z7767 u92 92),Z340⟩,⟨Z1176,(R (R Z4783 u8 8) u72 72),Z1176,Z1176⟩,⟨Z1862,Z5234,Z1862,Z1862⟩,⟨(R Z2782 u120 120),Z6824,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z593,Z3833,Z593,Z593⟩,⟨Z1307,(R (R Z4869 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5415,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2970,Z7091,Z2970,Z2970⟩⟩,⟨⟨Z941,(R (R Z4043 u8 8) u72 72),Z941,Z941⟩,⟨Z1428,Z4976,Z1428,Z1428⟩,⟨(R u45 Z2309 45),Z5661,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3141 109),(R Z7424 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z161,Z3378,(R (R Z7657 u30 30) u94 94),Z161⟩,⟨Z1101,Z4616,Z1101,Z1101⟩,⟨(R u16 Z1631 16),(R Z5126 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2628,(R (R Z6498 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3617,(R (R Z7785 u30 30) u94 94),(R u65 Z440 65)⟩,⟨Z1192,(R (R Z4802 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1886,Z5259,Z1886,Z1886⟩,⟨(R Z2835 u120 120),Z6869,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 Z664 109),Z3877,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1341,(R Z4905 u78 78),Z1341,Z1341⟩,⟨(R Z2202 u110 110),Z5493,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2995,(R (R Z7144 u30 30) u94 94),Z2995,Z2995⟩⟩,⟨⟨Z985,Z4112,Z985,Z985⟩,⟨(R Z1489 u30 30),Z4999,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5736,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3186,Z7473,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3255,(R (R Z7534 u30 30) u94 94),(R u65 Z26 65)⟩,⟨Z1006,Z4208,Z1006,Z1006⟩,⟨Z1575,Z5040,Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z5974,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3493,(R Z7696 u92 92),(R u1 Z200 1)⟩,⟨(R Z1143 u94 94),(R (R Z4749 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u102 Z1768 102),(R Z5190 u78 78),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2681,Z6638,Z2681,Z2681⟩⟩,⟨⟨(R Z508 u78 78),Z3708,Z7834,(R Z508 u78 78)⟩,⟨Z1232,(R (R Z4828 u8 8) u72 72),Z1232,Z1232⟩,⟨(R (R u102 Z1990 102) u110 110),Z5312,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u56 Z2858 56),Z6966,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3986 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1384,Z4931,Z1384,Z1384⟩,⟨(R u107 Z2238 107),Z5550,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3065,(R (R (R Z7248 u30 30) u92 92) u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z3282 56),(R Z7578 u92 92),(R u1 Z44 1)⟩,⟨Z1038,Z4375,Z1038,Z1038⟩,⟨Z1591,(R Z5072 u78 78),Z1591,Z1591⟩,⟨(R u49 Z2530 49),Z6138,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3545,(R Z7743 u92 92),(R (R Z269 u8 8) u38 38)⟩,⟨Z1160,(R (R Z4768 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1833,Z5216,Z1833,Z1833⟩,⟨Z2734,Z6781,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z556 107),Z3773,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1281,(R (R Z4850 u8 8) u72 72),Z1281,Z1281⟩,⟨Z2041,Z5361,Z2041,Z2041⟩,⟨Z2946,Z7010,Z2946,Z2946⟩⟩,⟨⟨Z922,(R (R Z4012 u8 8) u72 72),Z922,Z922⟩,⟨Z1416,Z4955,Z1416,Z1416⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5608,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R Z3103 u92 92),Z7291,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,Z7624,(R u1 Z100 1)⟩,⟨Z1082,Z4550,Z1082,Z1082⟩,⟨Z1613,(R Z5108 u78 78),Z1613,Z1613⟩,⟨(R u49 Z2579 49),Z6334,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z344,Z3585,(R (R Z7771 u30 30) u94 94),Z344⟩,⟨Z1180,(R (R Z4787 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1870,Z5241,Z1870,Z1870⟩,⟨(R u56 Z2795 56),(R Z6842 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3859,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1315,(R (R Z4875 u8 8) u72 72),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5432,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2982,Z7113,Z2982,Z2982⟩⟩,⟨⟨Z959,(R (R Z4047 u8 8) u72 72),Z959,Z959⟩,⟨Z1432,Z4980,Z1432,Z1432⟩,⟨(R u109 Z2322 109),Z5671,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3150 109),(R (R Z7435 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3417,Z7665,(R Z166 u8 8)⟩,⟨Z1108,Z4692,Z1108,Z1108⟩,⟨Z1660,(R Z5136 u78 78),Z1660,Z1660⟩,⟨(R u56 Z2645 56),(R Z6550 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z455,Z3633,(R (R Z7790 u30 30) u94 94),Z455⟩,⟨Z1197,(R (R Z4807 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1890,Z5266,Z1890,Z1890⟩,⟨(R u56 Z2841 56),Z6887,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z724,Z3881,Z724,Z724⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4910 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2206 u110 110),Z5507,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2999,Z7167,Z2999,Z2999⟩⟩,⟨⟨Z990,(R Z4124 u78 78),Z990,Z990⟩,⟨Z1503,Z5003,Z1503,Z1503⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z5758,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7490,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3232,Z7508,(R u1 Z5 1)⟩,⟨Z995,(R Z4152 u78 78),Z995,Z995⟩,⟨Z1509,Z5011,Z1509,Z1509⟩,⟨(R u49 Z2495 49),Z5776,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3452,Z7678,Z181⟩,⟨Z1122,(R (R Z4735 u8 8) u72 72),Z1122,Z1122⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5146 u78 78),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨Z2662,(R (R Z6570 u30 30) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z478,Z3654,(R (R Z7796 u30 30) u94 94),Z478⟩,⟨Z1203,(R (R Z4814 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u109 Z1931 109),Z5274,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2846 56),Z6934,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3886,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4918 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),Z5521,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3031 107),(R (R Z7206 u30 30) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3263 u111 111),Z7543,(R u65 Z31 65)⟩,⟨Z1018,Z4248,Z1018,Z1018⟩,⟨Z1580,Z5055,Z1580,Z1580⟩,⟨(R u113 Z2518 113),Z5998,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3501,(R (R Z7703 u30 30) u94 94),(R u65 Z225 65)⟩,⟨Z1148,(R (R (R Z4754 u8 8) u72 72) u78 78),Z1148,Z1148⟩,⟨(R u102 Z1775 102),Z5198,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2700 49),Z6685,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3718,Z7847,(R u43 Z519 43)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4836 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2006,Z5333,Z2006,Z2006⟩,⟨(R u56 Z2865 56),(R (R Z6983 u30 30) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3996 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1399,Z4939,Z1399,Z1399⟩,⟨(R u43 Z2244 43),Z5586,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3075,(R (R Z7258 u30 30) u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u112 Z3300 112),(R Z7592 u92 92),(R u65 Z65 65)⟩,⟨Z1044,Z4470,Z1044,Z1044⟩,⟨Z1602,(R Z5079 u78 78),Z1602,Z1602⟩,⟨(R u113 Z2551 113),Z6190,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3560,(R Z7753 u92 92),(R u102 Z292 102)⟩,⟨Z1166,(R (R Z4773 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1849,Z5223,Z1849,Z1849⟩,⟨(R u102 Z2768 102),(R Z6796 u92 92),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u16 Z570 16),Z3813,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1292,(R (R Z4858 u8 8) u72 72),Z1292,Z1292⟩,⟨(R Z2048 u111 111),Z5383,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2958,Z7020,Z2958,Z2958⟩⟩,⟨⟨Z929,(R (R Z4026 u8 8) u72 72),Z929,Z929⟩,⟨Z1421,Z4965,Z1421,Z1421⟩,⟨(R u45 Z2297 45),Z5622,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 Z3115 45),Z7405,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R Z7647 u92 92),(R u65 Z125 65)⟩,⟨Z1091,Z4578,Z1091,Z1091⟩,⟨Z1618,(R Z5116 u78 78),Z1618,Z1618⟩,⟨(R u113 Z2605 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3594,(R (R Z7777 u30 30) u94 94),(R Z349 u72 72)⟩,⟨Z1185,(R (R Z4793 u8 8) u72 72),Z1185,Z1185⟩,⟨Z1879,Z5248,Z1879,Z1879⟩,⟨Z2828,(R (R Z6848 u30 30) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u45 Z622 45),Z3864,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1323,(R (R Z4891 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2176,Z5448,Z2176,Z2176⟩,⟨Z2988,(R Z7135 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z970,Z4074,Z970,Z970⟩,⟨Z1437,Z4989,Z1437,Z1437⟩,⟨(R u109 Z2327 109),Z5706,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3179,(R (R Z7453 u30 30) u94 94),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,(R Z7525 u92 92),(R u65 Z19 65)⟩,⟨Z999,(R Z4178 u78 78),Z999,Z999⟩,⟨(R Z1515 u94 94),Z5018,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2506 113),Z5787,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3464,Z7682,(R Z188 u72 72)⟩,⟨Z1128,(R (R Z4739 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5151 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2670,(R (R Z6586 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z495,Z3668,Z7810,Z495⟩,⟨(R u56 Z1210 56),(R (R Z4819 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z1975 102),Z5283,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2850 56),(R (R Z6950 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z776 u111 111),(R (R (R Z3978 u8 8) u72 72) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1365,Z4923,Z1365,Z1365⟩,⟨(R u107 Z2226 107),Z5532,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),Z7225,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3268,Z7555,(R u1 Z36 1)⟩,⟨Z1025,Z4318,Z1025,Z1025⟩,⟨Z1584,(R Z5059 u78 78),Z1584,Z1584⟩,⟨Z2522,Z6058,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3517,(R (R (R Z7734 u30 30) u92 92) u94 94),(R u65 Z232 65)⟩,⟨Z1152,(R (R (R Z4758 u8 8) u72 72) u78 78),Z1152,Z1152⟩,⟨(R u43 Z1792 43),Z5207,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2714 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3735,Z7852,(R u43 Z532 43)⟩,⟨Z1257,(R (R Z4840 u8 8) u72 72),Z1257,Z1257⟩,⟨Z2020,Z5342,Z2020,Z2020⟩,⟨(R u113 Z2921 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z904,(R (R Z4003 u8 8) u72 72),Z904,Z904⟩,⟨(R Z1408 u92 92),Z4945,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),Z5595,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3079,(R (R Z7263 u30 30) u94 94),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u112 Z3309 112),(R (R Z7599 u30 30) u94 94),(R u65 Z69 65)⟩,⟨Z1065,Z4490,Z1065,Z1065⟩,⟨Z1606,(R Z5087 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6206,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z320,Z3570,(R Z7760 u92 92),Z320⟩,⟨Z1173,(R (R Z4778 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1859,Z5228,Z1859,Z1859⟩,⟨Z2778,(R (R Z6809 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z579,Z3829,Z579,Z579⟩,⟨Z1304,(R (R Z4865 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u112 (R u102 Z2077 102) 112),Z5400,(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨Z2963,Z7079,Z2963,Z2963⟩⟩,⟨⟨Z933,(R (R Z4040 u8 8) u72 72),Z933,Z933⟩,⟨Z1425,Z4969,Z1425,Z1425⟩,⟨(R u45 Z2301 45),Z5651,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3134 109),Z7411,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,(R (R Z7653 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z1096,Z4586,Z1096,Z1096⟩,⟨Z1623,(R Z5121 u78 78),Z1623,Z1623⟩,⟨(R u113 Z2616 113),(R Z6454 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3614,(R (R Z7782 u30 30) u94 94),(R u1 Z414 1)⟩,⟨Z1189,(R (R Z4799 u8 8) u72 72),Z1189,Z1189⟩,⟨Z1883,Z5256,Z1883,Z1883⟩,⟨Z2832,(R (R Z6853 u30 30) u94 94),Z2832,Z2832⟩⟩,⟨⟨(R u109 Z659 109),Z3874,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1330 u30 30),(R (R Z4902 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2180,Z5461,Z2180,Z2180⟩,⟨Z2992,(R (R Z7141 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z982,Z4088,Z982,Z982⟩,⟨Z1477,Z4993,Z1477,Z1477⟩,⟨(R u45 Z2339 45),Z5716,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3183 u30 30),(R (R Z7458 u30 30) u94 94),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3242,(R (R Z7531 u30 30) u94 94),(R u65 Z23 65)⟩,⟨Z1003,(R Z4188 u78 78),Z1003,Z1003⟩,⟨Z1572,Z5026,Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z5852,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3488,(R (R (R Z7688 u30 30) u92 92) u94 94),(R Z193 u72 72)⟩,⟨Z1137,(R (R Z4744 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1731,(R Z5164 u78 78),Z1731,Z1731⟩,⟨(R Z2677 u120 120),Z6610,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z505,Z3684,Z7826,Z505⟩,⟨(R Z1222 u8 8),(R (R Z4825 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u102 Z1982 102),Z5301,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u56 Z2855 56),(R (R Z6962 u30 30) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z3982 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1381,Z4927,Z1381,Z1381⟩,⟨(R u107 Z2232 107),Z5544,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3047,(R (R Z7239 u30 30) u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z3275 56),(R Z7568 u92 92),(R u1 Z41 1)⟩,⟨Z1034,Z4358,Z1034,Z1034⟩,⟨Z1588,(R Z5064 u78 78),Z1588,Z1588⟩,⟨(R u49 Z2527 49),Z6094,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3525,(R (R (R Z7738 u30 30) u92 92) u94 94),Z244⟩,⟨Z1157,(R (R (R Z4765 u8 8) u72 72) u78 78),Z1157,Z1157⟩,⟨(R u107 Z1827 107),Z5211,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2725 113),Z6759,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3763,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1276,(R (R Z4847 u8 8) u72 72),Z1276,Z1276⟩,⟨Z2029,Z5351,Z2029,Z2029⟩,⟨(R u113 Z2934 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z908,(R (R Z4008 u8 8) u72 72),Z908,Z908⟩,⟨Z1412,Z4952,Z1412,Z1412⟩,⟨(R u107 Z2271 107),Z5601,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3100 u92 92),Z7285,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨Z88,Z3321,(R (R Z7603 u30 30) u94 94),Z88⟩,⟨Z1072,Z4516,Z1072,Z1072⟩,⟨Z1610,(R Z5102 u78 78),Z1610,Z1610⟩,⟨Z2574,(R Z6310 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z341,Z3579,(R Z7768 u92 92),Z341⟩,⟨Z1177,(R (R Z4784 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1863,Z5235,Z1863,Z1863⟩,⟨Z2787,(R (R Z6830 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z606,Z3842,Z606,Z606⟩,⟨Z1309,(R (R Z4870 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5416,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2975,(R (R Z7098 u30 30) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z954,(R (R Z4044 u8 8) u72 72),Z954,Z954⟩,⟨Z1429,Z4977,Z1429,Z1429⟩,⟨(R u45 Z2310 45),Z5662,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),(R (R Z7425 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3384,(R (R Z7658 u30 30) u94 94),(R Z162 u8 8)⟩,⟨Z1102,Z4620,Z1102,Z1102⟩,⟨(R u16 Z1633 16),(R Z5127 u78 78),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u56 Z2633 56),Z6522,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3619,(R (R Z7787 u30 30) u94 94),(R u65 Z443 65)⟩,⟨Z1193,(R (R Z4803 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1887,Z5261,Z1887,Z1887⟩,⟨(R Z2836 u120 120),Z6877,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z665 u78 78),Z3878,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1342,(R Z4907 u78 78),Z1342,Z1342⟩,⟨(R Z2203 u110 110),Z5496,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2996,Z7149,Z2996,Z2996⟩⟩,⟨⟨Z986,Z4116,Z986,Z986⟩,⟨(R Z1490 u30 30),Z5000,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u112 Z2478 112),Z5737,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3189,Z7474,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u111 111),(R (R Z7535 u30 30) u94 94),(R u65 Z27 65)⟩,⟨Z1007,Z4214,Z1007,Z1007⟩,⟨Z1576,Z5044,Z1576,Z1576⟩,⟨(R u113 Z2514 113),Z5982,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,(R (R Z7697 u30 30) u94 94),(R u1 Z206 1)⟩,⟨Z1144,(R (R Z4750 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u102 Z1770 102),(R Z5191 u78 78),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2687 49),Z6674,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z509,Z3710,Z7837,Z509⟩,⟨Z1238,(R (R Z4829 u8 8) u72 72),Z1238,Z1238⟩,⟨(R (R u102 Z1991 102) u110 110),Z5324,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u56 Z2859 56),Z6967,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3988 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1385,Z4934,Z1385,Z1385⟩,⟨(R u107 Z2239 107),Z5558,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,(R Z7253 u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u112 Z3293 112),(R (R Z7579 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R Z1039 u92 92),Z4378,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1592,(R Z5075 u78 78),Z1592,Z1592⟩,⟨(R u49 Z2531 49),Z6158,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3546,(R Z7744 u92 92),(R (R Z270 u8 8) u38 38)⟩,⟨Z1161,(R (R Z4769 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1837,Z5219,Z1837,Z1837⟩,⟨(R u56 Z2736 56),(R (R Z6784 u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u107 Z557 107),Z3774,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1283,(R (R Z4852 u8 8) u72 72),Z1283,Z1283⟩,⟨(R Z2043 u111 111),Z5362,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2949,Z7011,Z2949,Z2949⟩⟩,⟨⟨Z923,(R (R Z4014 u8 8) u72 72),Z923,Z923⟩,⟨Z1417,Z4959,Z1417,Z1417⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5611,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R Z3104 u92 92),Z7292,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,Z7625,(R u65 Z115 65)⟩,⟨Z1083,Z4552,Z1083,Z1083⟩,⟨Z1614,(R Z5112 u78 78),Z1614,Z1614⟩,⟨(R u49 Z2588 49),Z6338,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z345,Z3586,(R (R Z7772 u30 30) u94 94),Z345⟩,⟨Z1181,(R (R Z4788 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1873,Z5244,Z1873,Z1873⟩,⟨(R u56 Z2796 56),(R Z6843 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z615 u92 92),Z3860,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1316,(R (R Z4883 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5437,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2984,Z7114,Z2984,Z2984⟩⟩,⟨⟨Z960,(R (R Z4048 u8 8) u72 72),Z960,Z960⟩,⟨Z1433,Z4981,Z1433,Z1433⟩,⟨(R u109 Z2323 109),Z5677,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3151 109),Z7443,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3432,Z7666,(R Z167 u8 8)⟩,⟨Z1111,Z4724,Z1111,Z1111⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5137 u78 78),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2646 56),(R Z6551 u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z459,Z3635,(R (R Z7791 u30 30) u94 94),Z459⟩,⟨Z1198,(R (R Z4810 u8 8) u72 72),Z1198,Z1198⟩,⟨(R Z1913 u38 38),Z5267,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u56 Z2842 56),(R (R Z6892 u30 30) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z732 16),Z3882,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4911 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2210 43),Z5509,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3005 43),Z7171,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z991,(R Z4142 u78 78),Z991,Z991⟩,⟨Z1504,Z5005,Z1504,Z1504⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z5760,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7492 u30 30) u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3234,(R (R Z7513 u30 30) u94 94),(R u1 Z8 1)⟩,⟨Z996,(R Z4156 u78 78),Z996,Z996⟩,⟨Z1510,Z5012,Z1510,Z1510⟩,⟨(R u49 Z2499 49),Z5777,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z182,Z3456,Z7679,Z182⟩,⟨Z1124,(R (R Z4736 u8 8) u72 72),Z1124,Z1124⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5147 u78 78),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨Z2663,(R (R Z6574 u30 30) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z480,Z3656,Z7797,Z480⟩,⟨(R u56 Z1205 56),(R (R Z4815 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u102 Z1970 102),Z5275,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u56 Z2847 56),(R (R Z6937 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z3974 u8 8) u72 72),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1360,(R Z4919 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2223 43),Z5522,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3033 107),Z7216,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3264,Z7546,(R u65 Z32 65)⟩,⟨Z1019,Z4249,Z1019,Z1019⟩,⟨Z1581,Z5056,Z1581,Z1581⟩,⟨(R u113 Z2519 113),Z6010,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R (R Z7704 u30 30) u94 94),(R u65 Z226 65)⟩,⟨Z1149,(R (R (R Z4755 u8 8) u72 72) u78 78),Z1149,Z1149⟩,⟨Z1781,Z5199,Z1781,Z1781⟩,⟨(R u113 Z2708 113),Z6690,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3719,Z7848,(R u43 Z522 43)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4837 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2009,Z5339,Z2009,Z2009⟩,⟨(R u56 Z2866 56),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z3998 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1403,Z4940,Z1403,Z1403⟩,⟨(R u43 Z2245 43),Z5587,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3076,(R (R Z7260 u30 30) u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u112 Z3302 112),(R Z7595 u92 92),(R u65 Z66 65)⟩,⟨Z1056,Z4472,Z1056,Z1056⟩,⟨Z1603,(R Z5081 u78 78),Z1603,Z1603⟩,⟨(R u113 Z2552 113),(R Z6194 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3564,(R Z7754 u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨Z1167,(R (R Z4774 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1853,Z5224,Z1853,Z1853⟩,⟨Z2769,(R (R Z6797 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z571 16),Z3823,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1293,(R (R Z4859 u8 8) u72 72),Z1293,Z1293⟩,⟨Z2049,Z5387,Z2049,Z2049⟩,⟨Z2959,Z7028,Z2959,Z2959⟩⟩,⟨⟨Z930,(R (R Z4028 u8 8) u72 72),Z930,Z930⟩,⟨Z1422,Z4966,Z1422,Z1422⟩,⟨(R u45 Z2298 45),Z5623,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 Z3121 45),Z7406,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,(R Z7648 u92 92),(R u65 Z126 65)⟩,⟨Z1093,Z4580,Z1093,Z1093⟩,⟨Z1620,(R Z5117 u78 78),Z1620,Z1620⟩,⟨(R u113 Z2612 113),Z6382,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3595,(R (R Z7778 u30 30) u94 94),(R Z350 u72 72)⟩,⟨Z1186,(R (R Z4796 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1880,Z5249,Z1880,Z1880⟩,⟨Z2829,(R (R Z6850 u30 30) u94 94),Z2829,Z2829⟩⟩,⟨⟨(R u45 Z628 45),Z3866,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1327,(R (R Z4892 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2177,Z5451,Z2177,Z2177⟩,⟨Z2989,(R (R Z7137 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z971,Z4076,Z971,Z971⟩,⟨Z1438,Z4990,Z1438,Z1438⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5707,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R Z3180 u30 30),(R (R Z7455 u30 30) u94 94),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3238,(R Z7526 u92 92),(R u65 Z20 65)⟩,⟨Z1000,(R Z4180 u78 78),Z1000,Z1000⟩,⟨(R Z1516 u94 94),Z5019,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2507 113),Z5788,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3465,Z7683,(R Z189 u72 72)⟩,⟨Z1131,(R (R Z4740 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5154 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2674,(R (R Z6590 u30 30) u94 94),Z2674,Z2674⟩⟩,⟨⟨Z499,Z3680,Z7815,Z499⟩,⟨(R u56 Z1214 56),(R (R Z4820 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u102 Z1976 102),Z5296,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u56 Z2851 56),Z6956,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R Z3979 u8 8) u72 72) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1371,Z4924,Z1371,Z1371⟩,⟨(R u107 Z2228 107),Z5535,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),(R (R Z7229 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z3269 56),Z7561,(R u1 Z38 1)⟩,⟨Z1027,Z4322,Z1027,Z1027⟩,⟨Z1585,(R Z5060 u78 78),Z1585,Z1585⟩,⟨(R u49 Z2524 49),(R Z6062 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R (R (R Z7735 u30 30) u92 92) u94 94),(R u65 Z233 65)⟩,⟨Z1153,(R (R (R Z4759 u8 8) u72 72) u78 78),Z1153,Z1153⟩,⟨(R u107 Z1815 107),Z5208,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R Z6738 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3737,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1258,(R (R Z4842 u8 8) u72 72),Z1258,Z1258⟩,⟨Z2021,Z5343,Z2021,Z2021⟩,⟨(R u113 Z2924 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z905,(R (R Z4004 u8 8) u72 72),Z905,Z905⟩,⟨(R Z1409 u92 92),Z4946,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2252 43),Z5596,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3080,(R (R Z7264 u30 30) u94 94),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3312 u120 120),(R (R Z7600 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z1067,Z4492,Z1067,Z1067⟩,⟨Z1607,(R Z5090 u78 78),Z1607,Z1607⟩,⟨(R u113 Z2556 113),Z6214,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3572,(R Z7761 u92 92),(R Z321 u8 8)⟩,⟨Z1174,(R (R Z4781 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1860,Z5232,Z1860,Z1860⟩,⟨(R u102 Z2779 102),(R Z6819 u92 92),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u16 Z582 16),Z3830,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1305,(R (R Z4866 u8 8) u72 72),Z1305,Z1305⟩,⟨(R u112 Z2080 112),Z5401,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2964,Z7081,Z2964,Z2964⟩⟩,⟨⟨Z934,(R (R Z4041 u8 8) u72 72),Z934,Z934⟩,⟨Z1426,Z4972,Z1426,Z1426⟩,⟨(R u45 Z2306 45),Z5653,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3137 109),(R (R Z7414 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z139,Z3373,(R (R Z7655 u30 30) u94 94),Z139⟩,⟨Z1098,Z4588,Z1098,Z1098⟩,⟨Z1624,(R Z5124 u78 78),Z1624,Z1624⟩,⟨(R u113 Z2617 113),(R (R Z6458 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3615,(R (R Z7783 u30 30) u94 94),(R u65 Z434 65)⟩,⟨Z1190,(R (R Z4800 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1884,Z5257,Z1884,Z1884⟩,⟨Z2833,(R (R Z6854 u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u109 Z660 109),Z3875,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1332 u30 30),(R (R Z4903 u8 8) u72 72),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2195,Z5463,Z2195,Z2195⟩,⟨Z2993,(R (R Z7142 u30 30) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z983,Z4098,Z983,Z983⟩,⟨(R Z1487 u30 30),Z4995,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5722,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3184 u30 30),(R (R Z7459 u30 30) u94 94),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3246,(R (R Z7532 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z1004,Z4202,Z1004,Z1004⟩,⟨Z1573,Z5028,Z1573,Z1573⟩,⟨(R u113 Z2511 113),Z5872,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3489,(R Z7692 u92 92),Z194⟩,⟨Z1140,(R (R Z4745 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1754 u38 38),(R Z5177 u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2679 u120 120),Z6614,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3686,Z7827,(R Z506 u78 78)⟩,⟨Z1228,(R (R Z4826 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u102 Z1985 102),Z5310,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u56 Z2856 56),Z6963,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R Z3983 u8 8) u72 72),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1382,Z4928,Z1382,Z1382⟩,⟨(R u107 Z2233 107),Z5548,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,Z7246,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3277,(R (R Z7569 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R Z1036 u92 92),Z4360,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1589,(R Z5067 u78 78),Z1589,Z1589⟩,⟨(R u49 Z2528 49),Z6102,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3531,(R (R (R Z7739 u30 30) u92 92) u94 94),Z247⟩,⟨Z1158,(R (R (R Z4766 u8 8) u72 72) u78 78),Z1158,Z1158⟩,⟨(R u107 Z1828 107),Z5213,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),Z6760,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3765,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1278,(R (R Z4848 u8 8) u72 72),Z1278,Z1278⟩,⟨Z2032,Z5352,Z2032,Z2032⟩,⟨(R u113 Z2937 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z920,(R (R Z4010 u8 8) u72 72),Z920,Z920⟩,⟨Z1414,Z4953,Z1414,Z1414⟩,⟨(R u107 Z2272 107),Z5606,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3101 u92 92),Z7286,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3322,(R (R Z7604 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z1076,Z4532,Z1076,Z1076⟩,⟨Z1611,(R Z5103 u78 78),Z1611,Z1611⟩,⟨Z2575,(R (R Z6314 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z342,Z3581,(R (R Z7769 u30 30) u94 94),Z342⟩,⟨Z1178,(R (R Z4785 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1866,Z5236,Z1866,Z1866⟩,⟨(R u56 Z2792 56),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3854,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1310,(R (R Z4873 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5417,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2978,Z7104,Z2978,Z2978⟩⟩,⟨⟨Z957,(R (R Z4045 u8 8) u72 72),Z957,Z957⟩,⟨Z1430,Z4978,Z1430,Z1430⟩,⟨(R u45 Z2311 45),Z5669,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),Z7429,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3388,(R (R Z7659 u30 30) u94 94),(R Z164 u8 8)⟩,⟨Z1105,Z4684,Z1105,Z1105⟩,⟨(R u16 Z1642 16),(R Z5128 u78 78),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2634 56),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3620,(R (R Z7788 u30 30) u94 94),(R u65 Z446 65)⟩,⟨Z1195,(R (R Z4804 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1888,Z5262,Z1888,Z1888⟩,⟨(R Z2837 u120 120),Z6878,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z682 16),Z3879,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1343,(R Z4908 u78 78),Z1343,Z1343⟩,⟨(R Z2204 u110 110),Z5498,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2997,Z7164,Z2997,Z2997⟩⟩,⟨⟨Z988,Z4118,Z988,Z988⟩,⟨(R Z1491 u30 30),Z5001,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z5750,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3195,Z7482,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3260 u111 111),(R (R Z7536 u30 30) u94 94),(R u65 Z28 65)⟩,⟨Z1008,Z4216,Z1008,Z1008⟩,⟨Z1577,Z5045,Z1577,Z1577⟩,⟨(R u113 Z2515 113),Z5986,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3496,(R (R Z7700 u30 30) u94 94),(R u1 Z207 1)⟩,⟨(R Z1145 u94 94),(R (R (R Z4751 u8 8) u72 72) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1771,(R Z5192 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2688 49),Z6677,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3713,Z7843,(R Z510 u78 78)⟩,⟨(R Z1249 u120 120),(R (R Z4831 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R u102 Z1993 102) u110 110),Z5327,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u56 Z2861 56),Z6968,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z3990 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1386,Z4935,Z1386,Z1386⟩,⟨(R u107 Z2240 107),Z5570,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3070,(R Z7255 u92 92),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3294,Z7580,(R u65 Z62 65)⟩,⟨(R Z1040 u92 92),Z4416,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1599,(R Z5076 u78 78),Z1599,Z1599⟩,⟨(R u49 Z2532 49),Z6174,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3553,(R Z7745 u92 92),(R (R Z271 u8 8) u38 38)⟩,⟨Z1162,(R (R Z4770 u8 8) u72 72),Z1162,Z1162⟩,⟨Z1840,Z5220,Z1840,Z1840⟩,⟨(R u56 Z2745 56),Z6788,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3794,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1284,(R (R Z4853 u8 8) u72 72),Z1284,Z1284⟩,⟨(R Z2044 u111 111),Z5372,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2950,Z7013,Z2950,Z2950⟩⟩,⟨⟨Z924,(R (R Z4015 u8 8) u72 72),Z924,Z924⟩,⟨Z1418,Z4960,Z1418,Z1418⟩,⟨(R u107 Z2276 107),Z5614,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3105,Z7399,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,Z7631,(R u65 Z116 65)⟩,⟨Z1088,Z4554,Z1088,Z1088⟩,⟨Z1615,(R Z5113 u78 78),Z1615,Z1615⟩,⟨(R u113 Z2602 113),Z6354,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z346,Z3589,(R (R Z7773 u30 30) u94 94),Z346⟩,⟨Z1182,(R (R Z4789 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1875,Z5245,Z1875,Z1875⟩,⟨(R u56 Z2797 56),(R Z6844 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3861,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1317,(R (R Z4886 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5440,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2985,(R (R Z7119 u30 30) u94 94),Z2985,Z2985⟩⟩,⟨⟨Z962,(R Z4052 u78 78),Z962,Z962⟩,⟨Z1434,Z4982,Z1434,Z1434⟩,⟨(R u109 Z2324 109),Z5678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3153,(R (R (R Z7444 u30 30) u92 92) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z175,Z3434,Z7673,Z175⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z5138 u78 78),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u56 Z2647 56),(R Z6554 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z471,Z3639,(R (R Z7792 u30 30) u94 94),Z471⟩,⟨Z1199,(R (R Z4811 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5268,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2843 56),Z6898,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z750,Z3883,Z750,Z750⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4912 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2211 43),Z5510,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3009 43),Z7172,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z992,(R Z4144 u78 78),Z992,Z992⟩,⟨Z1505,Z5006,Z1505,Z1505⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z5771,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7502 u92 92),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39955 ok39955)
