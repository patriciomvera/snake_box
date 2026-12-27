import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s39384 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8781587032269226901566) (lf 90117)) (node (lf 24741897609229) (lf 1135023667417153620) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 100062001102902) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 97865930522636) (lf 15906726091) (lf 15906726091))) (node (node (lf 40134926082057) (lf 3342691) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929061901273685835922) (lf 112156629106712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 9371900862525073948744) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 101164599672846) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46730922074131) (lf 900827139132686376) (lf 46730922074131) (lf 46730922074131)) (node (lf 855787295844221098) (lf 8855355984270085161004) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564368585) (lf 130856045117550) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 792727004045983782) (lf 8121147447) (lf 8121147447))) (node (node (lf 100616656707719) (lf 16643981347) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 12214599734) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 882802293115224072) (lf 16443580645) (lf 16443580645)) (node (lf 114852565098911132447113276) (lf 936852088397889596) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3359035) (lf 130855843250256) (lf 1597579)) (node (lf 130303739125901) (lf 1144052856904466556) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 9372080996614564446262) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 114358605185036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 135802505339063) (lf 92363272077352) (lf 135802505339063) (lf 135802505339063)) (node (lf 696403) (lf 9371900865823608832078) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 792723704303091732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31337759285257) (lf 1135014320024813612) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021037) (lf 918834384642424878) (lf 139100906021037) (lf 139100906021037)) (node (lf 16778936522) (lf 950373883335802942) (lf 16778936522) (lf 16778936522)) (node (lf 2039929) (lf 114360350015526) (lf 2039929) (lf 2039929))) (node (node (lf 31338833158153) (lf 107214598307894) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 13690830912) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 8781695088973470040072) (lf 15638257863) (lf 15638257863)) (node (lf 115457101795695841518534718) (lf 1062963873080770640) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 112155286683672) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 1135009369001033786) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 8560027918612425900046) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758734477) (lf 3539321) (lf 13758734477) (lf 13758734477)) (node (lf 66524816023607) (lf 9371783751342576058408) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098997070630109332) (lf 9372081028500401651824) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846348531) (lf 6936741473815424745508) (lf 16846348531) (lf 16846348531))) (node (node (lf 1564815) (lf 136352529055790) (lf 1564815) (lf 1564815)) (node (lf 140200551866551) (lf 136347495432238) (lf 140200551866551) (lf 140200551866551)) (node (lf 876645) (lf 5239505895649074839560) (lf 876645) (lf 876645)) (node (lf 1121531563521802424) (lf 97867943788586) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 101716168319113) (lf 109964249595968) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 116561923440716) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 792723703766220812) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3514795) (lf 129754318340146) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (node (lf 131953275011240) (lf 17046683672) (lf 131953275011240) (lf 131953275011240)) (node (lf 1071971074416623758) (lf 131948912312384) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826438324271) (lf 801737500225060878) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 149534520999944) (lf 286744) (lf 149534520999944) (lf 149534520999944)) (node (lf 33539064487979) (lf 918828887084220460) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728663) (lf 950362885400789012) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 8560136017098110894116) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348923200854310916) (lf 13422362659) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 116554675683374) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 8707502788712033533960) (lf 1990851) (lf 1990851)) (node (lf 16980598971) (lf 127554758180906) (lf 16980598971) (lf 16980598971))) (node (node (lf 32438747488267) (lf 954873085252239432) (lf 32438747488267) (lf 32438747488267)) (node (lf 8560262138234951729288) (lf 139652204838996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 6936741460621285212172) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293461) (lf 134152767569976) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 130854635290686) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 136350381572192) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 7822320307239519846454) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 8560117989505461846028) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368171745412) (lf 3309929) (lf 92368171745412) (lf 92368171745412)) (node (lf 34638307680295) (lf 113256140750872) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223433) (lf 1144024264971386952) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 104463134605326) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 1144021519011135528) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078634) (lf 524334) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761931) (lf 950362887816708152) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 846773498109460518) (lf 8523800631) (lf 8523800631))) (node (node (lf 819747502366670982) (lf 16912769148) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670170696942895236) (lf 139650191573046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1071953477465128968) (lf 15906676933) (lf 15906676933)) (node (lf 139105067180221) (lf 1098981674983522364) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1089541) (lf 3277117) (lf 134155988795496) (lf 1089541)) (node (lf 130304812916909) (lf 92363272028184) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 1135009369000771642) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091627) (lf 127552744914956) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 909820592747806859) (lf 3539313) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135801968418983) (lf 109962437656616) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728659) (lf 1144027563506270286) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 11812372500) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560988180) (lf 548910) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 1144014369366392878) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1044951125986181200) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466033208) (lf 8781713119864653971494) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 97318121824421) (lf 107214866481210) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 16107044928) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 130851011411976) (lf 16040911015) (lf 16040911015)) (node (lf 140204310388927) (lf 1071984266475061352) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 34637770711055) (lf 139646432821272) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 9372080998813587701818) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007368016167116) (lf 7010510423617259749390) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301723147) (lf 3391869) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023593) (lf 1116985074618204200) (lf 66524816023593) (lf 66524816023593)) (node (lf 729111) (lf 1062965519663857672) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 8707628904894762926116) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 12214255651) (lf 319523) (lf 319523)) (node (lf 35738356260921) (lf 954873077803057198) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892581) (lf 792710509358055432) (lf 1892581) (lf 1892581)) (node (lf 2056315) (lf 7674692304856976687146) (lf 2056315) (lf 2056315))) (node (node (lf 128105521225897) (lf 10939531328) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035269) (lf 138552156323916) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 8560027917512914272268) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244301) (lf 104465953177656) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 1135007169977434136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412365) (lf 1135039055815114816) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834702) (lf 882802293517877262) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 149538950201352) (lf 107214597963800) (lf 149538950201352) (lf 149538950201352)) (node (lf 67624059232299) (lf 109962706092076) (lf 67624059232299) (lf 67624059232299)) (node (lf 1108004269683425430) (lf 1062965521542905892) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905641205973) (lf 104464611000356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026915284316102818) (lf 13691805772) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 42336097181701) (lf 136347495694382) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069)) (node (lf 16846315707) (lf 134151828045866) (lf 16846315707) (lf 16846315707))) (node (node (lf 90068884478223274941366282) (lf 1135017070347386952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 17046683744) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 8707628891700623392780) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424537) (lf 8560226102284798001212) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 9003056050843736145988) (lf 1335429)) (node (lf 59927477723149) (lf 138551552344160) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 9150503894947532996662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 103363488743436) (lf 1941613) (lf 1941613))) (node (node (lf 109962438189188) (lf 3244397) (lf 109962438189188) (lf 109962438189188)) (node (lf 93696104730989123407855638) (lf 131948912312344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 1080976068271931468) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 8781587005880947834894) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 11543273516) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860077) (lf 14227767342) (lf 68723570860077) (lf 68723570860077)) (node (lf 680011) (lf 950367286131720252) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 1062946280223637542) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035927981061849222) (lf 837769597188259894) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6912811079) (lf 113262180548666) (lf 6912811079) (lf 6912811079)) (node (lf 15369543845) (lf 101164197019656) (lf 15369543845) (lf 15369543845)) (node (lf 139105000063164) (lf 1062953977476120638) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 11543085080) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 9150485882748046737466) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104127639725) (lf 134149814779916) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005381) (lf 3342709) (lf 3020005381) (lf 3020005381)) (node (lf 9076653869361651925158) (lf 11275075624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 1135023662652194900) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 114359142055956) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1270046982567772170) (lf 107214866432046) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 35738356211759) (lf 102261024309294) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 13959422032) (lf 778319) (lf 778319)) (node (lf 136905775554745) (lf 828759099868381226) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101716705222823) (lf 954870335869190202) (lf 101716705222823) (lf 101716705222823)) (node (lf 57730333745161) (lf 113263120072776) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 6272532573176966791180) (lf 1908841) (lf 1908841)) (node (lf 140204243271870) (lf 15973351534) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 13422362648) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912858267791) (lf 112156629106752) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298226494919463764140) (lf 8781397854696597929998) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105863866925062) (lf 3383707) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416630952) (lf 8855355982071061905448) (lf 12416630952) (lf 12416630952)) (node (lf 974871) (lf 1044951121422778380) (lf 974871) (lf 974871)) (node (lf 68727597867093) (lf 936845490522816548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 12482723875) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 112156629106734) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 8781280757807751200776) (lf 1876131) (lf 1876131)) (node (lf 8389615675) (lf 8707718980185845383210) (lf 8389615675) (lf 8389615675))) (node (node (lf 8560118009301034123428) (lf 136352529055808) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 131955220676686) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 792724803277864972) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375377) (lf 8560226100085774745656) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619585683) (lf 113254932676632) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434569) (lf 7600977402648716738632) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 1071953477867782158) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 112163272884248) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 11543511084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 14161330214) (lf 8120901717) (lf 8120901717)) (node (lf 1135043461982863572) (lf 114360215797796) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1368103) (lf 786467) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1135043453861691438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 8781397851398063046664) (lf 7047258149) (lf 7047258149)) (node (lf 68727732084845) (lf 846777896827060280) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 129204227498123) (lf 1080976073842098252) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772262603) (lf 138555109113976) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579047833768) (lf 846773496364630028) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178789) (lf 8707908141265799938108) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 134153572876356) (lf 1335431)) (node (lf 97318390292621) (lf 1135039060579942512) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 1116992771199860790) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 107761535320076) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3244399) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957911) (lf 1135043453861691416) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912791199944) (lf 9298276018015710412876) (lf 114912791199944) (lf 114912791199944)) (node (lf 1657386792527921232) (lf 127552879132686) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1237127) (lf 918841537910636588) (lf 1237127) (lf 1237127)) (node (lf 11658900736126696767532) (lf 16912449582) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 104576584825608356753915930) (lf 1098994320172548156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 103365233573926) (lf 17114783975) (lf 17114783975))) (node (node (lf 57727112241189) (lf 918834390481076278) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 136351925076026) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544902529118) (lf 1071964475265761348) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 376856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 927843784262795322) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 6272631653468280750094) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988683) (lf 3424633) (lf 11610988683) (lf 11610988683)) (node (lf 9076653868811560468630) (lf 139649252048936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 1135039055815114848) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 6272640672762163413028) (lf 7852679219) (lf 7852679219))) (node (node (lf 12684796045) (lf 116561319460910) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705591) (lf 113254932676654) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457348696) (lf 15570108511) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905641107641) (lf 1044931881982558250) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128104447402121) (lf 1116999922454822970) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 136352864600136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 8707502790911056789516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260675) (lf 103366038880306) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 2617319431) (lf 2617319431)) (node (lf 11879678120) (lf 786456) (lf 11879678120) (lf 11879678120)) (node (lf 131405532684431) (lf 1080977167783411776) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 7674611224670521081870) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1006739465) (lf 3506559) (lf 1006739465) (lf 1006739465)) (node (lf 16644513960) (lf 1134999473396383784) (lf 16644513960) (lf 16644513960)) (node (lf 2023641) (lf 116010289053710) (lf 2023641) (lf 2023641)) (node (lf 13724918087124272316500) (lf 11812503588) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10773096719422698307588) (lf 524323) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 565315) (lf 954876376337989678) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 6272532570977943535624) (lf 1892515) (lf 1892515)) (node (lf 8255266875) (lf 8781587021274110623786) (lf 8255266875) (lf 8255266875))) (node (node (lf 8560118009301034107016) (lf 139651063988288) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906121) (lf 14227865684) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 8781397853597086302220) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490065) (lf 114361557975096) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852209157) (lf 3162467) (lf 40133852209157) (lf 40133852209157)) (node (lf 837769598262853778) (lf 954873077803057176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965263) (lf 9371864833728054919240) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 7010591488410552565774) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 131954482479128) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 139649520484396) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 116011631509572) (lf 6510288921) (lf 6510288921)) (node (lf 2023543) (lf 8781713118765142343716) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952419553314) (lf 16107044899) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377215173) (lf 109963377180726) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 93467615510536) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675347548) (lf 1062950678941237304) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8633913990596238000266) (lf 1144026468625399884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246155) (lf 837769592691966006) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 1044931879969292300) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 129754989428796) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 114361960628286) (lf 90119)) (node (lf 59926403964965) (lf 1144030864524427348) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 1116992771199598646) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 7010591487311040937996) (lf 15906726059) (lf 15906726059))) (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1499191) (lf 1080976068271767576) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1080973869248675912) (lf 6510223437) (lf 6510223437)) (node (lf 1144046262788374734) (lf 7674692289463813898254) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46730922074117) (lf 918841537642201128) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126004373065261234) (lf 1080958476085887020) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885013) (lf 134154580000884) (lf 16711885013) (lf 16711885013)) (node (lf 8523800691) (lf 93469628776486) (lf 8523800691) (lf 8523800691))) (node (node (lf 127005875314855) (lf 16644333688) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 131953610063926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 936845488643768328) (lf 15638241477) (lf 15638241477)) (node (lf 14020088509751603462204) (lf 1044938479454978108) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1335443) (lf 3391803) (lf 134154378182736) (lf 1335443)) (node (lf 103915728511141) (lf 92362064068632) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 918836583665762362) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 8707908114877520871436) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 100066832859176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 1080977167783559246) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 90169885884436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 48932092846101) (lf 1144021519279570988) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091067) (lf 100062001020974) (lf 16980091067) (lf 16980091067)) (node (lf 6510321749) (lf 14161526846) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 8707908129171172032550) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57728185999397) (lf 1135014320695902262) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 13825065024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831)) (node (lf 140204578889967) (lf 1071971072335528016) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743823) (lf 113254932529176) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 1144016568389992506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 8781388847497343172622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772715033) (lf 900812289283194920) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098995421161226388) (lf 9372081032898448162936) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 7010528450110397169700) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819030159) (lf 138549404860462) (lf 12819030159) (lf 12819030159)) (node (lf 17114325179) (lf 138546787123246) (lf 17114325179) (lf 17114325179)) (node (lf 876647) (lf 6051162634893771505672) (lf 876647) (lf 876647)) (node (lf 9187586568371679461560) (lf 7010591503803715354666) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 128105521160357) (lf 112163272884288) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 13690994764) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 6936714439023520940044) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 130853829984306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 900819985864507416) (lf 1466419) (lf 1466419)) (node (lf 1071970524325265550) (lf 136347495694400) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 69826438291535) (lf 828759097989333006) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1225023080049508360) (lf 1335320) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 33539064487963) (lf 100067101294636) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023623) (lf 1062965520469164052) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 8707709969688055742500) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95119098552453) (lf 13422362691) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 1080980466318344238) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 8781289765007005958152) (lf 1990819) (lf 1990819)) (node (lf 17114816755) (lf 8781713122063677227050) (lf 17114816755) (lf 17114816755))) (node (node (lf 58827831894059) (lf 109964249792584) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262142083443769480) (lf 16107044960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 7010528436916257636364) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277079) (lf 7674701321951836094524) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 134153170223166) (lf 1106053)) (node (lf 33538124849165) (lf 136352529055840) (lf 33538124849165) (lf 33538124849165)) (node (lf 59929625468997) (lf 9150485880549023481910) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 8707691942095406694412) (lf 16846250155) (lf 16846250155))) (node (node (lf 109960357789828) (lf 3342697) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633258023) (lf 1144027563506122776) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965257) (lf 9298239987019668127816) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 107761669537806) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 107213926809644) (lf 14295408773) (lf 14295408773)) (node (lf 1548349) (lf 13422362670) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 950373882933149752) (lf 1007709) (lf 1007709)) (node (lf 7986798647) (lf 855780697364217894) (lf 7986798647) (lf 7986798647))) (node (node (lf 1035927981128999074) (lf 16913031292) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670172895966150788) (lf 12482773050) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 11812274184) (lf 15906676901) (lf 15906676901)) (node (lf 139104664527037) (lf 12617908284) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3326269) (lf 130857722298476) (lf 872488965)) (node (lf 130304007577741) (lf 92365419511832) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1144016568389730362) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 8781713105571002810380) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 112161460944936) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 9298239990318203011150) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 103364025614356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028832560988168) (lf 1597486) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244535) (lf 102258876825646) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369941) (lf 1071972723750453328) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543862660726840) (lf 129753513033766) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 101716168335525) (lf 900822190994817082) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 16643981376) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927)) (node (lf 140204511772910) (lf 15570698344) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585063) (lf 12214255640) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967755) (lf 918844280247222336) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368016167084) (lf 7674593210272011567118) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154239495) (lf 3416479) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023577) (lf 1134999473396121640) (lf 66524816023577) (lf 66524816023577)) (node (lf 778263) (lf 14161084424) (lf 778263) (lf 778263)) (node (lf 68727597867123) (lf 93469494558756) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 109957605818414) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 7231754255613330292744) (lf 1925349) (lf 1925349)) (node (lf 8523849851) (lf 8560136020396645777450) (lf 8523849851) (lf 8523849851))) (node (node (lf 128104984289417) (lf 13087014976) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 139651667968076) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 8707601870102859120652) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293453) (lf 7674728341350577111096) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 102258876825624) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843434573) (lf 1135043453861691456) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332567834670) (lf 936845489046421518) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 149538950184968) (lf 107214866432024) (lf 149538950184968) (lf 149538950184968)) (node (lf 34638576115755) (lf 112161729380396) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 11006533668) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 107763145932836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412490009117514285188) (lf 13826023502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 138546787385390) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315726437) (lf 90169080578056) (lf 7315726437) (lf 7315726437)) (node (lf 16846250171) (lf 936846590839750706) (lf 16846250171) (lf 16846250171))) (node (node (lf 90068884532266470469812234) (lf 1144024269602144328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7181279307) (lf 136355548954736) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 8781415867995595816972) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490073) (lf 8707800054874742849596) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 127556503011396) (lf 1597573)) (node (lf 11068532865973856059404) (lf 139648916504672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 9298077847537477845046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 8560145011103226118156) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 136347495694360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595533) (lf 1117004865827766348) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662171752) (lf 114358739402766) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10256632912558071889926) (lf 13087637548) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 68723839311917) (lf 786478) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007691) (lf 950373883201585212) (lf 1007691) (lf 1007691)) (node (lf 16712130743) (lf 1071953479478394918) (lf 16712130743) (lf 16712130743))) (node (node (lf 1384489) (lf 878304194132918326) (lf 1384489) (lf 1384489)) (node (lf 6912860231) (lf 116560715481146) (lf 6912860231) (lf 6912860231)) (node (lf 9003074085041038983332) (lf 7010609499510527197192) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1139548161054703804) (lf 12752126014) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 819749693805658136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697804) (lf 9298059835337991585850) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130307900154029) (lf 792714907807285262) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167489029) (lf 3252619) (lf 5167489029) (lf 5167489029)) (node (lf 9076653869361651925142) (lf 131952670539816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 1144030862041153620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919390896) (lf 127553281785876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220749) (lf 10939269166) (lf 1220749) (lf 1220749)) (node (lf 69823350956087) (lf 1116994970222805038) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 1062977069569114216) (lf 1040479) (lf 1040479)) (node (lf 136905775456441) (lf 846773498377895978) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 97318121824393) (lf 102265520914490) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 116561655005256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 792711609138135052) (lf 66528037642343) (lf 66528037642343)) (node (lf 1148555360443678910) (lf 16376004724) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7231862348606289805445) (lf 3359055) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328850567594852366) (lf 13690830872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405666967695) (lf 1080976068271767616) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 91268994875406) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13892706443) (lf 3408255) (lf 13892706443) (lf 13892706443)) (node (lf 136351858475176) (lf 927833888658145320) (lf 136351858475176) (lf 136351858475176)) (node (lf 103367511432038938879508502) (lf 1062965519932293132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306045013) (lf 1044931881579905060) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1400995) (lf 12483584058) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 1117004865827602478) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 8523833459) (lf 104465013653546) (lf 8523833459) (lf 8523833459))) (node (node (lf 8560081976655523119240) (lf 138546787123235) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668971721) (lf 136353267253326) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 7010510422517748121612) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408145) (lf 8707800052675719594040) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 6442975256) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 918844281589432392) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 11812323342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812127763) (lf 116561319460888) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559979) (lf 131952938975276) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385241) (lf 14161362986) (lf 5973385241) (lf 5973385241)) (node (lf 1117027414004498644) (lf 8707908128071660404772) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 30239724216359) (lf 1335392) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 1144052852273938478) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 91268592222216) (lf 7852630117) (lf 7852630117)) (node (lf 68727732084797) (lf 855785096081817656) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 837764100167843978) (lf 1117004868713644108) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980235) (lf 139654620758136) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 855780695619387404) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195173) (lf 8781695117560772362300) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 8781695128555888640080) (lf 1597575)) (node (lf 130304007577771) (lf 1144046259834699888) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 1135007169977778230) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 8560226075896518934540) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 135802102669491) (lf 1144052852273938456) (lf 135802102669491) (lf 135802102669491)) (node (lf 131955422773452) (lf 9372081008709192351820) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507192107241) (lf 8781713106670514438158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1499287) (lf 927848737165393964) (lf 1499287) (lf 1499287)) (node (lf 1423205656064114732) (lf 17046683694) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1728715) (lf 12617146428) (lf 1728715) (lf 1728715)) (node (lf 17114783927) (lf 104464745218086) (lf 17114783927) (lf 17114783927))) (node (node (lf 31338833174537) (lf 918841538581725238) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 138550948364346) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 107761266884616) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544902398014) (lf 1098986073030033476) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 100059182383128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028331806735) (lf 9298086856935755857978) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091597) (lf 792723703900438542) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 819747495453573160) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1135043453861691488) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 792724804888477732) (lf 16577896691) (lf 16577896691))) (node (node (lf 12617678988) (lf 10939531310) (lf 12617678988) (lf 12617678988)) (node (lf 69823216705583) (lf 116553870213166) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348688) (lf 15839420524) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136904835801273) (lf 1062946280492073002) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101716705222821) (lf 1135014320964337722) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455614661) (lf 138551887888456) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 8781289767206029213708) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293443) (lf 104465550524466) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 131953275011240) (lf 16107044888) (lf 131953275011240) (lf 131953275011240)) (node (lf 1071971074416656582) (lf 1135020364117164096) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 69826572574767) (lf 8560054940210190172174) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435940877) (lf 3539327) (lf 5435940877) (lf 5435940877)) (node (lf 1531963) (lf 1144006672785342504) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 950360685974847502) (lf 1777815) (lf 1777815)) (node (lf 13724936101522781798484) (lf 97867541135396) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10773348923201055662114) (lf 1335360) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 581699) (lf 113256140750894) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 792711608869699592) (lf 1990891) (lf 1990891)) (node (lf 17114833147) (lf 114360618450986) (lf 17114833147) (lf 17114833147))) (node (node (lf 1400875) (lf 918844280247222307) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 131955623329876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 91268860657676) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522833) (lf 127555697705016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2751668233) (lf 3195235) (lf 2751668233) (lf 2751668233)) (node (lf 1089973376620322978) (lf 109957605818392) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750395977) (lf 927851480844189768) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 7674674275065304383502) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 138551552344088) (lf 12013723795) (lf 12013723795)) (node (lf 138001528610995) (lf 9150404810258172526636) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901705) (lf 116012436815952) (lf 8120901705) (lf 8120901705)) (node (lf 8121147507) (lf 129753378816036) (lf 8121147507) (lf 8121147507))) (node (node (lf 88859811084653856798556166) (lf 16107462768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 112162400469046) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 828759097586679816) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675347516) (lf 1071957878195994680) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1053944578863022218) (lf 116561319559252) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 9371783759039157452854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 1062946278478807052) (lf 7449960491) (lf 7449960491)) (node (lf 3326245) (lf 130854501072956) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 127556100358206) (lf 155655)) (node (lf 33538124898317) (lf 1144030866671910996) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162629) (lf 1135007169977516086) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 7231952416195958210572) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261111943) (lf 3211625) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339772796967) (lf 1117004865827602456) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965261) (lf 1117002666804510792) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788341966) (lf 103363622961166) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1243039678052057092) (lf 1080971124227833896) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1126004373065261226) (lf 12214255662) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885001) (lf 1728688) (lf 16711885001) (lf 16711885001)) (node (lf 7986896951) (lf 801737501835673638) (lf 7986896951) (lf 7986896951))) (node (node (lf 127004935774343) (lf 16643981379) (lf 127004935774343) (lf 127004935774343)) (node (lf 7822338331541218279556) (lf 136351656640566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1044931879700856840) (lf 15638241445) (lf 15638241445)) (node (lf 139105067245805) (lf 1062952877964492860) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597587) (lf 3178813) (lf 129757942218856) (lf 1597587)) (node (lf 97318390243469) (lf 11274616856) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 927843783054721082) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630956) (lf 8781695091172493295628) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 102265856147496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 1117005965339394126) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 846773496901500948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330428896601853558792) (lf 376867) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091053) (lf 1116992771199516718) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 1062965523690389572) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 8781695105466144456742) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727112224777) (lf 1144014371850010678) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 14227767360) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8781713103371979554824) (lf 16577847527) (lf 16577847527)) (node (lf 140204578889919) (lf 13960085584) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585067) (lf 6442827800) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 9298276008120105762874) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 90169483231246) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 954855485616947240) (lf 66524279136281) (lf 66524279136281)) (node (lf 729159) (lf 116010289004552) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 7674611236765148987428) (lf 16846315699) (lf 16846315699))) (node (node (lf 12751913102) (lf 138551552344110) (lf 12751913102) (lf 12751913102)) (node (lf 17114325175) (lf 139646432968750) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 6124949611188743929864) (lf 942183) (lf 942183)) (node (lf 1121531562716496056) (lf 7674674290458467172394) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 128104447385737) (lf 113260637044800) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 131955086458956) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 7010501415318493364236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293449) (lf 7674692312553558081592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 32439284424723) (lf 100062001020952) (lf 32439284424723) (lf 32439284424723)) (node (lf 1712209) (lf 138546787385408) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 846773496498847758) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1225023080049508360) (lf 548888) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 67624059232307) (lf 102266124582956) (lf 67624059232307) (lf 67624059232307)) (node (lf 1630359) (lf 14161182740) (lf 1630359) (lf 1630359)) (node (lf 139104933028069) (lf 103365099356196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125905692598437) (lf 13423370312) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 1144030862041055278) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 792723703497785352) (lf 1597603) (lf 1597603)) (node (lf 17114816747) (lf 129753781469226) (lf 17114816747) (lf 17114816747))) (node (node (lf 90067113590792198824411146) (lf 1080973874818842696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443753096) (lf 16643981408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 7674611223571009454092) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375385) (lf 104466221613116) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 8781587035567761784900) (lf 1138821)) (node (lf 59927477723173) (lf 138549404860512) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132458639373) (lf 7600977392753112088630) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 101164465455116) (lf 15772246187) (lf 15772246187))) (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93694038668630720082395158) (lf 116554675683352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7584096337) (lf 927853679867445324) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946257) (lf 8560226076996030562318) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 116558232961156) (lf 11543085091) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738222026797) (lf 13690830894) (lf 35738222026797) (lf 35738222026797)) (node (lf 761883) (lf 1062965522885083192) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 936845490657034278) (lf 16712130803) (lf 16712130803))) (node (node (lf 1035920284480454790) (lf 17046986878) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 109963645616186) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 97865662087176) (lf 16443547845) (lf 16443547845)) (node (lf 139105000128748) (lf 936853187909517374) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 134156257230956) (lf 1409359877)) (node (lf 103915460010125) (lf 1116985074618007576) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 7822320309438543102010) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 129751768203276) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020005387) (lf 3277173) (lf 3020005387) (lf 3020005387)) (node (lf 135802505322663) (lf 113260972589096) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 9372081009808703979598) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 107762072190996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560971784) (lf 107214597963822) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356244527) (lf 900822184887795758) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369933) (lf 13959323728) (lf 8389369933) (lf 8389369933)) (node (lf 13872496542763149099064) (lf 130853024677926) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 92919941079177) (lf 900827140340645946) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 16912449600) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 6051171644292049518604) (lf 15503777959) (lf 15503777959)) (node (lf 140204511772862) (lf 1071986465498316908) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 12482723864) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 109957605818432) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855504637150434525356) (lf 8560036925811680657422) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5301723143) (lf 3506557) (lf 5301723143) (lf 5301723143)) (node (lf 66524279021593) (lf 1144006672785080360) (lf 66524279021593) (lf 66524279021593)) (node (lf 974919) (lf 950349690724188172) (lf 974919) (lf 974919)) (node (lf 66528306159701) (lf 828759099465728036) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 417827) (lf 12214362166) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 1135017065582231598) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 8559919828922833928200) (lf 1990885) (lf 1990885)) (node (lf 8389615731) (lf 8707709972986590625834) (lf 8389615731) (lf 8389615731))) (node (node (lf 128105521160329) (lf 131954482479168) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 116562057658446) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 8781388846397831544844) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 8707746009480191049784) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 900822184887795736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436465229) (lf 1144050653250650176) (lf 5436465229) (lf 5436465229)) (node (lf 110620845065368920025317422) (lf 1044931880103510030) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 13086752792) (lf 1204243) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 113261241024556) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288981) (lf 14161313828) (lf 6510288981) (lf 6510288981)) (node (lf 9298276040563618513108) (lf 8707800041680603316260) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1026913085091496068) (lf 14228414548) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55531042086981) (lf 139646433230894) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 6272640657369000624136) (lf 7852597349) (lf 7852597349)) (node (lf 9372081034555501134010) (lf 1062947380406353970) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 102815948431499) (lf 927853686511222860) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181295691) (lf 138554572243056) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063144) (lf 93467883945996) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522841) (lf 8781587031169715273788) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 129755526299716) (lf 1138823)) (node (lf 11068532865973856010252) (lf 139651063988320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827885064449117683724) (lf 927841585239539766) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 8707718963693170966540) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091763) (lf 138546787385368) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595529) (lf 1135019264605683788) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662171728) (lf 8707908115977032499214) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1237139) (lf 878301994438541356) (lf 1237139) (lf 1237139)) (node (lf 1423172670715281452) (lf 16107044910) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 614427) (lf 1044951124644003900) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 11812519974) (lf 17114783987) (lf 17114783987))) (node (node (lf 31338833174565) (lf 107214598045750) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 12483035194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 103363220307976) (lf 7449944167) (lf 7449944167)) (node (lf 139104597409980) (lf 936856486444400708) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 94564442800152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 918836585008037946) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091621) (lf 8781316789903305113614) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167751181) (lf 3375481) (lf 5167751181) (lf 5167751181)) (node (lf 9076626847213796245654) (lf 136350717116456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 9372026969911710318676) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367650955440) (lf 129752305074196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1548437) (lf 13086752814) (lf 1548437) (lf 1548437)) (node (lf 69823350956079) (lf 1135009369000722478) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 15570108499) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905641238745) (lf 855780697632653354) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128104984289447) (lf 107214866743354) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 13422559304) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642341) (lf 7674485122781442850828) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162371) (lf 7674674294856513683506) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 13825064984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 1135019264605519936) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 792727002435371022) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 16644513974) (lf 954855486422417448) (lf 16644513974) (lf 16644513974)) (node (lf 1777875) (lf 14161117196) (lf 1777875) (lf 1777875)) (node (lf 68727329300565) (lf 1062946280089419812) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1466531) (lf 12482797626) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 1135019264605519918) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990887) (lf 6051171642093026263048) (lf 1990887) (lf 1990887)) (node (lf 8523833451) (lf 107763548586026) (lf 8523833451) (lf 8523833451))) (node (node (lf 8560118005452542083208) (lf 138546787147840) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013001) (lf 138552290541646) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915945) (lf 7674593209172499939340) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440913) (lf 8781587028970692018232) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1677795335) (lf 3514795) (lf 1677795335) (lf 1677795335)) (node (lf 133602945163411) (lf 136347495432216) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192783) (lf 8855355999663247949896) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 6789203537927871021070) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422740499) (lf 10939531288) (lf 3422740499) (lf 3422740499)) (node (lf 138001394393267) (lf 136350985551916) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288969) (lf 116011094638652) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980628) (lf 8781695104366632828964) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 56628540203047) (lf 786499) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 102266795671606) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 792727002032717832) (lf 7315693637) (lf 7315693637)) (node (lf 68727329366077) (lf 936849889374634040) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1053944578930204834) (lf 1117004870861127756) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772278987) (lf 139654889193596) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 882802293383659532) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 127555966140476) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 127557308317776) (lf 1204363)) (node (lf 95119232770189) (lf 1135043458626453624) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 1144014369366736950) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 8707800028486463782924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 105015777091751) (lf 94569274638376) (lf 105015777091751) (lf 105015777091751)) (node (lf 131955422773448) (lf 954876377143345230) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107217) (lf 129751902421006) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159239) (lf 1080971124496269356) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465900) (lf 100059853537326) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056403) (lf 14161510460) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 107763280150566) (lf 16577781943) (lf 16577781943))) (node (node (lf 57728185999399) (lf 954870335600754742) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 139650460008506) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 8781587002582412951560) (lf 16040927463) (lf 16040927463)) (node (lf 14093884496544365527102) (lf 13154779204) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743847) (lf 4295344152) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197523471) (lf 9371900854828492554298) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091565) (lf 7010501416418004992014) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3473785) (lf 11610988677) (lf 11610988677)) (node (lf 35737953558569) (lf 819747497601056808) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098997070630109380) (lf 1144050653250650208) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332147) (lf 91270471270436) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237135) (lf 13087014958) (lf 1237135) (lf 1237135)) (node (lf 69823216672815) (lf 6442975278) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315920) (lf 15973638254) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1121531563521933528) (lf 1071953479746830378) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 97318121808009) (lf 1144016570873266234) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 139651399532616) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 78074720927756) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 107764085456946) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 16107577516) (lf 16643981336) (lf 16107577516) (lf 16107577516)) (node (lf 936862535504150670) (lf 1144027563506122816) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856700463) (lf 8707628892800135020558) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5435940873) (lf 13086605347) (lf 5435940873) (lf 5435940873)) (node (lf 34638710399027) (lf 11543101484) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728711) (lf 14161133582) (lf 1728711) (lf 1728711)) (node (lf 13724936103172250566740) (lf 101166076067876) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88255274378863047984037892) (lf 548928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 1117005965339246638) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 7674485120582419595272) (lf 1925315) (lf 1925315)) (node (lf 16980599027) (lf 8707908131370195288106) (lf 16980599027) (lf 16980599027))) (node (node (lf 32438747504683) (lf 918844288233209928) (lf 32438747504683) (lf 32438747504683)) (node (lf 7969930299079227113608) (lf 136353669906516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 792727002301153292) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195157) (lf 129754720993336) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4899151881) (lf 3228003) (lf 4899151881) (lf 4899151881)) (node (lf 1089971177395601554) (lf 1117002666804314136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 954873078608461896) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 8781478919489890746382) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 945853788350218387) (lf 139651063988248) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 138001528610987) (lf 7527172396562072010796) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 127557510234216) (lf 5973286937) (lf 5973286937)) (node (lf 8523817079) (lf 130852890460196) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120682653817520134) (lf 16107044931) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907571875973) (lf 113261912113206) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 846773496096194568) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050675216444) (lf 12349472824) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1417261) (lf 1080980471888609364) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 918834384642506806) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1071953477733564428) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 134153036005436) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155659) (lf 3195179) (lf 129755123646526) (lf 155659)) (node (lf 59927477723179) (lf 131954482479200) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388872717) (lf 1144014369366474806) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 7674674273965792755724) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111941) (lf 3228009) (lf 110512261111941) (lf 110512261111941)) (node (lf 34638441930791) (lf 1144026463994478616) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192777) (lf 1135017065582428232) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 8560145012202737745934) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1243039678253408260) (lf 1135014319756378152) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1126003273486450858) (lf 12482723886) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 136354006204616) (lf 14161428530) (lf 136354006204616) (lf 136354006204616)) (node (lf 8523800679) (lf 828759099599945766) (lf 8523800679) (lf 8523800679))) (node (node (lf 127005875298439) (lf 16644595832) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 138550679928886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1062946278210371592) (lf 16443613413) (lf 16443613413)) (node (lf 139105067245757) (lf 1071960077219250236) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 819747494782369816) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 102261024358458) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 9003056020057410568204) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841255) (lf 11274813480) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 1135020364117311566) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 1062946279015677972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573011789929414664) (lf 1335342) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138551150198956) (lf 1135007169977434158) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389402717) (lf 14161576004) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164312) (lf 127554489745446) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728185999369) (lf 1144021519950659638) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 786496) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 129751499767816) (lf 16040911047) (lf 16040911047)) (node (lf 140204578824383) (lf 1062977067220303976) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 138546786975768) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 9372062984415078187066) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 792724803412082702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3154239499) (lf 3375485) (lf 3154239499) (lf 3154239499)) (node (lf 35737953443865) (lf 92365419708456) (lf 35737953443865) (lf 35737953443865)) (node (lf 974937) (lf 950362884595482632) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 8560054952304818077732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 139651063988270) (lf 303139) (lf 303139)) (node (lf 139650796044470) (lf 918844280247222318) (lf 139650796044470) (lf 139650796044470)) (node (lf 106994141370981130044981282) (lf 6272523563778688778248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121530463204868280) (lf 101166478721066) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 101716705222793) (lf 116561319460928) (lf 101716705222793) (lf 101716705222793)) (node (lf 119311039013061) (lf 136353133035596) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 7231862344203410636812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178765) (lf 103366441533496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 10134610055) (lf 10134610055)) (node (lf 63225878437907) (lf 1116992771199516696) (lf 63225878437907) (lf 63225878437907)) (node (lf 44535523156041) (lf 139646433230912) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 855780695753605134) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 149538950201356) (lf 1597464) (lf 149538950201356) (lf 149538950201356)) (node (lf 33539064422427) (lf 11543248940) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023575) (lf 116010289233956) (lf 2023575) (lf 2023575)) (node (lf 139104933028053) (lf 8707718976887310499876) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 774711505958748292) (lf 13691543628) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 131948912312366) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17114816699) (lf 130853293113386) (lf 17114816699) (lf 17114816699))) (node (node (lf 90068884532267570048622626) (lf 1117002671837872200) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1663051) (lf 16912449632) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 8560054939110678544396) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408153) (lf 107764756545596) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 114362363281476) (lf 1204357)) (node (lf 59926403915789) (lf 138546787385411) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 918834385984782390) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 8707709956493916209164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109962438189190) (lf 3195245) (lf 109962438189190) (lf 109962438189190)) (node (lf 93696104730989123407855654) (lf 1117009263874179096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901350691461298487368) (lf 8855365009061525962828) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856913489) (lf 8707800029585975410702) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 13825065006) (lf 68723839311931) (lf 68723839311931)) (node (lf 778315) (lf 14161477688) (lf 778315) (lf 778315)) (node (lf 17114800375) (lf 1044931881714122790) (lf 17114800375) (lf 17114800375))) (node (node (lf 8486322021408760414342) (lf 17047249022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 112162668904506) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 7674674271766769500168) (lf 16443547813) (lf 16443547813)) (node (lf 139105000128700) (lf 1044939578966605886) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 134156391448686) (lf 2483101701)) (node (lf 130303739076749) (lf 1144006672784883736) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697860) (lf 8855337977568157040698) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127639757) (lf 130851279847436) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167489035) (lf 3309941) (lf 5167489035) (lf 5167489035)) (node (lf 7010591510958326464662) (lf 116559507521576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 1117009263874277460) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587504) (lf 8781587009179482718228) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959644171) (lf 102265520603182) (lf 3959644171) (lf 3959644171)) (node (lf 69823350956091) (lf 954865381221548078) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 14161674320) (lf 794719) (lf 794719)) (node (lf 136905775554793) (lf 134151559610406) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128104447402149) (lf 918841538850160698) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 17046683712) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 6124958620587021942796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 140204511707326) (lf 15839133804) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585039) (lf 524312) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967751) (lf 927853678659469376) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368015970476) (lf 8707610878401625505806) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5301985295) (lf 3359103) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297257) (lf 900812290893873192) (lf 136901614297257) (lf 136901614297257)) (node (lf 581655) (lf 116010289037324) (lf 581655) (lf 581655)) (node (lf 68727329415253) (lf 846773497975242788) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351843) (lf 13087719478) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 927853678659469358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163)) (node (lf 8389615723) (lf 103365502009386) (lf 8389615723) (lf 8389615723))) (node (node (lf 6789194545579406164104) (lf 136350381572160) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 13825212494) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 90169349013516) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293455) (lf 107764488110136) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 102261024309272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412361) (lf 1144052852273938496) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 1062946278613024782) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1543675923) (lf 109964249595928) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 116559775957036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 116010289250342) (lf 5973385289) (lf 5973385289)) (node (lf 1135043461982863588) (lf 8781587017975575740452) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1026915284114751620) (lf 14228676692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 1135039055815114798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 792724803009429512) (lf 7047258181) (lf 7047258181)) (node (lf 2072701) (lf 11946819634) (lf 2072701) (lf 2072701))) (node (node (lf 129205167038635) (lf 112163273048140) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214411) (lf 139654083887216) (lf 13893214411) (lf 13893214411)) (node (lf 8855486620552901755048) (lf 828759097855115276) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293467) (lf 114361826410556) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 130855037943876) (lf 1204359)) (node (lf 97318390292645) (lf 1117024662070427760) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 954863183003811894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722662989) (lf 104463000387596) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1812045835) (lf 3162479) (lf 1812045835) (lf 1812045835)) (node (lf 101717107957927) (lf 139646433230872) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579145) (lf 1144026463994642508) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662138960) (lf 8781695092272004923406) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12282159251) (lf 837764099630121004) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656265465914) (lf 16643981358) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1007643) (lf 1062965523153518652) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 101166210285606) (lf 16577880247) (lf 16577880247))) (node (node (lf 22542605918217) (lf 900827140072210486) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 131953878499386) (lf 13893181639) (lf 13893181639)) (node (lf 7047274567) (lf 104462731952136) (lf 7047274567) (lf 7047274567)) (node (lf 2089087) (lf 1044942877501489220) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 1116987273641295896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027648652) (lf 9298077849736501100602) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057823949) (lf 6125057700878335901710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651826838) (lf 138549740404776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 1117024657037197408) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085497268139327664) (lf 130851816718356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1548429) (lf 109964249595950) (lf 1548429) (lf 1548429)) (node (lf 34638576148527) (lf 1144016568389681198) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600517712) (lf 15570985064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905641238713) (lf 936845490925469738) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101716168335497) (lf 1080971125435793466) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 131954818023496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 8559928838321111941132) (lf 62129454227529) (lf 62129454227529)) (node (lf 3252619) (lf 101167015591986) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 1006706695) (lf 1006706695)) (node (lf 132503030833321) (lf 14227767320) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405532717199) (lf 113256140750912) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856929839) (lf 6789167509130851991566) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 113259295359110) (lf 3473791) (lf 113259295359110) (lf 113259295359110)) (node (lf 136351858475176) (lf 1116985074618466344) (lf 136351858475176) (lf 136351858475176)) (node (lf 1777863) (lf 96766553382926) (lf 1777863) (lf 1777863)) (node (lf 13724936103172250681444) (lf 1071953479344177188) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1351717) (lf 13087752250) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1144026463994478638) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 6124958618387998687240) (lf 1892547) (lf 1892547)) (node (lf 8523833403) (lf 8707800044979138199594) (lf 8523833403) (lf 8523833403))) (node (node (lf 8560118009301034123400) (lf 138551552344128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 139651802185806) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 8560036924712169029644) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457297) (lf 9002947957855609290808) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677795333) (lf 3539297) (lf 1677795333) (lf 1677795333)) (node (lf 133603213598867) (lf 139646432968728) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223439) (lf 9298077857433082495048) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735759) (lf 97866064740366) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 13087014936) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393259) (lf 138550008840236) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120967257) (lf 116011228856382) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982748884) (lf 127554355527716) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 88858040197222780681601030) (lf 1597536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 12214337590) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 8781415865796572561416) (lf 7315693605) (lf 7315693605)) (node (lf 68727329235005) (lf 1044936280431722552) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1053936882281627786) (lf 1135019269370642508) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 7379535399074901999670) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 936845488912203788) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 8781713131959281877052) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 129756331606096) (lf 1335435)) (node (lf 130303739125925) (lf 1144050657881211000) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 9372062982216054931510) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792429613) (lf 8781587004781436207116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091735) (lf 11274666024) (lf 105015777091735) (lf 105015777091735)) (node (lf 131955422757064) (lf 8855392031758801862734) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107185) (lf 134149948997646) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759301641) (lf 1116999921515298860) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107373) (lf 900819985864507438) (lf 12685107373) (lf 12685107373)) (node (lf 2056395) (lf 12617244732) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363702) (lf 8781587019075087368230) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 57727112241161) (lf 100066497658934) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 13422362688) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 114358336749576) (lf 16577798375) (lf 16577798375)) (node (lf 14093884494345342271550) (lf 1044949474571255888) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 109955994992664) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 1116994970223116346) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 7674584203072756809742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758472325) (lf 3506553) (lf 13758472325) (lf 13758472325)) (node (lf 35737953558553) (lf 9150404808059149271080) (lf 35737953558553) (lf 35737953558553)) (node (lf 972894631594852500) (lf 1144052852273938528) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662515) (lf 792727003911766052) (lf 16443662515) (lf 16443662515))) (node (node (lf 1564823) (lf 131954482479150) (lf 1564823) (lf 1564823)) (node (lf 12819325111) (lf 131948912050222) (lf 12819325111) (lf 12819325111)) (node (lf 843877) (lf 16376291444) (lf 843877) (lf 843877)) (node (lf 1121531563521933496) (lf 11812552746) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 128104984289445) (lf 1144021520219095098) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 113263388508236) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 6272631652368769122316) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 114361155321906) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (node (lf 16107577512) (lf 16912449560) (lf 16107577512) (lf 16107577512)) (node (lf 1071971074416656526) (lf 116554675683392) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69826438324303) (lf 8781415869095107444750) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435924489) (lf 107213926793240) (lf 5435924489) (lf 5435924489)) (node (lf 34638710399019) (lf 837764092583591980) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023635) (lf 116010289102868) (lf 2023635) (lf 2023635)) (node (lf 139104933028083) (lf 7674692301558441803812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10773348921001831055364) (lf 1597504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1614019) (lf 1135020364117164078) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 8559928836122088685576) (lf 1925283) (lf 1925283)) (node (lf 16980599019) (lf 8781695107665167712298) (lf 16980599019) (lf 16980599019))) (node (node (lf 58827831877675) (lf 927851487487967304) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 138552693194836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 6789167508031340363788) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277077) (lf 130854232637496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 4899282953) (lf 4899282953)) (node (lf 1089973376418857106) (lf 1135017065582231576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436448841) (lf 9150539933640156676168) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374758) (lf 9002839848374808018958) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1220629) (lf 92369916002344) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 918828888426643500) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 129756533489772) (lf 8120901657) (lf 8120901657)) (node (lf 8121147495) (lf 134151425392676) (lf 8121147495) (lf 8121147495))) (node (node (lf 88859811120685952352403462) (lf 16107724912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 116560447045686) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 855780695350951944) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050138345532) (lf 882808892869345340) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 33538124898341) (lf 1117009268907638868) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 954863182198341686) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 11812306956) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 107764890763326) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p39384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c3d951a38f92221c2e351a1894613028cfc375097946762bf864aa337128c25e519990ea21ca8cbc0f904f1024608c839b09d1023e047800b012146563b3875b064d459e2ec9166a3270afc1a950fd8b3a15fc87e5191910a171a8c7c07d0769462e38786df0dca1d6c8c5518d8ea20c3c3be518b8f56462633786730acd216e299885a8fcf13cc25087e6903f20ec40f5187a0820d3c8c2c873230721d441b51818a0a178c3a2517f90d645f646888cea2f71d848bcc63b0f2145de299870906661e6a8bac79b22e7233c468882f069d216e293915b10b6232426388cb10da14e28b8c39707c545be833877ca2db232c464485d917621728b5c4a109da12cc834904090b714cc3a5915b0f36232446588d28fcf12cc094885b11961f9a8b4c77d0a72419e83388c8a2cf1c3c2e685670eca19bc3d5516589461ba48368566a2c71b7c3728566a2c31ca48afc87310ea22fa8aec8d1105d456e3a5877ca2b30fe429051578a061d020aec03d02b9455628084bea2a70dd425f5151859613fc095514f813e42628a6c5ad0b5613a28a5c6090cfd44963b388b38e361eb2458c1510b5a22ca169c15105a60a9427485ad22490b4e0a8818b05a61c4445851498abe154c031818ca28f22fc3f5c8750fd5451640a87f0a28715fc2f651418afe193289fc4bb0de544f6301809f044207e2891c2870b36448a878c59d03a91fd687887f4a277141427451398bfe446289bc60303e944d6353857f0b4606d42f6513382aa0a9c2d181b5031543660aa90d8a26317f411c48078bf6091c04d81e88ffb168c0da90de8a7f017411f81470ffa05ec29f854302b6447c89547fd828e1ff43ff88c3118a1fc4403815b0a8244aa897c06709d120a644d8828a25b167433f512b813608fc0f451298e26449e28285e90e854496037818ca247051c0ca824b02f1448605181f6a23f20143f8511d82aa1afc13e484590d2211288dd0d70fe105860a38160a2331094290511787320f8a211c4230a4144562cc85c6a227086404f81f2a20b1a2c88250e98d1643a2888c39b004d443e04c80b6a21b0d642568370a217055400b827ca21305542a9855b0322005c14041e78bf6079a883c155002a00740c88555050144162fb8624a2071a2432451018d1217b287fc50109d143f634d85eea1f700d4838c1470ae20582459c06f031d22c62d684e88f7f013c83847478f7e22c239fc73f09b21d1a443c8b3110d43e62fe864aa1ef20243db9096a1eb156c33f47b58f6a0022879c58b0c9543c64598826a1df182c29050ed916622421c5c35f085a0e2a1b9c3590af212b41b95031829e40c2875c4210a41205646188148fdb04ac3e1c7c30fd922be28f84328f7b1b6c08287bd115d43a62fb859521d105b60a7816ca1d318942a3888d118621e20b6c58502d9439e2c590e5829e05b2871c35f0715438603784e89087210c456c89b1159437e034818ca1bb06240c580150aa607ea86dc58f02d3053c0b450d981f242aa44ac7bf1129435e46187fca1ab053c028859102d9200644686268f6f1edc40048818a8e1efc44050d388ae1482868c649219f17fc3008520a19b159c01381870ace009c38e90cb823a0ada864c6bf0ddd431e3ff88c5100d42e60d4814f218e05ac2a4854b2171431e005800d031a154c0fb50c58c0607da0b7c14f001a05ba861c805104943060a7816ea17f0d7c0288591070d1f861af80510b220e223dec7bd0fc142f60a7858502d142ee45588059186201240bc7ff118a205a85cc18d002a07da85bc4db056d42d61f98432a16702dc44987cb90d21f2a858c501098142be3e490ad91662102855c6bf04fd42a604c8209016d059e0a78166a14f053c028859102d5429644890a391661fd2850c5770072058284fc60d014e07e284ec7c7016d21f63db887d0a8d426e05190998c1207da329c80511862232327c64f0a96194a84bc14b00ba08fc0bd50958d7e1bca513c2c905820b2c51350939fb23fbc1a49002a11b4234814509194ba01f45dc508f80b216640bd508da05a1a2c817508b8bd606fc2bf8238a113029c2905087814a1482842c0a30c0607ea841c353109b22e445d88328be7229442645f18be615242f850818292051c0a58eb8a0ff0f341de84e8a0fb1824340507b8f521a0a83cc60b03ed41de7bb86911ef141d6836867ca0e70c1c1f2c76b0ed2159a1efc3e509ae0f7a838c35f097616341c5506f829e16440b7506d8c0e1814290506b87ea14843028462a0d321b42e5c8cb10b517262e5853f0b91419e465886c88270fa4209506587ee118a831c14f02a2075242bc4e90f4a14823e0c7c110ad132e26884cb0f3541861cb83ef0922117282fc39708c141763b387aea0b71d843c9505987de10ba82bc7670d8a09fa82acd6f1af606746c246858c1207ea341c6850aa61a0a829c1f70c1641463068520a09f17e4312504d8b2a17ec336504b822a0512320c5810bd518be31786410acd412631886430acd411e4c389830acd411627f82c50e51410e347868d1fe1410629784ed0a4614e281fc525090614ea81eca5d17560afc5c2503b8a4a120c20950398a5e123427c853ca06f14942978483206b13e429a503381421482818c04d02dd079e0a5824505be079a6e3c0f904f9359e0a3815c9a97359c01a802f1a95359e6e3802b1acd) (ReplayFast.packedGroup 6 0x1b448225247a47204aa837c05120dd48e68d992388e5b16e4396523990de14f28f1c86b0a79460e3b091828767212c43285b90766133439551bb8cee46e63ad87aaa2d748e43d5516587d210fa89bc74306ca16c41d9512b8a261dfa882c65b067a1e7a86ec41d0a4142862f483dea11f1c4c3a1508b872e0f6a829c2c3248d40fe0208045097d019603284e891a30dfc8cd48cb822e009a462c5cd2375230e37091649177422c2f844bd894612f245cc52f207d22960a99052913b1c248f1489b8a4645aa44bc04920dd218624a8860911f14bc8dc415d8afa0572445c151226d21fe0a990dc90f715ac882487982a644da43ac149225521a60cf908e8f37051c8504177829205da29ec52f0a7909b60a6826c84d70534135426f829a09ba134c14d04d105ee0a4817a82ff05240bf4179829205e20f4c14b03d107960a581e483d7052c0f5436f86b20dba1b8c35906e1056e0a3815a888314c422044b3894212ca257c4a1095d14ee297853a8a6714cc3cd479d8a661e723ccc5330f311e8629987a0888f14c422344458a62111221fc531087d110e298844282bf051c0af4159828e05623ecc8750fb11ee646287b8907f231441f47dd918a1f723f9c8c50fe5219e462888e90a3229442847d7914a1f5a269c8bb09a5219645d88b8909f232c427480f9196203a28cc8d10a312086468882090232344408482d905a2272424c82d1115211e4168846872b21a41ca413190d204c23e7c8690f9d1f1643487c48227226c08947df91361f7a2a3c8c30a8d1ed646187b48fdf230c44b454790f2151a3f1c87f0a8d1ee643d85468a33219c28c44d390ca134a1cac849072904c63f7813082271f8c08940098f72002292dc59902fb05240be45358a5e14d292cc4f90a6f14bc29b519f8a02467a3cfc5330f3d41163809044a32f05548cb5155894645521b9c03b06e5201e0a58806a243054c8905129859e44a286fc15121bd453e0a9914ea10b054c84250958b1e4252855c1552155495e2d4907ca0f3054c83c505782aa415a342c1530d090e0e1af838287130d7c1c446c7894e1b1a07ec4a901f905ae0a7816a831f05440c7419182a206420f9c15303e506360a8818c831705440c5418982a20622261c4a3098512fe25184be87f70d8c1fd438586be0e121c3c35f070d0e8e1b083a283f7054c0fd41f582a607d20fcc15303f107de0a981f684ff055413f428182aa0a0213ec15504f909e60aa827884f7055413d4dc782aa371a92ac33f23bd47a63ad91e8a27b054c89e47fd82a21ff284fc153213d42e610b90b8a4a71d0439f91ef0e1a46ea928c5050bc61d0a927c39909d149362408619203d492e1f48410a493005c0865247822240d627c852f025646d481a47ed89f21fb48205245a44a47c41c3524387de10ca3f6c7ed10ed4906282923f8bc61cf245ac8b50e5148f601f8088a477044414951eb89461bac8f552398dd61b8c8c452378eb622ca91ac62923a548ce1cb84e8a4630cfc08d82b2a1db12b46814841a1da210241dc83b119948be364873ea45b16142f745398a5e14e2906c46f241948ae426834ca45346cc0955227a2ba0d4a912c75f0eba159a425c8bb1095488e8da8124a43f18d490f522189fa04aa3f4c7e9117620cc1a7521f8c52159a8ecc5330eae4762467c8d10a66233c3cd521da2be1caa90dc2bb0e8148663ab853306721c243cd5217895213a290ac7010e55484e308879091670d1445944b1894212c225ec4bd233e0de432651fda3fa0d52908c07f1b15483e28d84e8a41b0e3c1db520b90a61f42260c5030981482638787408f77002443487baa133054c84c5207834e35aa430c397235120ee43a88608fb720ec3ed5205858e28c23ead1b30fa9214e4688852a18b14cc37e9204825b054c8624125825a132409251e3867a478a902c65b0d2e1e7c901d17d113d480619a8adca3ff206c41751fd825247ee8d988328983128c26051f98992131c149519f8946467a8a9c4a322a547de43b91f590720d52451c8a5114547ce26d84e70e8147c631d878ca3df1c442e6873ca3db3c0472382471e2547ae1bc84bca3d31c3c3d6509b8e36426c8d251e7866a0d4a8f2c79523ca1d02260c6e70981415678781a720a9479631a8629235d478e0b982929193125482f481391ae229440942b1856223228f0d16d1061426e3b383412136477a45bc4ff116d45d62999174a3bf046c0a251dd87de1482071c0c50156038a8e5c52f0a4e1d2c8e548b78252451c39442b1919622da157c2af09ce0ac28e0d1c10e4d476e187834ea24b0d0489251d98dfa0cbc8ba51d7a2ba0d428b4c52f09ee149c8b450b1894642c2411c8cb1045206e468881aa3ab22dc39448b5a2fa22d2431c8d110c6134a8e9c7150e32159a8e8d18506a5460e1918302907320ec41c487390e60c3c8c151cf91ae21564528854a39b01f409551cb8f3645fc29c509ba1360c128e4c4fb0b721caa29ac4f5090e14d28e3c4a70a4147162d185eea3871d743c751c1899a0eda8ddc5d92376159a8dfc4cf024d46f603e8126a37718a43af878ca37313d42448536903b22ec40e51b7825246d643791b391761fa28d8c619205946be388870d0acd46b63b083230f1d460e8c1834ea3570ccc8b9d17322ed45768ae88cea35319dc22d51a78eca1d8c2b351a58ece)) (q (ReplayFast.packedGroup 6 0x451aa1cc513087d4e8e38093a2a86f161c37754358dde163425f5433a29a0642a18d04b028a139408c845d285f0fdc013542d88c250ae2728144a8532f0ca13c50122a5509628083e2a84703f4013542183ee182430186b2a83f15f41b8941da69e057aa0dc047009612fa8b5c75b246a45aa980c30526020c02a0cd1d30f614f0602493c0a82f1d443be53d5813a035a3f1c48927a9144624a86770d69016e28883e907d6218c3f1805b072950562a6827aa8271714a08c8490ff5503e3ab88cea81b147c217540b8ae2359c88d817aa813156c37954078e12472aa02c7090521500e9a7836ea2c3458429c54018c8e1e429ffc45309354ff623493fb87d2110a9fcc761060549fe32c879e9943046493f4b65994219745b253f78caa1eaa9fac6190ea21dfa9f9c07307b94fc61fd852090a314a41b38850a7df1d943d953eda1461f229f5c6210efd4fa6118908504754f9e3688bd8a7cb4f949f38f33041637729f3c1ff040237c29f2cecf1b82081475f53e383fe080c7c253e18aaa1bca924c00b24914f7e02693dd8b1e43029edc65b20114f66006801d02192a3627b8a8ca7af013c87153d580fa40d29e9c50b0a714f463cf93cfa2fe14da546c4f109fe2a329e6c52909654f2e2d0859f09d14f2629184b2951f2a3c27c8caea78f213c20b53838b024e0a9e2c49108614f0e0ff8f3e863b1fd418e48cf919e14da9e0c58b045e43029dfd1b7206d4ef60888128a77703e408653b9a36a14e29dbc36709614ed639493b3a2be14da9d8c4ff10ca46cc39584d102514ebe3618dc6a75b1afc6e35079860641e418053ab801a07da9d4c7610f220c1c9d3c22102594e960f78566903f207c46d53a3822222da9d0c70117114e7e44087faa73b0e5c24a83e2a737123429d539986f6042c8aa5397900a07a29cac63b20b1233e467886aa72718ec217539190de41029c7c6d10e514e3628285e307b549963649264a71701ec07453898cb61e7a9c3c65b0d2d4e160518026a70715fc3ca50f38c0643ca9c0c757067614ca9bed37d0f294dfe04f81f68fcb206c3f2523d80c648f29bec6a70e7d2bf6241848915f94dee6e3827d0276007400780c2a4bb49748af9040a6f301fc074537790ee1f6c0745375871e033c22253738a4614da9b8c4e70289451e03e85b9228d4dbe19d92dca6db469c3d5536b8a420c149b4c60d014e07da9b3c04921814d9637e8728a6c7175c2f08566a6c3161c9afc5fd0acd4d763f1884506dd4d6e3b38302a6b302ec09d509d8f6a42729abc5e90e8944e61f88431227210ba9aac61915d5414e03d9052a6a70dbc9a8c161269f211c3fd534d9f3a12b4754534b8bca1cfa9a4c67b0cf2159a9a3c589070d4d161d184e8a687197434a4851895e214420c534186ca10d243ec87d104d4cfe2aa86eea67b16341c1533b87e610d299cd1990a714cde35e86eea66b18ec31a8386a6671d9c3d95331a60604ea997c39708b518be31792250f194cb62898416a6572334994d1990a7548d631a9234a64f0e3c8b253258a4613b423d836725054c8e1c4858908654c8697a8792a0b3124c82c48018a8e200298fc75b263b1c3c3d5531b84e61b1a98cc70924f5177e2ef8566a62f0fbc23153158b22438a989c63b092e02ec85a531190aa21c2987c46922c94c361cb849aa61745f4429874b0cb21e642668444a61319543d953078bfa1932982c59d0d014c0e0258386a6031b146e3483b90761de2965d2cb11ad0ee642583b8a5ff125495552fd90960eda97dc84b076946fe1dc83b7095a46fa97cc11b0e360d1415952bf89fa1b24261836507724afc1da52f7899e04aa97ac51f08694bce0c1871d0b5d4bc63898744a5df011404552ed8a021ba41bc919aa5d71c6c1a287b2a5d317a42ef8386a5bf0c8c3b092dea5cf017c04552e586864b8e3b387aca5c3489429052df8f221e3c29085870c02193296ec65b0f394b6e3a58798a5b3134439452d789c61d1296ac045007e10da969c5130f314b4681980c2a59f159c966c3f50ce2116a433c86711094b2e42a8442a5931d2c963c6fd0f314b1617f8520a28f4a8c8a39214a587010404552a581764a92960c0a321314afe267872502554af68e987aaa577140c26086e701fe466c09383652573133c1da52b7807e030c00a808aa56b184434a52b38eae4ac637e8532a55f41b422b83faa42b0b1490a52ad85760ada955c39708b94aa632e80cf1d214a9e8f792250f1d4a961f98430a5470444162812aa5431bf48e5529f871e110294ec5c325371ee44425299808a0e128e0c5b923814a5e3789022a52b161c325529387e21482465c11d11954a4629186d1208241a683484aea51f1e24290528da2fe14e242fc4b10b9621b429c485190a2217a945c4cd07694a262258520a50f03142215285888a473c3ce52838962172c43685368f831f044535281a4ee1eca93fc115004d49f637e927b8e9614ca93cc6190d2949de32a8444a4eb13e429e52738b621d0a938c58d070d47561f7845a8def0e3c22246f18dee153437847e789e61b4429584b30fce172c26891d4a4df0fa4220526d8ae2359a935c53720d212ca934c11501f9499e8368680a4cb18443ca42e585ca1462931c75b0f5d49868518158a4bf1eec3f150cb8b060e1a396c18121950ece43283b30e5a0d9436484c2a4bb) (q (ReplayFast.packedGroup 6 0x18443648792aacb0cb432e834d0d2e558e4518834aac30b2c528555f866a489c93e555d869a47843bd47c18cba4fec3e08694aab71bf432d94f3866a53ca9fdc65d27f555668f08350a7ef1be49fb51ff86a647fc148532d8a164cb2aabc27f05715556084810b004d554e30c877a8c27185c30987b8aaa30cbc913952aaa9f0c3c1868af6aa9b13fc165872aaa973b549f18f3aaa932eb43688ba4aa8f0d8425284e8a7e3007425493f0aa8b187434a55439f9e3f742078e0caa830fdc0544f8982aa054415a4f7f9efe3e242568ea4aa7f0f8c1ee953d8b06438aa9dc05f007e0232a9ccf5b1f7e0b847f751cf8f3e473c9fd483b89e220eaa04c54b28114ede29493b6a98b0544a62549b841e526a83bd0771ee94fd629693f4a9fb180ca7e553780820222882c709220949ae291926aa8eb15c4a3a4a8f951a2a3a948c4ed2521485627f9214a54713fc95145178b1a145aa9ac74b22ed54ce0d9923ca28716748a1548787ee521aa2ec04328b954c605181f282bb051c0ae488b8436222a889c153222554be10d8878aa5b1b0c2ad85550d021b143d9528389da148c94151eb8a0247aaa95c757065e4ac2a1cc65928721e72a17c46108be0e7ca1755298a6a121c43888a30d31549e38c8715234e46243d750ff894643faa92c4a3255f148405292aeaa4701f4074551586be15842a79514a9270fa4a4955218e1e13a2a8fc30f27e95476196832b1259248627c84f313f5246648c892113ee187450c551b92de1b444c5491d8a06466a48cc9190c32188448e491993e2186c48c5519818210d2a8bc6d12051246e48d89230cb22472a8ac6ef2335544e3b6852090771b4441d50478a9e15842ae8557208d544637e940eaa1f06f40b5493faa1e286c333893eaa1f197432c8946a8e351c4503550d82ae370c1068dca90a311fc428550ba8be08caa84c363094a4e4e3b0852093db124c9c949df88ca4e349c989ed08d211ec4ef49ed93da11bc4ee539386be0d8c9c955078a12110aa82c75b278f0d8c25285209e1f149423483e9278e4dca769c36306c246a26b2cd651b0a3b4c0cb8f0ea71b0d7c1b0938caa0706fca7555018a0612faa7fc11b056d53f610d864ca9f727e44f58367140949e6165943a907714ac41d84b2a117121493c4783892a422a28bc4bb07110bbe37391ac85db0bbc28b82ec8bbf17542ef477b8ef6142c3c154f98c361a521c5c04b0b120e2a4a1c943128a159aa7bc15502a60c1a9d3c09f274d21a60a48868a28b451413754f580c60222a79c35322ba1e7aa78c15303f21574013546f809251baa77d4dd02bd53b604f81f2a9d71614a74c04902d5539e8fb9040a9cb168c0c554e38d7209ba358c6550d6153862c281c5008605aaa6fc7ef110553763e287f8a9b7154c32654d987ae0232a6bc5f903d1194e3298806a9ab19645af4cab8cce32aaa69c5a903154e5e2fd8241272d53460348188a99f17dc31354cd88764132a65c0630311532603194c78b460632172d11b296d0b8e17182e4a98b063400d8566a9870164a5a54c18366018ca5fc5a9031952f6121809b03d152ee02c817ca97316542e254b780ba0934a5ac59b02f552ce344948ea96318cc2b354afa12e431c40354a98c1252a2a56c0a30d09131629d853d0a121314220537389da4dcaa55c4770a7952a62d48686a94f05eca52c5c51092200aa51c6890d0552862d490de851f00d40ac428d851e1344146549f805e359aa4ec60304364482a4dc5772932429431354138b2a15c4a099499806a359aa4bc3cb217d5256333879ca9270e3c2378440a923197423a8442a91f17f4324548d8a061b9c8cd548b8cea0e7422d548987de124c31b837f085d521e06980a8a90b1954231548387a2160c022838890a313bc42854818afe161c39e547f89ea11bc29b547d849a3c32a3dc4f5287951e627a853ca1d315ac874536f8eae4dbaa3bc0c1027510fe46b88d910aa466421f84c50a6d519e6f88ecf041e3e12a2fc1f503f6027c11d5441808a160c1e883869e9b180c2c5821f0c993b2627b8ec90a793b8e45188709d9351044384ec1874a17aa6b7c5890b1a1e526b2cd65034a06646b74e0f9c1e3e2a6b2d45f1ac9383e76c820b1bfd37a67c18ed303fe3ce26f0cde11d9637b41058f4e9bc3378410281ff1b9d3786a338ee49b8737a47078de10406370a707c2091d8137a67078ee304023d326e5cdcb040a082c7644dcb9bd207fc6e554758332056a8a1c69b228551ce3ad8790a8e3282c2dc89e2a8df162c0b5546da1460582a35c2e11ea549ae276926aa8d31f6c43b54679c2208047a74ec1841e3b02a32c12101d54ece9d9872aa8c72c4c0ee8b94a8c318240fa545f833e3aeaa2ec1bd02cd40c62c59030a8b7162c0b44a8389061234541545989ee14e28b5d16b0f21515e31a86eb0f19515622185090a6d514e3d787b10e32469a9cec5e7273951462928536a89f149424085368b2f03540698026872b13e4244807d0a7a46d4951435b86b6165c1ca88890b89513635b84530d5d4a6e94d85c4a89705440a781d2a893013402884bea88f155c2ae8680a88b152c3405443892e18ec35b53a38a4e14945e451538a02467c8a986c901fe4e8aa20c8a30d294d56a20861b26a951065e4943f8c3a2bda9e3d3c710d950f62938536a87713fc094514789fe) (ReplayFast.packedGroup 6 0x456e293915aadc718ec24b842eadc30fbc22f56df8c8e1e4ab6ed045149d5b6e246853cadb30c4430d96d78ea25b5629396592da7419c3bf56d18a4612bab67c25d1f654e3e3a8861b271d5b361f7849308655b2e1898354ad93124ca44836123a9522625183ef0926522ca444381870212fa315c3ef0926522c82c86370c56471ab59c3ef09225aca923c48900fa491ab33d42721b2467a1d9c4f70b725a54243886f2cce0ecab63cfef0eea407a935c0ff24d55b1632a8694ad87138c03856c181fe4a0ab5fc83f11095af6b2c88711146422a8e0c07d23814ad61f784912d7210cc32a92b4ad77186c34c56b987de124499756b787de19ec8e3562587de191c06087910f2a10cc2489624ad6b522c8e3569d8a3e10cc24b96258a3e5a7409d5489a9125892966c49307de522c1cb92cd238e18dc1bb9058a38f159c1f291c6ad670dd4a138133086146a61f7849323515ac61f78860ad5f46b4a8494f72b261e44b5786350aaa129c35f958720e55abe3c8878f0c6a1bcab56c27101f954a62dc95289047208c4694b3f8cce2cfab55c39d09d1568629295a0ad531d6c8bc54578eb6515ca93d5270f59208e41182f0ad4f162487156a5949e0b3455356a382ce435408584c2ad4315dc0ad569f85820b2c532569d886a145e0278516ad3706040385699861a0d42b4bc837233251e2b4ac4870a795a4e9928be0ad230c345ce568f905a200ab46c4bf24e24682b45d339106d5a26026816685930b241658a24ace313dc417883722fa4664b3856879dc61a5a45ac6fd116a54aab42c15502a60c02b41cd6f21c55a060269596a3e31d6c8f8567f871e119c1da567d8b12161c8cd567b8b12192ab3cc5530c9559de2af864aaceb1974129538f86221dfa897c06b225d13c6278938eace700bc0af5671a7a64ac2991d323086159bea3a911b24b522ae2a388aaacdb14acb35c6d1231959a624480eaaccf03fc9d8539f8cae4e7ab32c31306a1598e2be8160a07f40cc1fd405386f640fca0d944900a54c9e2339326acc313dcb2c565f89ba1482aacc52b23191df618787512ab21df2b2ed1852cb157ee9cc95fb2aa9596e31f80c1086559662938538a76b13dc9da51f5a3ea230296cc4c925b1595e22784e8a65b188405a932d27d5595616082cb1495594e1948352a4df11a493756518cee58f2b27c367173d587e1f4961eac9b13c429484aeaaf355e42904b6796ce19dc5ad564baaa22e52b24cdff1b16036473956478e3a493ab22c4a70e2e13a2b21c21d2b3559063df91acac7f0c7c09d563d8e360d04999563b864a564ab1ccbd90da22f9ab1bd1e1069958d6191813aac6701a40e953eb8a5a0c4c9f556318a5a4632b17d1251499204e4098252ac5b0c8c82d5083a1061ca2abcc7672af258ae18296298c1a0feab13c46d082558961f28520ac4755643bf562190720d42b0fc46d08813dce18282191ee50a6614c84e8ac3b2c643688b10ac3713348b2511186c24442b0cc47f01d555de1899576ac2f46cc4198354ac2b0b145bb47c1890a1f02b09c611082958069129600ac2316242bf83daac1f04d48d0426f84de58364198352ac1702e44655609890a02d430e8416abb3232c38d95d8ac0f1d2c3a88c2aab0f4224452481d8e020b0439448178a5a561a137c2cb10ca46cc40e9215208a49e48a8829105261ae4078826f102e21a2b02c6d10ef945ae3b0832322d646b2b01c853088d58063c8878f0dc64122affd5db0a4157f60249596a67f152499f55fb91965762afcc51b08c557de0c8839d0b52118aae4c5492b91544e2b0855d06c6544aafac54f0aae17aaaf9cbf52be31b445f055ef8436193aaf6c22528b94c560289314abd735bc1c147d58faa03a2af4c04d21c9579e30e8698ab4f03e413f5331898642c4ad39330abcb1c7438b9048abc71aec37785490e3d57860c4818b00da4532aefc3cb207e0e1aaeec61d016a37eaaedc0a703f557661cd90fea19b180c0fc441982aa09c48664415882a142420c55d7a78204eaaeac5b92039574e26c84db05695736ae685890a421dac32450cb8792432aae8c3150fea0572ae7c767060957362c486010c91507e01e941eab97180c32455c98aa61922ae3c60303f55716026810cab871dd481255c189b2136c15955bf8d7a1db2adec39b010a0f82addc54b0ab61bbaadcd5a5286d56de35e876d0a964cdaadac05f011156ce113864e83a30744ab881d8ab630864acd55af8b1a56b602590e2ab571c6c3d855a98456193aad3c5870b12130aad2c54d0ab61922ad1c4f109f631f2ad0c3e908d2199c21f879eab3f11a4a28559d8b164302acdc09f018556660f68304ab2f163c872556fa16255ba288c6770a2156561cf8462ab2718f4a395591a8ba3b92a1ac39721fd4af6a1a91a08a232184288851f07ea176c95e558f83ba3cfaac6c0cf1d252fde03e8bf6ab170cec46755878ea2561aac4c62d0acd42de26c90b6ab0f0c449f555858cee1d6c3d592350f21560e08893bea61b0f8498683deab0316249eb557f86ce403a834c47b06ce41a429b51618dfa4582abec45f08c60e5c24f557b8b0e523ea4793ef0c9155e63b39089060955de310877aaaeb44945cb5573a6924ccaab8c063032155be85f84c2aadb120ca28556b89fe04ac39580730b62075aab4c1dd05e112f628084bcaacf)))) (q (q (ReplayFast.packedGroup 6 0x1e7a6a5c0311a9560e631e97deb06f0d0c8f458358afe1922c19c375085d60c6bfa86acb05f3fec7a782411e3160b618797f2ad3b0304b4e582b865a5a62c14d2230a71609e24d919f093960961968adcb0470c3c5f85821a7da02dac0fc4a704fd546ea8d8986add7029406b50afa15e02da81fd03f0a4159e61048ebeace71524b3c5549aa922eaa9f1c57b2ce544ee274906d2dd5410e27e93bc9fef0cd41978ade9fe717bc2f6871322753fa67f990431fd21a2c7f54ff39fda3fcc3488ff69d9f3b3c9f18f32b03b3f1c77281951e31570eae19028a6a700f49a9581b837e42f2c0cd599004d605e338932eb02b00bca5d911b1acd604e17b95868447088ca2e58118082071cada42d385a65782c07c577041e5262965c667019e4b2c3cc580d90a645f48b284cd0f31602e27c91cab01315242d198078dea1d0ab8cd719119960163868dc6b00706d4a635801a0ce5142bffd2350d3e46e296ec74b25b94a8627b92a0affb5a2c1a848ab898e4ce236cc8ab0db1111e2668446aff70c3c196834eaff34a4c2b357f780de0632bfad1670ec64c72be3c52709f25a2cbe357f3865a0d42bf8d18b23595fbe27b928d2a555fb627a84870d32229c8cc9694afd704441628128a3570afc8d557e98dfa0b2c8ba57e79ff23b941018f4eafcb03dc08657e3a7b2492406b57e1864a0972befc76106421e42beec57f0e7d4d761ac935ca1ef43dc43a57db8e1e1ec236ec5790db952f62fc94bc908710141d5836e8dbb12b488688430db95f66256910d10861b62458c4db054622c2169c2a305a556b62c195ac8f3708343cd57d781325f562fc81eaafa7002c87248b19162063c03684e885cb0b940af4dc38406370abe8c015001a02326e5c015001a02226e1c57702c21fc440285f910e936fe6e18dcb0422081c6df57cf8d1a533a39dc73b07a617c2be6c57b0072057abe5c57102bd5f260bd800303d15f1e15f91daa77b0afc9de51cd89fa4732be2c86b22fa4dbabe1cd010a415f06bdb930d093d5efe6ca83ad1fcd5ef61cc83e0af77008400980c2803f007c00880c2af73163498157b78a0a127a397c5810e5e1bbabdac3f508c55ece00b801d01ad5ec6207949aaf5f196496953b389ee4ecabd6d0d521ca16141f057ab890602d4bd4c8b92f4f51a407357a586864b8c82e84e725820512873d0e7046e059a9d0c6fd274114d627b85b90a6a457c39357a382e62ac2bd0cfab0e4a3ecabcfcfab0d1e3e92bcec6bf04f5596e1f784932cb55e6e2b58599075e1a442e257998ade21a4bcbc36f107e1ffabcac1c701115e4e3f9815eaf23028c0fd578f88ee568abbac00d01ad519ea339774af1b0d0cabcc7672af15e2e9579370af13132426783b6af0f1d9c8d292c10609047e27e84cf023e0eda029c50100a55e1630581f8af075c846835781aefe45fca95577f89ee14f2969c85322fa4b4abbec4ff05961ca2bbdc677263d586e8be88530cce586c3cc57798dea54043775777808605b2a33d7771bf6082ca335777841a083c6f857759daa37041089466a68b45349a25773acaa40f2bb8c60b03e95dbe3b083230f215d1e83080c52e8d5db63ad878caed7128c25386f4aed30cd49c455238916548abb3c4892a455d961988352aec71c6c3d952d3888a110c26692d2aec309c414b802702c6074abafd1250e3607ec30587aaa9e7199ca79575d805615ac207975b875a0dbabacc09b03c95d5e10f959caeab4ca488257538666475ca9a51db8656476ab68d1f727354dae191876126d541e605d80c120f1576e32383250f2547c68c591f0ab47149c29d538f8a4e4e3a468c6e90a0623429fdc46b27f54f2627693c8a76f13b4b68531b8e2e4c6a884c4f72b45441e27793b68c1b1834aed450f854e0be4883910903f5016e287805aa37f13f48df5153858a454aa8fc52d2a3d59eeb3d8430aea30e74231574f8ba61cf2ba6c47726e55d2e1f8860eae931afc37a52d789ae4b5aba3d74701cd5d0e1f7876129ee5d0aba3c0ab25695d162d4914aae8718ec249970d0c561e4c2c696b4ae8319dcb2f573f836a097ab9ec63f08695cee07f889aae731224a3c51b7a36e14f2b9bc58f0de95cd61678742ae671c443a2573190d614eab97c02500260432b96c0f92b895cae8db9038ae53174c3a2571389765c4ab93c5870de95c961b1835f086910661398418ae471d2c3bf57218952129c13e571f8ece4f1c21984310b12471ab8ec2bd06a550e63cf84cd28715c6e38792090e7a17941685719a3325962b8bc74b0f392276161889cab2b0fbcaca570f80f65c3ab8ac50323414ca699488d8ae274a5421a407980f2040c093571199f21482b87c2c302555c363b586712cbd5c2627c9658acbf0fbc249965f23a95abe2469708a2d70c8c3ad94f72a1245acb57570b81fe42c2b0dc4692c355856b0a8a4eae13461429e57078a462f02b09c0ab2c255c161658a60ac9b3f3c1d68fdaaacf5934ab384108bb7169438f45cf8bb6173ab81c0492c855c0606c8d96adff1d9c1829587229e137c99945cf8b9e159ab7ec2cb07655886b108876adf70ca41a856f987e602a2b7bcb1125222c62b7ac64704715bce1028f3eade3149c3bf56ef818258fab12c3252c495bb607f963eadd7169c34056e9886a10dc1f7849cadcf3b2c77d82091b9d5b962a785610de5) (q (ReplayFast.packedGroup 6 0x1ebc975930f06d20ca41408fbf029a0b8c07a834f00120b041658112921725a44bb896b08de13d44af90a51216197c29e8877107260ac4a097812d3254744a3490b92d611bc32f891f12164e3c196986331f14e3e48f978112454ca61969568a14b0d7c1b180c12e7941a606784429b7f0d148ef465f8cbe257a4efd61b126926862769068928b23ec03e89e8927b21acacf49378a5a14a4c7e49218222253a478d50d1b7d23be067894491bf4ca490c465f8cbe239a46ec32f3205198ea3f86630a751f0e1af8363271e547c46f951911e1198e477846508ea4e3447c465fb1e20b6c2ae85610cbe1db49e3465f86be5234c82832f0eae25ac490865f11b621dca4a92193206198c3e189a113c61414c7547c386be523482099010a79198e1af948d124225ac49e846f0a79197e3e1896b06be5234c82832f0eae277c4bb865f13c24104435917d292a24da32fc35f291a25ac490832f0eae1c841ab846f0a7a21ac437917d10961e74a4a85333206132c331865f0e06237403e838f08de429409583b50ade641e163929c93bf1f0c1af948d12421414c75897706be5234197875712d6277cc8388d92332410429e847513f9641e90c99031705277e282835f06c2277c2f1853d07c221ac039917d0a66132c37c812b05764602c82d8f1131d640e3ab86590f3964064ef89fcb1ff0d7ca46898ab1fb0d7c508948d13f563ee06c8d94b1eb0d148f458f1b1e263d2c7cd8ed122963de1af8363085d5476c76951cb1eb253cc76c3450042006c08d98ecb1e363c4a82898ab1e75fcc49c58f1af8e25dac77c2cb0dfa13c2c76c0d7028955668b69558aeef0714bbb58eb8e26551e08d9546a41b147427450a589ea4832312c5f70aee1894852949eb1d35e9c29b58e796da0cb462158e5a8d25d9ac71cc5d0cba2d12ac4c6392b116386416880cb1bf433c8ce58dd8ada0eb488658db842e543ac6cc1c12b2d5dd6113981aa8b3002cbba51b582220b14a1d91b528b1635e3ab92b122fe5162953d2a706be5232c6ad659098e49ea953c503254d634e27c9406b1a32c3c2378b0aa82b505487258cf857e5d92c65c111319528de15f82c1146d558eab18694b19b1b9c3c758cb80fa13f415f88bdac1a04aa137c2c502221c0419998c32aa209ba2f9c07d0b72122c8e488bd117e17cc3f59788b1930b2c57a58c786ce3e72c62c7130bca0b3c3a258c38596556ac60d3770a7962fe16c94a1056d62f6039930cb0931c24c2458bb86ce463ac5cc087316f14149ce5439a2fa214c32c8479287162d60629254b167475c3ce511ba236527a94dc6d30d9a4a6a8dec4fd237956ae1a295aaa89351249ee5345a1c24d12c58c71309d162be1eb849ea0a3414418458ad8c765b32277c52b09dd5fc67ba8ed1032a3c3244ec1111139494e28186e724a509b6018826ca2d75fc48b558ab8a061d12905c07d071e033c23980e924161112c54c2bf314f1fa48e644ef89de12ca910c081244162967848e65047e3ccac51c2591ac949167808f0905c23c12920c503291a1b9c26091ef0e7a160c920810b2489628627c970f82225c3a953d48d0dce35bc95356a3892a4cba829c48320a5436e86d96a2a8ab13e403d8477019e03a43e887d710a621c4a2a554faa9e2b923eac07d0faa4732c4fc0ff277962761a5918526e5626e8da93bcb13317f434f864ca19710a486558978a421d6c83a58958b064c0ac49c121005a020ac48c5950b8a220c86b824110d1108e025842325a1052e0a5809b00ae1ed2c47c2db050152960cf8599075a00c42ba979910d21874a52588d90921712c45c04903fa059a886c03b221962260fe906ea9c707f40218166a94f07f4a2e53e380c202228e2c1990b320174a5348ad836a4712078c0f129c51b5e2bd83ad034a4f8c3fb87fb115a212436b85450b8d621e02583872162438a8a0c6a72281543e021950eb10b01149a3588389c61cf2c40c1bb0e7d61fe1d2808aa067193c326875f206561f6362827eb0f712b401d87bd81e21ae43de587985960d4ac3bc07d0596122c2dc83531066212c8d99789af124732a83c8532a0d55a61869568a6af141438982cf26ad61d62be8371269e0572c39c2cb2aa161c6aaa84c0b0df32842744415816a188420a586d871e11cc22244418e1e1104221838d0caa13a428e931ca50b199c942586b8eae1e72b0ed61d162d111e2898446a6f351a49bc58698a46149c5ef586789ee1bf42898509119d6196b388352b0c70b04b4bd69706a56186187965dacba0d428edc2c123b5340e67a87751a05617e38982b4b0bb1bf4bb4585b8c8e5f7a9fbc4a309821b9ca46878d009e43ac9a3530f8a5e4c3c9fb84d2b0b36134231585785964b6493c51fba3f60492c2ac70f25c9614e2f49840b0a31c3c893584f88e64a7a95fc6670f41047e95f80ff024a049c392811eb09b19543ce584baf4e14eab3fc3672cfd612619a95a0acd301f4b34584790ca13c2303c60707f558368d9960cb08b15242ce86f50e79610e2829232a643191c99058418a0a0f8abe4c4530d055d6e2c795e906021afc86a9778850b05540a882ae84db15bcbad417d8ece0d0c1824007800e000c142826d0a8a05f2bacc59b0bf60904be450bb85c21ae4bac90bb0dad60fe86b8805212e150c43a583d89ae139426e93cb03960f142f7583b8dfa) (ReplayFast.packedGroup 6 0x27ac1ca89a6920b198c27b896b0aba15842ab854f2a124f1c3a489090dfa24144858a010a46246c4a1490b8cc61bf49e3874909ee25ac293890b1272246e19a8477119d242e9e387491215241633189090ac21c842a795090dda23cc4e389d70da2241449a490b8cc61b4429386fd09ee14e4950916910de0d24c23490991e6263a482c96b0aba155c3338687205d240633383350f3d23a621880c10c95198e33189768f8713e4c679185289d1e6696997308eff13d49938853127919f638791a4887f14941f4843f301a1e6443584c70a6d198e4c3877f0cfa198c3e1950913ad1f0e4c3877f0cfa54244c3877f11d219f4331896b0aba15842ab854f144227dc3e189a33092250a475c56f253923a6c2a867d8cc600244dd9505001226a400489af0a4a25ac23b88eb24b221ac8be89bf0cc626ec1af948d136219f44c998eb0a0a26b424c957e8cfb45dc3a493c68cc700241af801306c2006c331849b0cfa242c4d6850507ba0f6c2f480888cfb1574331849b12d611dc2ab98550cfa24fc810466392d6002447498550a4e11dc29d886b0cc6270c4ec874b13bd198e3b7896b001223a4293847730aa14ec43587c310de46cc8be835f06c2240433184f9120a269c08882bf20a64734095890913d601cc2f289158a0a0f82482c4770a4e14ec435917d0e96586ca9a892c920327e4a9a899a91d326bc4d4890110de21dc42591b3107223a44d884ed120a264cc75850511d626b403e967e920b24c4c6788ea91d30d7c28198eb11d654044c984f9313d1dfe473896b08ee261c474835f09f2241447993c70e921dfc281950131d603fc29e886b122a45f44f5899722ee270248ac86f236624848de477f91d2006c01089650efe25ac1c788e90a62246c48a97389237246c474491590ee20e44798363094a4e4c27c90a5123e268c4d38915132a599419a892c923f21bc8d9886b0222473448f82bf0942271a48fc111057e218c38489d8920b261c4748505120a63ac48dc363094a4e4c27c896b08ee15742ab854f11e64f1c33e87490a7a21ac437887122fa46cc45189472dde192cb9281371246247c8158ff912361964510831313b1248e5c18a1b22ee273248fd047123e288430d8922a08f268c30d8914928f0d7c1b180ff026610d43088947208e196434a504797064ef44e64947934e4ef44ec491f8cb21c243cc490b92d611dc1d2849d001226dc4b58021003624c406b94472551240623b835f2f1e2402482c497271924069b989bb291a26c2474c00912ad198e47d866311d223f4435917d2a6923e619e98d291e71d9c9e347c38042006c3bfc0d724a9197e36889fa8b7f1bf427b87572b150ece1d985b90b7e24121d9c9e50b7624021abca050da22882089c9fd0da22862004c65f0012044c4af88f705965544c768a1480130d5c089895f12d6002423b84f70a7a21dc41c97810efe0b2c47983b30f8523ce18785272f8e5b445c1477f91d2476c3bf47c3934e54144d140098012044c4af896b08ee5e04485811312be25ac23b9781059600241ab87c31436541450c47c392be044c27b896b08ea14f443b8839128263b44a3477f91f2242c23a97808013044c4af83570012149c187875106be59848b4886d0d921b448b688ef0efe27f430887c305965b421abc96b12be0024089865f12ee13dc48f84770a7a5e04436916d06ae140447985232cd6242a48fc96b12be0024089865f12ee247cc7682db094a544a48fc2cb09ee0d7c1b192372dc6247c5e5959f10ee20e44a38941865a0d4a48fd78108d225a232fc9770226257c4b5865f129d242e47d950511f923be280919a8cbf11bc41b919908ee5dfa237c2c107670cac1a9435791fa1c6caa341138cbe411a07ac757065e1964c59400992be197c4b5800901ea11bc1ab8a0b13ce13d4089969486af257c00480f506ae242c4b5865f08de13dc23a853d12d6197c237886b22fa54ac47382cb07662502237c9e5142e281c23797812a0a286a1abc95f001203d41ab865f2bea25ac2ae8557123e27844fe85b9221219f44778a04a213541407a491f81ea257c004835712d6247c4f189e508ea4dcc435917d2a562506a8289ea923f257c00480f506ae442432f896b1216148c237853710d645f4a9595f5093a5414aea8a1a921703d432f80092bea51c4a82855d0aae281c4b58a150cfa23be32c902686af197c4b58a0b142e27fc23a9373022721ac8be88dd2a0a287a07ac65f130e15842a7865f12be002407a86ed2bea044ca388a112a2e27ea089c5610a9e25ac32f895f001203d408986ed2bea0d5c4f485b92a3640a21abc96b0cbe257c00480f5022611d4884830f0a4e14dc436887722da20e48c686d131e5044e4f28a17140e28644fe846f26e61b44aac886c81eb25fc32f896b06be0d8c07a8a0b13ce287423a947b0ea20c3c293886d22da547c3bf89f50c22127421740f591ce0b2c4bb83b312c9033615f91cc81933bec71682011ec900264b28977121625ac1fe895f0cbe126427a959f10d6214ca498877107245f400480c911de54ac06280cf128e476c6df894e801313d4acf886b10a6524c00480c9819e2502004c4f52b3e21ac8be952b10a6524c1af83570ac20094067894709ea567c435885329260334064846f071e0fa4993865510ee20e4437852505b614c43ad8d2d201e))) (q (ReplayFast.packedGroup 6 0x2dcaa6ac65b29a95bae03584dd0a421154b75592784fa5c843628520b24b054c9f28231121d648e5d788f9949e2e9c5848bad11f22ddaa3cc47b28f164866ca8ee5034a3fd2c8fce111ff208247a7591da2c61e52c8dc4091c0960a627c982885930b2481e4ab58592297455a8baab2333cdc76881ff1f01645e35d871ea7bb56749ee8794b22b135c26c85aeade71d84183554b9f165bcc6ff53c39e7237e41028f829dab3e2c9e18ed89d9f0d841b1845b00113afe767954b1daa081c75f554b9d9e0834aa55913838653aa89ec09f227a6446bc287908d0f1824343590f8ec25dc20fcc09f03f16436c86845ab107135cc41590da5824da422e53aba75605aac85c5d10acd3dc643c97710f213b367b88f3103fe3b32c84c75d0dc61e3ac82c51f29164892c81c5850b165132c80cefd048a3b2abe1c5630e2e009c13a86c68f131e2c3c486c7243d59e684f94612f85208e3ab81dd0676208c9c0544989ee14da896d06f225905be0fa81f30a9605ba896d449233537762fe869b22592bee57d8ddd041e59e26eecdc10406377219cd901160e0ce4582590186760cf45ba58fd8b9a458ac7cc58f26cd63ce27084df05655e9e84f81f52a3a50229bbc48d26ee40e2b6fc48d2f4e40e2995c48d0d314a1629395289ea3196c7a848df8a4a237a8ffc0d320c943d62aa90f4a3171d84b6f4ad1891a120c5684f51a406422a773c51f0f4e118a761c0cf250920062b988009c2b149ca8f84812655378e8c5923e95f73b5479d82011bf5299e1a8882f106e45f48cc98d4946f0cc48ff4a29945228dc76182091b8928de10782031bc528a670a8ee704023d42513ca29144e299a134c269146e2bea533c2c7057a299abc5c4df2f1563c69578144a5031be42669280a47f1414387923ea5ef13f442591b325ee0ed2a67c34326b52b2602f845314592afe34594ce957715d401b836e945b028c06b4a29957628a45138a2c95772afc55d82c515912afe15f8a27157d63b61689180b1b315c40d28d66b1571f248519070b13f17ec12081e8a9b71524a6d587b8132065c10090c6b0eb1b7c36358639c5a38843488e28b08f5dac39e581f8a060e22c0bc50309d10a7e14f84e8951f16140df85ee951b2a3c54684ed09e62a4ac06ca39153e0b0c58258018b3243dabf5c7d72a450bae7f282eb1f7150663488fdca3131d8c3b2918928310bae1758f4eafb31204c0093f4af53060c15b57998a065cf4374873caf0f5ecc82b5743a0ce1de2b9ec5830b02466ab98c32d16315b8e5f882cb14bd5b761958b06ad6f0cb41988b74ad4b0cb451c5695858e2a7a541d14d150550ce0349432ad1f01340b6567bacf6193ab3fc33116694a661968fe4a52b00b43de50858952607a455c757065e0d3c8ba88ab106d28ce16d90848a8b1e2c94a426b87964a62134c2cb146e28ca0bfc57b02c10016134826b000a15140bf5361894e12949b0566bad7e1712b14c1c302d9586e02296a6abff15c40cc85990b8957d61d2808ea6bf16749af55e780c65e52993c3ad264d567e25384a30b021cdc379535f894e12942bf935eab171a7cac1c5fd0d01551e3c59546aaff072c12f556999c20484663556789aa14827c2c59b296e5a3c3364f339f0a3ccc6ee82071be13cce10882091e653e166fd8f3b040a3e12aacd6812335551e2c3976a956b0b1c55a55458a92152c33f4c758912123463a551d89461482a8cc485091a31caa8bc4e30f52116aa89d5131c32403c204901488ab137422a8520aa27544c80f84071c59544e202840f1c41382e1a9915d0f3938167038e051c155436b1c8be49c0b101470251318cfe452c898550397be0d9c5dd5493a9ba020aa3fc59b3029447e88f81eaa8df0e949a35447881e250a863c5fb0482530c86381e8a84b0bf429054038752250a9e7d12904f54efe03e8d9aa71f140c37a538d8a4e13dc9e792c890f703140a2431d863a0582433c56b0b2a21ec43385c4a6f31a949ff46dd80761b72458c4e711614d361a19786a64f00c4bcc524789fa491a4a1c03d12854c6e27f97ea8af315e4c3d50538a4a414a987c03d30e947c64f691f0908715d442149a18a4a2682879c21f21e524de29289369a9701cc6a552dd87ea605a886c57922191cbe35d872ea577010cc6c52a9844a540a8edc22f28dd470605396289da73b4c00449ed93da00221aec5292acd016e1ae805aa21319e4b5b50e189f64702852c4fd2575415640e96dca08f1824aff4f0793da5d0a75dc4f9277d374627c958280f313cc03c4d7b890a5512548c4852bcd1f0606787c085930b24b524a83832201b487049df8a92155438885d5137762ac37a49a789065ea24c9d379111d25ae8cc939a928f1da498d49438afa500c0ae493f80960e2c2169425268d24f62bb8d6692734d347d949358d1a3f7a498c5792fb1066e0cd90551e0e066e0cd8d7b033e3dda0cdc19d03363612496ca831522121454049238aee527a490ce21203e083c778491f9ba237f41268db292373c447d6824d1cdd242e75d8ed7049a38ea1d1c3a5074524262b881ff034a079c88f949e920b0cd496e465f8cbe2842479d01d203e1a2c8104009801225da331c7010222218a004c00912ae24149e387492a12198c39095150a02136c47984f712d6008400d847701ae14f492a814510d60ca48be92b111fa) (q (ReplayFast.packedGroup 6 0x2b3e04780dd1b2929ee03e8ace80ff01fc53d59c985aa3f1ace3c23f1e31671674280db1c21670e1008e10b383530478c59b98c1a148257fc64f15fe3fe2c0ec49f1fdd5e4e24d8c8d08f23fba639c49f18e6122c7f7543f8ae25e4c3ff50ef8c1a43ba65ccfc71dca60740d094c11b292c0e9ff8ffa95ff2bfc65c943f19292bfecdc8b030c322bfacdfc54d0ab6192acdec60b0ed94ae603e84fd109646cc95c59bb83fa0972cdcc61b0c423242cc9d67d33254c661448b2298d319645ad4c55867a4c62629cc530c36187462a4c5398d21884629564fac9e2e82cdbc2470f3966d69c08b08a6830f9c9a04ac380fa01ec5614b3f967e316632d865916712cfe59f8c58b0670fbcc19481f903e2272b4ec3e52d392fe619d833d17f14ae695c91bcb36766cc58a8659161d66ce32d866717a166c638b827324614b3e24a92cf2869473e333846d019e473a233c0cf08cd66bebbb8d94b2d74d1c1968bf8af531c74bd454dd82ca65aaa3ad0a328e93e3e017808329ba4b722eec257335e43a42ee8f8eb35f095c31e8f90b35b0c8431e905a9afb35f406c8e64a68f0cac1988b308eb34d1c11d41e38eb2078c17859338cb264cacd5c2c1325966a62078ff8b2f3195497959258e020b04841522b858248ac40e58d9970e297c0788b1882bf15f40af58758e020b048fad1f50e51204ebb4865b10255a769d28304909b0d3c426977c887f11a421f49938912264a433c68b10cd24c631f969c807700ec4985815832e6052a17cecf285d5e6e0a79924957f15ac55f54cd8d1e5332458c4e111615d860cf979a86131d9c18452dd805e636255dc40f1575210e3869874806300c442150cb8096432a339c49525b919be339866f0cee00242b3544ba63e19bc339977b0012458a27dd44b2ec1047e27d811ea06702e481958098aaa6022870c48b21c162460cf9890b0633b3cc185813863e604a331c4ff0cc5639ecbc98e6a38b15c48e254cd848e5332cbdd97b16e60cb462452cf89c61c5c9675955ab1208e2b01c76724aa4abcb1e4901819e199c19a91d7120262cc41784cd0a26580ac85c66732a919c633881ef19695aae38e96aaafff1144274446787d2119a769d7ff0d523b4a2eec5dd321564ee1b0836332754a7e8ee9266996f32dccc88cbc965f196c59752278a061ba42ec873c88cf119c94f4cab8666489a5b7ccab16dd669ebd9904ab34b0cd453359a380f60b1c09559a18d4a3fbaccfc6772639431638990c4b33b128c46897f987ca5fe2949c711235e0f94949531188d24c449fe599ba3ba1dac1f291af2d554576882915d2ec90b4e389850309460b4c159597b866a65ea8abc713059e455a12ac81104a96666251967d21a10b4e15c82cf05a54c46988853ab32f117400448198c322062ccad3cb0e79664e867864ab3231d5ccb7598f8d92268259bc7110e1a5622594cb3717f60cb459442bd857a2e02cc6c33506662c8a59bc331166d662e67b84e8b3131b243be51d7866a0d42480d1d712012b6e60e8adb02e62db2cc3c5e30f05479e16391e6b30b178c2828782b3070b3c9a55979866a65e2223c3350cce24042239494b30309348f6597f8cb63ec2862d0c524a909460ed8250946f44148ae8a36b2fb169c83a51ab857e46aabfbc4e9229a5fda939d2730d3165ee1978b34b2f30cbc5984b3786562cda2f7c3311635160e2c185eeb2ef0cd41998a3ab2eb1b2489459738cb60cd4cb8c74b316565be32d8335316565b633b88c8a9631914a58596b8a9217740e85969a5ca65a4cb05617857e585c9de59698e3241f2cb3d04b04f953fe38d834529fd65963d787652f216576cae91a4b2c746e431891d2b2c30d0c82e5371a6e21ec2cafd2e532bb0d0c9b8430986860c22cadc1110fc50dae1b5925ea2df45bcb2c56238aaa588acacd1a726390af615e8ab0b2af031412a57a3af462e02a48c0cf2921588e2ad8680946f0cc41a8481989021a523f4c2bf0fd24ef20bac6192c4503c627f82cb0662044438098cb06a628dc841882f1066206c43291b3052655349de970f02ea15b440c80f0b11b01f423980e89033623440c5955819e61b297ec2c12ec91f663ec88bea2571a5444f88a110a645b48958442a18b5bac2744cb587ea183a64fc4cd25f92d962dd90c496c703144d34b5996ca2d8c64f865b16b12d965b28cb496c7199c32c8b62b2a715642af8680b2a3147c181594f8a3e1e3aca6d70f0fca2272c82c493272a35bcc82594b8b3a1d12a93c68f1f0546268c49526b2935dc498e592d89ee64b2ca3c2c706a91b66197830f0db165162298144ac4358849cd4a058a3e10c2501ca051406009aca1c345231222caca0c33b31ad457e8af881ca3170c848c5593f866205cc15e971d105e20dc40d919923f214e2c9ece0f274e3b52c9dc463001164e62469754b26f18ec82d48c5918a1cfac9ac667259164ce23a92d2a12b42541195931818a4ddaab5c701058a55aac97c429047546ae19984f9069e5a2c8d557c5af8a40e2b45c50b2d1564b68e896daaf171d9cbc5592b9f3a0eb46c559298cea4bcabc5c34325ca5e2c82e57e983ba0bb2a6ad18520711b663a597e90a4e13e442d9659239621ac43687030e0e45f48b6879d2e4615cc2fb86d8a44f45dc15f9226a4530b1c03d835122ea20cc26884c7245132b6a6a8cad0cba) (ReplayFast.packedGroup 6 0x17dc2ca856b0056103c1d6975d13b620f4422935d0fde224c44486690c4617142e086fd0a4e069c36593b495a7026404a8ad31e9d2c0e06f8d94959f3654708849f08292a062c49302881310242038ff9310a3f9a51ac409081e3fbc1e58fe694573fecc3d8f18905b36547729921032e15fc4568f18900717ec0f54663874a072c0d983cb1fea3c647f786912bfd11f6143925a882b037c7f743b182663aaa15ec09d1d090926ab08bb880ab0a0c0c98055023a06041cf8f1900e2072c0de8ff52cde3b92048cc01167a05cc563407f88fa092415e83b100fe0cfcb429255023634747c582593072105438985e30a0a5fdc39e809131d648ccb2382b9145a4f54139975b32a9105655a99ca87630cfc5d38fe5224a0ec4c62998326ae140c99e8fe726e20cd456743b19fca44941418f8b0762310c7e343b183261a240e481b1038e06ec7fa8f191b2a3b942cc94bb1006212441695ff074a0ebc7f786a90d4a12647fc8ffb0872092c2fb866c869b0e9424c42bd974e11f41248c3530aa0ec47c582593072347403f82bd0a0a578478c8adb331a3f941a6882f22fa050474284151646306c1269970882b5d4c5b581732a6a2b621d8cc4d0d1210541d88f8a882b095c7c543b18576064c68d8d1f038e06ec0e481b11b2a3b947fa8f1900b200bc2b885992f961fc43fd90d71092496c43485c30b8a0cc41d883ad075e0e9c1a6922b105e20c43648663109e46b45408a95082a28d223ec24916ce4954892847d18c22cf46338cb70cb62c0c7f7447d96960cfc7f2912502360a0c51581fd1f1630e47e38c430e264d5c15b849f2e7e06cc7f78ff51b2a0ebc23e8c829887310c19a8a4505962da2621d705197930e60e381bb039206c46ca8ee51fea3c642b8859930292d9e1248a2b03fa2d2c61c872116ce3e2c6218c4d95fe3f1a621c193038e06ec0e481b11b2a3b947fa8f1925ba15c42cc87fb1092171c1d283af303930e65b38c3595fe67225b3cc6118a2300459e8cb71fde2d9c633865b220a235c451908b0d2a3194308976e96cf65849ff995e9697097c7c54aff94b20afc5c04ad3a93a3a12567cc89192d2b0e01f813a94f7114c83e4a2b9a3a4b7c57f443d83fa030a03fc07f011e365403d8a7a84933e2c21e82491456639c5134a2b9626319c613833b144f05047f2492d807e56d2124c249087a2c4c621811b028a289c742892d1456095c5618fef0d4a3fec123824d1e9e3c6488981b331f63842561c0db01ba384495b8d9494572b3c0478fef1b2a1a9406c8ffb1c22091cce8492d9d0a033c1948351105e45f44968ca9187254ac3ab9381194a62cc37c9181049a32ca513ce8518a229cc0678c57125a3134561807d04ae3654ce68ae6925b3a1497f84950c1a3fbc7a780db01ba08fc7088d950cd754cc78c443d84921a2421e83451b7e56ac7f286770cd624b47f793791f1524b6496832d186a11b461c492d96a211b45b3466b98a2315c23699a11f1510f61248a2b087a05047f2934732d62c8a21ecf8b145610f4742866b32d6033c4968a89182a632c63d492d9d0a19dc7fd8247049a3d3c78c860d08c60e7cafb466b96622d2c5918c73148910f67428a2b32da0e943cb8689087a65ac0678fe5151230e460a813f057e3f1c3358257036224b478c81dd049a3d3ca308ffa8cd7305468e8a2715a61c3c282817315063c6221ec6891a36347c5988b5116462d6c522832b08da0d447f7882f0d521a943558ff91ff63fd42fb856b087a1654331866b29be1702515ca73167a309c60083371fca050474280cf18ae19dccb68ffb189a2b0c126807d1f163c640d98d9480ff023c515807f1b294dc65a88b4b06ce2d8298cc6771dce1eaa7dcd7bf1fe931ce19598ca987f3f9ccd48e108c17182cbc84249af262f8c61f8fef08fa3ee41cb8cb70492639c7c58fe504be4d5c1a88141105e3a1482f845d22fa0fd430693190cfe3d3c2d499c688fb11f46394fb98492310a23ec47d2a3132de2428c50987f127c1248d1d1886046c61f87132f6e48ca61fcfb931ce0d44417917d263230fcc2e8be8987f32dc61f531996da2cc4a958b689f73310c24f839708ca31444e489cb184e2cf4633936f0cb6234c46b8ffb22da228caa290f527ea1a5463286110f221e54912871d21fe1bca621c3471fca2fe6c738c4317f22cf2124c24917c524b60c981c9038e06ec0d88ff51b2a3b9478c8571293e5044aff42499a3a24b438782491fde3ee408d83452b56051422c84e9090a14146394fb99a3a3ee46288b5118e665ac2828fe5027e48ca7dcc4851fdd0926496870f1a3a127cbdb9233023604fc09e8248925b3ee47f7892d068a3f942428c51186a0cb45a8492d925a12146288c93059667227dccfb92513046cad5834532893ee624f92891fca092406a93ff0f621ebc38c876503225e44c178b3d268e2c8a124cfe5028a4dc4742904b09ce046433d87ad03221d8c78c828104924c647dc5289872e05047428ee7339e4a247fd91ff2f6a091c0fd8f4ea513347494459d1a2263d3ace7cb3d16d25a7cce44c69b39e196c63459cf995219745b6579389363fbcbc98c9108da328abc9c49b1fde1214bc94c439886307419b8b6cb39b02d495b8e10b1530444c544ac3811e2b0c6ca4a27944e0b5c7e359cb85b23f1a659c29d1e31322665983671911))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c7fa803f2b623d3c24f86a51ff6165415e953b011a3a1403190f71e310af601f95b11e9e06cc12b8f19018643dc15e47238d5662ba334c03f29b1170e20289428807120c63a416ba8823f9c2028489128500c602a803100923e2c112816b02cf064c0b3416b9b2a3fe49548ff5044a0124ad880c31e9e02742fc8e85080605ac78c823f294a225c7f3416b844a01240618015035205ac2a4818c88072a740d483a7b0023c62018c05500fe3e2c7728ff91a3a00c40fe82031e9e052e04f88a480633b942bb8d951a3a00c47f782ab1246052c3f887fb2196012c40287ef112a21247fa95b11e9e0e9c1d283bb146a3fec352937909363a14225983f297a3c647f285a920d614841d8cee70cfd0e9e2fc8fef24e2127c24c8ffd0d121a9421c904f1ff6149c3b88595146a41342e1866909ea091439188ce85573b946ca8d1d032664840cb81a10d563c647e3849b093e168c39d88b1072e0e9c274414b9fce0d647f785771b2a00bc0ae87f10ff21fec3e288490556127c1d2930f0762003405e8047153a3aac2018ff5146a3fec9bc90991d0a052c7a74a358d1652e2201c1b503923c647e3805931250ec67f38fef1b2a15dc0ae87fb10920aac24f83a5261e1fe43e287f106b200bc7f795b11e9e4dcc43b87db093e0e9405580e70297015c0a5808302020ec2155c6890d561a947fa8ffb075a52e2018cee51b2a347423280311fce012c15581933242065c0d09895079a0ef478c8fc72a7e168c45890ff074f0a94af042ab809615dc6ca89230ff6225404bc483091a56c404b862680633b942bb8d95005e4d44018405585563f9c1d38589080601545648f8a80ab0aac7f3840328823fd402a83cb1fde0e9c2c483a51c2234747728a3503fa383c10098991e9e3fec301949d0d1e19447428c351e3209348e24c3591162d9e3b09586946b0aac7f3840328823fd402a83cb1fde0e9c022807f1f1615c4708803515a628d43e490a31ace068c0cc8fc72bce3c6251ac483016d100e7c582ab1fce100c1d3822720dd100e1d38f8b1dca38446ca8a3501be100c7f74a359dca36541008f4f293a134e06c8e84874f0aac7f38055074a38447fc83a707960114a208a3509a63e2c0de90d4960302642fc8eab0c4e00cc85944d39fea3fe47f786911c223b9410784d31e322d9c11d86b716012d9e06d8e85036656d2269c1992bfe5044c0743a79ff23e2c1558fe71c2201541d38d95074a34742698fef07923fd42b58ae11d0a4de47fd868b16963d3cc488f19035243525a5c2171607028c4524ae181b23842269cb031c210e9e7c58ee5041e36541d28b031fde0f247fa992101b23a149bc8ffb0d16504a155cf8b05560e9c2698ff9159f162c564c2272a1d134e15583a700aa0e947088a3509a63fbc1eb8ff5294e2aec42288930aea188c55f80951ff64de474244d389a607f4104950f1e9e152c89080db1d09134e55d8845112615d431197cf013202547fd8f4f1d0a102610b92c085573e2c7088055074e134c7fc8ee51a3a0aac1008f4f293a3a1406d8fef0d521022155ce1100aa0e9c2698ff915a63b942be83a51a3a188c2038fef0d520f5c1ea8ff508123d3c4ed8ffb1592347402f82ab0326068c0cc8fc71e32437c0c482a322990aae2fd8d1d02ba1fc486b88052eb207a478c82450366437ca688fe505564532564cffb0afa384401b8a2b9d0a201ca36880893b74de4a608e851e320664365d83f0fe20572204c21b081257ba311c037215e0dba269cee50afa00dc1d28a351576083c4a18845108e224c3e680b7013202547a78e850c463fbc2698f8a8c470f5c5648ff5157e3fea269c1931dca083c51a97cf1ff6530465c8f1905b2097c0cc85e31fe90e9e7c580551a3a0e9c26982270b16188c3548625a19e1932311c2270c45134e1d38d951c2200dc02a83a51ff215d42078abb108a211c44487cd09a607f41048f4f21723c6431186251fea067c2cc80d90b8a3a1434592c11ff5189635581bf04b5188e1b2981b07bd134e06c80b71d0a037c04c8fef1e9e4de40a090b9042e3fec7f28f1904962b821d3cd951c2201541d28d1d1dca0e9c7fc80df1fde1aa420181fd0402193c7a78409a5be21e2201cad308063fd496e87f1100a03647429379293a3fec7a781410bf63f9412281e888071aa42bf94fd1e9e036424d8e8508a61ff451543a79dca3654207820f128664840cb8f1904d303643fe8e8480ab01547c541a783fa5672098c3a906dd03ce2ce81c52459025e2fc8f4e80ab025c02a98851fce025c70880f300aa1aa47f784090d4e3fd45698037075215bc06d836f1d0a211ca4e83a70f9a3d3c7728201016d01560798689012e38447fc81311fde1a9424c8ffb0bee0e9c772820f034e3f9c0229271011e4b9c9778257038e01545738fc7269609a21d3c1bd011d069e70897b10326023a098c40908ca01fc09886ad01b6122423b8e8518e2050433b8b471fca31e419a8c4a8263072c04740f3812e384403f849f1fde102463a40979c22365456780971ff21aa420a40978d12365406f8fef0d561a947fd80970872126204bc5f71fea16542b58d9500fe346c68f81a71fce42fc7729921041e248ca4d862528261fc43fc87fb0a4a100ca3d84f5074e1fbc424886b10de19a433685c30dfa1d2c2df84d30a3203cc04b8130834f) (q (ReplayFast.packedGroup 6 0x3844c7d81b3055605ae354825a82cf025c772814b00aa3fec7c5801f07fa1a9c0b58f1902ce3d3cc1782011c2210ac2168fef1fce0dcc1308d9486e715f401e819700b20eacbcb94b482d715fc35387fd115a3a14b5c800902d63d3c1008e1108563fbc06e95331b2905ae89a85a3036a05442bf86a70c06222c8ce94c529ca458c4a340979dca015400f83fd06e63fd42b885c31e9e025c78c819902d63844312c43b27da52620b5c3fd085610b40b58fee812f01543128d951ff617ec0a58f8b003e0ff40d98a9d03463f1c3298e1115a610ec3e38805100e07a47428245012e5342329c063007e5e52312c01f07fa4b743fc87cb108a10ec13686248b873b941b9814b0b860152312cfe7085a38422e1cee51fea007c1fe93a7025a38440498035315602da1b9cee5029601547c5801f0d4e059c1b9819304b50dce7a78ffb153a072c0da8d951e3260bcc3d94c31c221ffc21687f302ba3f9a0b3cf8b00aa1a9c772814b02ce09860e582608557036c7f7417ba146598a0b3c0551f1652747428d9515c23e2c02a949d1d0a007c21580dd1fdd052e02a8ffb1f16007c1fe81fd0456086c31f8e111e9e2b4c2fd843b0f921f1c851880503d2201cc178e850ffa3fd42b8949900ff064c12f40559f163fe403f81fd00aa052c7a782032b21052e0fe945d03fa3fe468e8ee5041e052c708405580fe07f47fd8ff91f16007c1fe8d95055605ec7a782091c2201249548ff50ad61a2c1b9816700a90dce9548ff5214e10a40d48fef1e320ebcc48417b9b2a05ec70884d31f1634745a542ab9dca3fe403f82031e9e083c70881fd02f734740a540559b2a01547f3407f9ff63fe42fb8f8b003e0ff40bd8ff50b2a1a2c55f888d112220143f790ad055601fc6ca85c31e320dcc7a7982f100e627c3368e85013210e402f93d51c210dce0de98db042e163c2c88ffd1fce0dccb448eaa8b87010c0de90b91e9e201cada8e8480ff0aac7fd801f07fa2afc44987cb112242b4443888d21ae3e2c68e826d1fce170c78c819f2ec221a4a5b8fef305e092c742841b042e01fc7f245c39f16007c1fe81a92172429c7a782251c22026401580b685573fec00f83fd157e224c3e588912146223440290d71f163b9496e8d9505563d3c4038e85087638441d38f1903325d6221dc035221d0e9e0d9805f27aa5ae4a9d42ab803e0ff455f889121463b9496e8d95110e223486b868b05563c640cc95ff296e05741d28e851fce017c97742ab9dca4b746ca8f8b0366452413490fb1c2109a610c937e82f73fe40bd99af1f164aa47088ffb003e0ff401583a7037e085c85e417b9ff23fec7c5801f07fa3b940bd8d9504d2384401a82ab074f3d3c04c80b70f8e201440394d71d0a1ff4c1742ab803e3e2c7fd8ff902f636541348e1103960aac74280db074d0aae0e5805f145a5ae4047426983963b942bb83fd04d23d3c1558e85100e203444a97cf074f3fbc1eb808e855715dc02f953b0cd20e941e88fef1fce5f3c01e884106dd09a668e8219029505ee77285771ff605ec70882ab04d23c62155c197293e1fc486b94c3296e092c5138e8484d309a47c5417b8aee3fec7c582ab1e9e0e9c78c982f00b2065c2cd911b02f50e9e01785770ffa28aa155c5771f16347410c82ab1e32065ca4f8a9d0fe2072486b8fc7296e448c7428fe526d201fa155c09f1f16086400f81b5153a07cca7281a11f8e0a7414b907882d7500c7f3404787ae011a079d0610d0101fea12953080ab5efc13696bf1469011e35080f2806301a4516401f80fe0154018801f1f16011c77281bd23b5011e68e8f8b0456007c01f80c302d63fd4050809d2b623d3c0238fef05561a7cad4840329b64aacc4b42ab8ae23fbc7428ffb0d1e10ec2fd8247209a226444382ab0326372a155c5951f0a171478c83a503665f420b5c6a70afe40ca023cf8b0456007c01f80c3013a3a1405095b11e9e34743548723074e011cad4849b1fea35bcabe8fe7298200f478c8599287e425a00fcd1d1f1608ac00f804923b64aa42c5819303523fd4c4c8ffb008e3fbc3478ffb1e320124b2180c31e9e60bc04e85fb1d0a10ec7c2404784561aa481980c2803f3b940b58ff50ae264840238fef1b2a3e2c1158d1d2f76007c15583df0096162449f92d1073217fc912865085570ebc2018a812a321a7c7f38ffb0b2a1714442883f090609b20b5c16b1f15011e7728f8b04561aa4155849b2b52536c02385fd3132161c3c7875b0cfd0af634a8ee3289d011e6ca95a902d63fd411582bd0b0e35bc7fe878f1fce147cabe809d0186011c75597cd269e637215ec22b1a3a18920b5c22b1a3a433c8a04097853a3f92018c05500fe00c47c595ed1ff23b940b582bd1dca0e9c7f78193007e56c47a782030aee51047f3803d080a170c1d2836f108a224c04b45c3a8823f9c202803f2b623d3c2fc84032a761a243518e850c4e194c7fd43a78e460af67fa81990cd50a9615284e882d73fe401f95b11e9e080c2bb82bd1fde05ac7fa8691074e0e942e18ad10d5a530478c873b2bfd170e15e8fef007e56c47a78203074a170c7f385770cc61cee44287f302b50e9e7fa8fef1ff200fcad88f4f0bf22bf420182570d5a54eca6083a71d090af601f95b11e9e080c2bb85f90e463fd415e83a507963f9c4ed815d1ff61fec4248a34857b) (ReplayFast.packedGroup 6 0x4cca1142a385460a9244cc4d709c6520244bc46d0906315a44aca73058a30021c3c7a7070d09e607d82788d8f489436390489127023cada8505008a0f6a448c04321c9223628186e10e79222e1b08363332d221e5b3887890eb003c13c4847889a4702420c45b2a2e0e749b6483f85b609fa41ec5872fb920b63219962901b083c70847ff835e1614391c72329c91fce0c581890a925f4a3f7c33b18cd1c8e2d194c700de1c8a3e6d8e12999011e0d280468f6f07f40fb477189ce5b0a39dc7ab2e96474a399c3a5093d019603080648e4701b47f946bd857e294a351d5691a111816302867e8d43122ca8c467d8b2201448728257218119b616d979c8cd7026431146538ca63fc2313c6271fd519a682e99648cc719f4ca446539dc2080c7a546418946605a24cc39d0931189e7a482031dbd11ce2448473191917e630493048b8b025431145c3a2aa190426145839afa37c2269c59d229510ee2aa85a5308910560fe81f488134d64b7781fa874f277c39f4387a84a411a1b9cca102890dbe17f86c505010aae1e48388850f1af417e99bc84db0b3c97841678f2a57f40b3426191960ad212dc0c129d505ee38982d082ef137c29041678f2a5a0409d41318e7e4c743878763137503ce68c8d11095a338202ac8052eb1011e1d6894280570e941c3401f9f160154015801f044e1a7c12e401f80aa3e2c015869f003e0ff468e8ee5008e064c65c80f31b2a530478c81991fea15fcc1e90fd22860e941ec83d707a21ccc7f78fe709d205dc01e857d06de3d3c42387cd026238440aec201087504c601f93e281e73b942fe869f00e6065cc90882d1e3216743fe80f2808f3b9401580551f16007c1fe80471b2a059c7f781771e9e04c47088035040210ec3e490a31ace05742b88fe71fea072c1e890fc82633b942168fe70afa00f4115869f04b6072c7fa941d026105de0158f8b293a4e9cce24167805601547c5801f07fa3474213842b1fce384404b8f4f040210ec9f6815c812f17f434f821b10f2561c3b087672a8a192a023c0551f1600ac0238fef012e037c70840978d3e0236115825c808f01cc772802b003e0ff4213842b1fce38442be80471e9e080421d93ed293d011e015801f085638447c5949d31f63a12015c0551f16007c1fe8ff9008e3fd42b580971c22059c0468193005636540bb8fef086e1a442c890a731b657a40fe8b011e9d05de02a8f8b011a064c0bb408d82ce007c7c580551ff2011c7fa80970ad60ff40158d95298206f40218f190b3205ec7f784370d22164485398db03fa3d3c2fc90f70c4e3a14448805f110e02341d285c482f706f40bbc6a504bd00ae00f8f8b00aa3fe40238ff5012e384420a80471fea05dc78c801f1f1601547fc80971c22134c7c580550d4a007c7fc80471fea025c708802b02ce0ff468e97c908123d3c85487c90f6e42b4434826d047a3f9c7f2841b0f4e14820bbc01f1f1601547fc80471fea025c7088167035252842694167808e3fd402a8f8b1dca059cc9081993381059e00f8f8b00aa3fe40238ff5012e384401a820f07fa603c3f887f921ae1f2c21d80b71e9e024c00180950d0a3a140b38fef01be3654a60805f25aa050478c97951fca496c1438fc682cf1a9453d97c90b4a4b9204bc0971dca08940b3945d1b29059e04b8ee5044a0ff40b38f1902ee3fbcbb08885107e09b48378fe682ef1a9412e41678352528474280dd3342096a04bc14b1e9e17e41fe8203012e3654a608f190332530478c859902963d3c10185f90ad643dc742805f27aa114c7f786910c4e2244851815a812f15ac1fe92dd0ff21fec422889504da189c7f3869108523fba023c0471f1601540c986a304bd011e00f8f8b00aa025c78c81671c2216743518ff902ee3b942c281bf151e09847a7817b1b2a011c1e8843682f7007c1fe802b02f61f248544261842e18249d5417b874a42b455d80df1fce0f247f74177803e3e2c02a80971e32059c708859d0d463fe41fe820f006a603c3fc87cb087602dc7a7809520fa3a14229924282cf16743518ff925523b940a58f4f0bf2080c0b38193032e36544968e8510ea20240bd81771fcd05ee01e817a82cf4aa4772814b1e9e080c2bb859d0d46059c742983f0fe2248c0ae8d951fce072c0bbc3d10b05059e0a58f4f25523b94351816b1f8e059c6ca81cb1259059ea4f87f121ae059a0b5c1c904bd059e02c81411fca08f4143817682971824134409780aa16747c586a3003e34740da94d3031a0054037806d1fe61614aa291250d0a096c060823880ab3e2c00f83fd1ff6015404b8acf1b2a052c7fa81671e32067c0b58e1101b23a14a4e982f264e3f9c213841482d716546ca83fd085610b47f78fe72f7e1a3c2b7966b04d9059e7c58055012e2b3c6ca82270352476c70880df02d63fba0a5cf8b00aa5dd404bc0551ff63e2c00f8ee5012e059c7fa814b1e320984742949d1e9e0804708842b085a04c47f78fe7108a1a3c1d488892bfd098677281671fea052c78c81990ae201547fd801f296e1ffc41f81311c2200d417241318ae20ff4215842d1fde3f9c01e813082973fec0b38ff50b2a3b942b8809700aa3e2c00f83fd02963d3c1008e11085610b47f78fe70d1e00f41d4836f107a21143f78889299a171474283a73241052e772814b00aa3e2ca4e8e85274e))) (q (ReplayFast.packedGroup 6 0x1e6276807886d728c457884ed0a4614e443b87db107221bc8d9884b10d645f45738911121a2b943ab952b065e1e7457a84cb0a6613343838703088e2b74330935715d201e6bb3807d091201e48de80c701960ed4080836a888f2a74902835284a32bc427685230a7221dc41c886b10220cfc08d9255018a111c5189431072e2b9c56e833523ae0d4c18582bb31921c4c28282b7241a05c41288304a86349540628af109da148c29c88770fb65d9c574444795da49540628af109da148c29c886b22fa214c573844715b94cb62768523265950aeb7f813aa847128c9c980a530e14b4e74f87751d3949ce364877524e5478e23b84f925a6478a965c477066a1e6428585091d8613349654f4b80fa5ce42448f4aa83b4e2c54e44c5905e20dc4299199098950561df83cf09d1504606096f4a74b5f9c9d28efb040e3b2a9d2c1ff041a3d9275cc153274938e66d181971e4d38de71c8eb9048e38da71cc24d048238e2a01c68b0d1a40728e2d79f1f613eb67d68f9f1f4e1a347d44fada38a1a443478faca38b47147d043fb8aa65aac1fd53ed87e210ca0fad77103e94f8e1088faea7c3138c15b53db8e9635b2040c11101014eae0f696f2a6ff13e4a1e520fa41e118a9b8c22702cd470ebce91c304f54db6388994aa27f0304323940128ee4bd43ca875d1ade44fa9aec48b1f49320e1af800908a610ba350c4913065100e20186a1190611fc6485351817a582a9a3c0c1268d3d467a8936ea6970304b66534789461c6c8cf8375284e57ec1f9933b0a421d8ca1b52b98cb62062475c0ff25710ede1db88eb07694cf6cc7934aa65b1864ba1944ea64f15542ea8711300d43be87781faa6231a447c1530b8baa5cca69fcd3f1a4e12b46725305873a4192981c48d01d14bbea15906506e545ae282916aa5cf1c442829728a5c74b8ca7f4053811e56d4a9b8052a5c758f4a509254a5bf3bdc7ed81a11b454b6e7b782e11e7d4b562929706a5a318c482491af2e9d43de2a5816521ed21d643a9414a59f51ac7dd521d89ee16ec90e96da988331045b5833718351d660278758a57f109cc9752b7a3a64b8a955c4f309654a5671687751c61444e3899112a5275a14c0c528d92a64d245c84c3b98665ae461d52878912499695c886ea4c71b246b6525f8caa4ff292dd6870a71493e5ea96b1177521f63a9875510f90db61b686d3276d14d629a92652a5148ee32d92daa45b0cfcb42522b88ee033c333937310d6214c8be84430a260cf23ccc0cf0f3147f680182df1eb5478625186e7291a41fc3a151c58d163e8a8bcd5f317e545be0f090c6a2d71c449275149b1ae450e19d8b08a283136438a92bca26f01ec9bb512380e64dda890c4892571446e25191dc8f3311dc3338798a227347c15b510f872e4bfc282920e867b1c2419e92bea1fb0cf49ed50fb8cba2f5a3acd0bf0eb143de31c950a9967120c65950e1a8d259a2865c66728a94316088956a98f7149c63d4ad18d122b4244ad69f11290e9e2ea83a690270cd4409504fa09e45e281ec4df207942f6aef826aa167222ca184abf858a2afa857d6552c292b4ebb98ad2a15312a4290411d823a5a6a338c76b0ce1429ea84916a911b1c3444648438eba210a84cc11b218941be26f929282eb14b40ba5067aee259e2828d7712f4d413e4f69904a09b1dac828503d89aa611a819d547219d3fce38898089fe314949884cc18ac25f0a656c19728fd2dbe6568b6f198107d684f887903e93fae33b996d0282498a7c2c33b15f907d60fa81f329da10d42a5800d2a3a0e227a5d2f710dd3d2616594e69e33033cb3a4ee18cce482a76fd43b2546410494a4eaba51a4862627c477189d37c6a988144841f37b41078eca9bcb1434285932894770cac1968a3a9b971b246844db182a64e140a24d7d8a46186cb6990409adb149c8b74d098a4e342268fc4a30a065fda37dc2590df5198ea3086629a374dcc77194f89a33140c39e4d09ae32505a670c503226e247208fc07d023d32e619582c1069d32debfe882f0a1a142c41093289967149405a98e8995322e483388b9090621b4427932c993f59848c296ca992f03146df4c898d925c2a63dd6d32cc1090e1218f3e98f3122c03e8865109646cc08f90e098eb2f043688bc698c315249f0489d9bfe31847d741df83be497a3f2d56306a90b0e92a996681030b0c040889d0fca04aa639cd271a76103c66a4c719b36354c2078da698c3103c7ce4c4d833235ca625c07d2c31310e1b292b885631b4429584f10562505a2f9c07d09fa0b2c2f94c398cba482a61ac84b236642925b3c2bf02220cacc534b3f8916367a2f9c48b06aa17cc2dc8c9f10652c06a0885c695fb1d5c1784ae1a616227a569d61520792b4659f98e2959f128ccc94ac9ac7a495432a9286957f1c0491d4abba3c20d52547c65908f253e2540c5530aaa1db251ac4792f5d28ae0fe8326853f0a8414f4a27865659fa3f3c0ff23f91d3e16585b900fa122cbc446ff86f24b3a37dc1dd1ae9187e9f591e12cc9040e16596cb106646cc432883122da172c27f86d10a561f9c27889bb25b21decabb84af02061bfc37d874f239a187c9ae49df9cd6037c6d949dbaa562e6a4ddc52b2c0924fe123824d1ad9248e4588e9101be36ea458c0dd01b2387a456c8ad1bca03746d848ad81b2037c72c42a58172) (q (ReplayFast.packedGroup 6 0x241af8d9b1b3e124ca7d89f91232103c625456585ee15842b2854f1289193632682f7120e004c00d884d0116239c004835f12d25234bbd94fb277e27aa4b4c2f70ac215942a78a21128b19bcc9d81412fb5241e004835f06c24e548d48a208c9b004c00d82f7109a022c004835f0c9a4e5424989e9128a12246cf464db1fe25a432688e709f24b5429c88770fb621ac8be801300360bdc426808b0aba0084241890713c22804a84807d278e26c40fd892b1af21d2419799b701d1241e473801300360bdc426808b06be241c03e83671b35241e17b8965109b00241af99848f4327a4a8489ac8c9b239c27c82f706be275ca4689ed1256271c4e19509090655b49e389a910d621bc3a4833b22fa212c32686550f421334384899531d61414c5d89c08c9b13e4ab688770fb600241b1993b2d460314bb389c0864f191c49b42f791ce25fc17b832709e625dc24696db10ee21c43ed88a3109a1844326869511da240e32a993b018a5d9c4b2484d85ee24dc326c977064e13ccb6d88770fb6123417b8a310c9a03ac4b480ab0c32103c94180ff109a04ea326c977091a0c9c27985231206195492d85b114625b6c43b87db0c9a0bdc1af807300fa4c34be089dd1116186406289e901ce0c94055840f2d8204ea481ca3112ee0c9c27996db10ee1f6c246864d05ee0d7c767993b093e03149bb913701ce01cc055930d0bd2240c30c840f120e4a0c1928aeb81fe04ea518c977064e13ccb6d8871114612341af932b0d2a16c432a8ecf32765f040629122926f0304b92432792ee0bdc27c96db10da45b449b80c12e4a23b4308832731fe24662938918926f193427c96db10d628c449b8968946345f41af8013004a008400d948d138e63ac9e39505133a1d248bb8a02926f24dcc7f8a00926f24dc27c96db10e2228c43b87db10da45b4246864d06be186448c932b0d2a16c432a993b018a03a4c5e832692330d7c1b1891d0d921de43a4951c91db00241af836301824f12326c97f0a0a25942818505064e004c00d808b05ee0d7c03e848b0c9a5edc6cc836712d1193606097250c2225dc245807d00120d8c1b0904126ee21c406288a32d8a118a193c00906c60d844f089fb00fa122c81c937710ee21c406287db1146118c44596690caa127c05586950c225c9217bc95f12ee25fc473864d04a20bdc246830b207221b443b916d10720d541a882bf12de253c291871311da0c9c4c5861b1a365c8c32a91a5131d23b6194950923d2255c197898e8c9b09442ae854f1232192c3268a3108560974055888b018a23b4a848aeb15da26d2575c0ab11160314476950915d626dc576c30d1f152bae2468fa491db23b44e696df139528c617b972f027524662ae802103ef07dc128825d11550bde1af80130aba153ca46864b2a02247486082f7026628c217bc55d0a9e192c1288363064e04e49e3971305ee24640644ae9841a3b62573c6a90d3e3b3a572c32504a12b8e062948495bb5c9421884930c9528c62ae802103ee08e211bcf33046e0942478c3132ea522ae7c58f3f040e3eba426c32513151fa696a853a8847284424189f6847308e4478825195ce2bc42118a3109f22b7457a88ab15ca0c2cc64832704a22b8c1958cb90e02461c3f48833106e213457780ff10ca46cc8cc86c921624854951853d075e2ba2128c251246e2be256fd1f720712b76455842304a22be45188ae7064e2b7415f98f515c52b76211830b15e21d6c38791e9263e0ca48c38aef09461b9c260948d0a065e643c6810b0e7a4a3c21093070bc64cd2455caf108460c8c57b8ae7061622ac51884f9319247dcb2c48abb0aa22aa489c4f722be5982211ca3104a2108c57c490f8a02046c251964724aa1c4c32092ed07ca5baa211c91308460b6c487909a92272b9c4558ae512262b7c43b883915d6553cbf98adc95d7108c56f887710720d4cc7a98c895bf108c57884f92cb248dc57b49178eb66332439c8732cb1244ec128ae488472b8c48b8adf15ee244c455875b15ce2b8c15f811115e213e4419883710ca46cc8cc93bd0256410407f8aef0276128c260842322aa130c364904521212b7e5738af109f25964be3887715be2a7641c98ce922f2b8c4558af10ece05f49b4951d15de410443b883912272b74c678ae6829305240a6828c921f05540a989170ece0c1a455caf904a3094451842ef8c761a82128cae705de0b2c1288ae715e23fdcc32425191562bdc57382ef0596094457784a315e24dac194986491572b9c1778af124024a82177c8ab15ea0944577890f15ee0bbc572490f84a22bbc2818ae715e213e4251876f0e965964435887722fa1f6ca9a8d1f0d921ba46b6954f1226243c571833f24aa046c0628a9d059e5ea41f29098953b243c489825115de2bc454e941d226e11dc2418af315da52245754d1f95e2149c1288aef0a062b9c8d080ff1a3e455c54e920500f660a268fcaf109f25964435917d2a6a2b8a455cae715e213e41288aef05b61d5c1978af50a06347c57b954f0a4e472c6b688ab0df21b2490d4d1f84a22bbc281912d0eae2b9c2518af1291a1b9c260836501fe32ac4888ae315d21c4c08d9129282a41fc54e8d1f3145244624492652e71243627b9510888f58d4b09905a84a328c41288af115ce2b8c1b5c4ed0a4614e443b88390666464a128c25106d5) (ReplayFast.packedGroup 6 0x264af8977001254244ab80c300361b2447382cb09ee22d40049505131d006e473802506be130c07f88ef01860b2c4b28013ae7201f491140098186009417b8021001227dc4eb951511f614045088423059640dc4f4924710de1344432884b2366047cbbe400992ee239c4af80c3002624ac012966110d645f429a88770fb620e417b95150a02136c16597fb01860b2c4958689001203c41a98329028a0314bb389eb135a59444cb40138a9e0084061802505ee155ca8a85010026100c2f5849f13d2575450c4013804a0bdc1af80130aae153c00d84eb0a02022c20185eb093e40748078d9f1d9e51c41d6865513ba5af44f2402181860c9c1b18ecf00425c9430881f706ae275c4e5928513990d5e19382f7004a545426c835702820d8c3d8892b0a020d841d841f7864e0bdc012951509b20d5c0a083630f6224ac28089c106c227a2010c55d00420304215813703ed0d8e1ab832700120d7c1b1855d0a9e114c4748c8287630c9c01282f72a2a140406188fb13d22844b7e8a1886c3030c1b0966111ee2854165955e86c3030c435886f22fa212c8d9853513d623f43a78a1a86af009400482f7278e0c9ca8a84db06c615741b0855708c60ec40a24327801200941af965b064e15842a781332ef2130a193c00906be0d8c2ae854f15b9044e1888d0881870bdc4c3402581860bdc00483630cbe0ecc01289d713a2271c4e186d11342270408988612d4619541934113818600944eb82f713a2271c36883b3138615842a786ed0aba19248d889cc804b24ac1d980c300120d7c1b183610226009450089f706ae118c44592ff0d4a631c4f4435785ee030c32f80251402044c820886d0b960ecc4fb848311760314c25951b0cbe240c9db840f1099009608984ef0766197c0128bc10da213dc0049659122621ac436899b22fa45b429a966d13f259444d740258226197c27784f711760bdc061800906c6101476796a308ca14dc435917d0a6a0094a8d865f117613dc76784650a6e21bc432886d22da58c440e8357134226c4b1e899c86af26b4b1e8996804b197c0618013004a008400d8a0306ae26844f54535866a49f2202c11309de197c06180090caa19dc193835709064e32193c3b30cbe0bdc06185610a9e1bb4004835f20320c9c811938d092a53ea193c4830cbd044e193855d0aae14d433f865505ee030c2a783b30c92197c27784f711761584376800906be1e844fe811313e2406481684050a6e408c436845322da657cb3689b68f4313dcb2c887710e220e4451982d25fa20644d79125133514d632f84ef09ee22ec0618ecf08ca14dc435887722fa20e429a8a1930ba2884ad592fd134514d617b80c30cbe22ec27784f71d9e119429b8877107221b48b6886b22fa153c1d9855d0c9215843768013004a008400d853513fa2f04482951f25fa280c4d89125129d14d627b8ecf08ca14dc436916d10d645f41af86d12cda4064816853513e226bc482996113f114d6c9d80c51d9e1194207984a89df0ecc32f82f7018627fc50e89f509da13bc50b944f10d621b4438917d22da228c482951f1032287c4dc865532c113be32f82f713fe13b41d989f50186287400483632cb221ac8be84ef2d46279ca8d89a089df0bdc00486550cee287c3a583350f390ece00483b3092663dc06182f72a36240a1d9c55d0a9e030c3d0864b07fa0bdc0098363018223b499184650a6a261c2b082f70a9e030c37685570bd640a4718865f117613dc1d98537032621b42e5916d1232273450c89fd13ca59b427796ed136d24661af90190ade07f42dc86231286026477f8fb3042e3da245dc0c30a46149c50047a185ee030ca8d82f7018615842a786ed126e5b3a32fc2f7018615842a786ed1416284432f87a11232281c45d8937205a186c12848bb85ee030c48c8a0b0cbe15842a786ed1f661e842ae85570c9608ac10d822911da22eca38902892331e8417b8a0b0186197c004835f120641623d0c2f7018627ec505865f0ac2153c37689ef0f42240c426800906be40642028367204612544f1490385ee030c2b0854f0dda2b9c7d9484d85ee030c2b0854f0dda40b23d0c9ef05ee282c061865f142215842a786ed0aba281c32491b08a6b030c17b951a8227030c17b8113142d0c9e4c580c381860c9c29a80c3120654242ae802103f624ac19293c72a0a0bdc1af81330f423e2c42689ff137224e496d87852129213617b8a8d278e1d24a849505109a4b5429c886b10ee45f441c8907137e23f41969878920f0cd4958484d909a26d2481c53501860c9417b822b2dca1e52426ca1530e623da3d0c2f713b227444d489cb25aa6502252cf3f1f6209147c940c3894a008400980c30a6b0bdcb97813b0616239c4af8977130e3d244b744a586be00249ca801b004a5424010801329e212943d089b4894b129409b835f00124e5425280ab00360094a848021002653c429a87a184a224ac326c25d2b1d14d61af8009272a5424a82876f05ee26e44df89b1136e1bf4291848d309614d406290610f4112961af8009272a006c01295090042004ca78825106c61294b92928f04ba552a2b2c75730990bde4bb895f0aca193417b884d11ce13e4b2c886b22fa21dc3ed874b12560cd4481879c8acb19342b282f7109a27ac244947b10ee1f6c436916d11ce01f4009801b0116)))) (q (q (ReplayFast.packedGroup 6 0x15862ad95bb2a021bd22aec1b50e45155e2ae855708da11dc648455d88f212142468c8c8aaf328c2418c8e8a9f00248b5916289df3d1c7ee82091c19116600484d7073a116422898c50f12096435944c38e1e1c4c1a3431f8012523437385030252139c08d91f304f25e6439e82d11086175431792e8861318f412842bd8df60942094c12912b50a16b1d825082530a144a982bd131a0cbc4b988e309f20c24439812913110c2647184c30596260a094c97309f20a144a982bd131a0cbc3ab8353105e20cc41b967122fa46cc8cc8983099604a482080ff098225b215ec28512a60af44b98309080a252c471832b2f8e0afc4c4834f2c760c341284309906e46644178821050a254c15e8973080a252c47184f92f8e14e44c4963b04a23794493428586c626244b9815302aa0c244c688e30e9613e4b2c886b10ee45f441c9177129648b419f831f050a094415d96ca857b25cc15e854f12a613bc185968507da0ca44c6922d11c6634c4a544ef81860af44a9854f02a60554184898d32e6249a15ec2bd13121d444b980c311c613e4be39659129621ac202917d131a54ac19784ef1305153e4c482bd86ae0af44c680c30eae0cbc47184ef30e6260a29bc757195513be26189270cb6382a261c8e302a2055415d82bf1296046cc2f4443a3ee5b6a15ec2bd06af0d8c4a942bd857a030c4b984052caa252c195992c857b260c00485630abe15642a8931f0d0210e415e836325190af6493931f0ab2157c340865502a60bdc22194730c2212f4128962512e60d5c4b6896709da120415e44bd83ba127e1868f4e8887054c192864d04a1108e4de840513210d8e1918362880b1c6c0a88155068a046c15c43ed8ece53da1d9c6a904710ec63a4875713660c8ca7b43938d925c52119c2331d7e09421b1c76129ed09768c5825081872f8c5d48b1514b613e41ab8bef066a09745cb875701860d4c417883306c645f48d980ff099604a2061ca5b17520d5c5f7897d12f2030c12e8b970db22fb458a83611706046c5ed82bb05962fac28184c10e2652348f080ff06ca24445db425d80122ea458a8a5b06ae2fbc1b08b8302360cd412e8bd101862f6c4bd833f24aa0354069955506c60d441a9830b05760b2c163813b33622fac55985032a02243cbd491a1333a5ee21b1cb1517520d5c5f7833501862f6c41788372ce245f48cc8beb31aa13045f6436189f2633cb458caa86af2ea452d825d17a2030c5ed84a3162a0d5c5cb876723ba2f14b0188b917060d7e54e887686af2ea452d84f904ba2f440618bdb09462c54196986117da1d6c8ee8bc50a4a22e4bfe887706ae0c2c41c8655122e0d4c9758ad284bb09745c18b151752033c23b84c5319e296a12eca5b09f210e458a8ba92596033c23b8bef0a7a21dc3ed976701d22edc03d8ab301862f6c2808ba909462c5408d83452c8e669c93383612c7a0cb45cb40c3962a2ea4291904110ee20e40618a5b04ba2f441af8b97065a1e64c678bef17061d941a297630caa0d5a1afc25d17a22ea452d904110ee20e42918b15319e2e0c3cc912517dd09765d48a5b0186410443b8839162a633c5c1835f04ba2fbc33c963c84bb00245d48a5b208221dc3ed8b151072633c5c1835f24aa0314bb38bb7072e0cfc08d80c30ab6154c2a5897b066a475c1a9830b05965a745f5825d0e261414cc5435f962a2ea452d904110ee20e4c678b8301860fd42ad886b22fa2e5c19697f306a60c3c15d82cb17da2fac3af90a931ea148413f8bef09ba63cc3ab814130b1030e1af8bd1162a2ea482088771072296cc678b8302361f6c2918799019e11dc5f7976701d20d145db807b334e2acc1b0832d172e58f43b3868101860b3cbd44361962a2ea443b883914b6633c5c183450e36046c1a9835705760b2c32a82b317d658f4a9690ab279d0d7e004904106be21dc3ed8839162a2ea44bd8a5b319e2e0c08d8361172e0cfc92a80c52ece2edc1b18beb0596539c1a9830b066a2fbc8e9933326b609cc9a4436380120e5c58a8ba912f61c4c28284e9094e159c1b183352ae62fba1b1c35319ee0aecbd4825e86c3002458a8ba9208221dc41c8a5b319e2e0c3ed886f2366212c435917d12fa25e44bd832d2fe60d4c18782bb05960b1c5f68beb156663d43898bef0eae4e043ce84cb099a1c1c38186550cc201e45db8397224e17a4979916286bf002458a8ba906be0d845f7833514b6153482088770fb620e44bd98cf06a62e0c15d82cb058e2fac55987130bbe0d8c5cb92552462031413897670b2e2edc1be8087072e5ae428297c107b50d8e58a8ba914b6410443b8839319e2e0c19a835305962fac38982c715660aec27685232ffa1f6c43791b3109621ac8be897d12f21d5c9c0830f0f3a132c26687070e062fb433080790dca449c5db43619752296c820887710722c54c6795ab17050d7eaa28655208221dc41c8b151752296cc67835717060cb4aba435790ee20e44358811319e0d4c5c182bb02360d14a7f814502e2655a193c54928890bde3ad84a3122e1b9cbb693f7219e0c9425e42c588ee07de03d98c081871c6c3d8865517d62ea452d84f912fa25e423b853d023621ac437814510a6219406298bf30da1114221928103262edc1c6839307da5534bbe90ff25362f6a012c00902a64e12010c31f04a1006e08882c51dbd) (q (ReplayFast.packedGroup 6 0x1d2cb91906f1afa18443108ba3018641ceb668ba0a0df148c3cc8b08a0b7410443b9255018a0c8c82d912510720c2c3ed9255018a2984ca3976715724d5c5de505ba08221dc41c830b06aa0aec3ed852309da1c4c8eb905120ce416c8378a2513262942837c7db10720c2cca397671551419e55b82c714bd416e185874b230235f406150518e260c2c58c8a390e965d9c93191271615412627b93daa063148cbfe4ff7857e3e9e8fb97089ee762345da469b8d3617e27b8c76106460c127a4ce6b01b237da79ac58514b628c411b4f338b16192a50dca1b02f93bce4be84349dc7162c6f14edf8d323b8c29e4ecf8aa60fc447d4ec792da19024f5c9eb086d3b0e0a0896686730ce458d4ebf95fe2e9a75cc503333138c671889e719b227f2718cf35028239524dfd3d902750976364825c93371c3438888e7041e1e4a128c99b04a10c96192825083fb07f44df41f983fa07e24dbc1fd136d37c60fe990e857b07f415e42f383fa0bca6f1c1fd21f120760fe881c9b6307f4a15445983fa11626ccd3ab04a12c0e0fe8b029a3f07f46f84d1b83fa436a4d6c9ad04a1337e9a58250935326a412849a3934609420fac1fd03e926764ce825099734dc41284ca3a27e09423acc75904a1328687b8250992353741284c8fa7d20942641d2bf04a12ff6acc825093232644128466383fa198a5f7c1fd2ce52b3e0fe8ace854b0a9412846c78d8e0942443c1fd110d2fb60fe94e897d707f4cdf440988120942338c67104a117762ee8250930f261c1284be3b35a09424bfc97f04a125f64be8250905b20b4128412d83fa04b25edd40104a12f460fe93dc978b07f4c894bb783fa419a5d4c1fd22792e5e0fe8f70970707f4c864b3783fa63e20b7c1fd02dd2c560fe912c95f307f48284af783fa467257ac1fd29d915160fe854495e744c41284af183fa59ea577c1fd31bd25964b2825095db07f4b44493192620942573d83904a12b7699082509567616c1284a5b83fa606a518c1fd26cd2886bef8250943f07f48ca4a1d83fa4d3250dc1fd2f4928660fe9784942f07f4bb844fb89f6094250ad65b04a128460fe9368941707f49b54a07adde0942501d63f04a12806ac9825093ff3dcc12849fd83fa561a4fdc1fd206121e60fe887893f307f4acd4903920609424fbc1fd29c127d60fe946093e351dc12849ef83fa4b024f6c1fd26a927ae0fe945a93d307f4a1049e783fa54c24f2c1fd27bd278e0fe937a93c307f484d49dd83fa453a4ecc1fd213d083e10782508c6718cc12846318c620942117c22f04a1089e113825082c7058c128422984520942116c22d04a10c861908250843b08741284225844a0942115c22b04a1088611082508183030412840bd817a094210fc21f04a1085e10b82508437086c1284219843209420f7c1ef04a107c60f88250817302e4128416983fa05a212cc1fd04b107ce0fe81f28c5b18b4128425784ae094231fc63f04a1193e0fe864e8ca307f4328423b8476094211ac23504a1191632282508c87190c128416582ca094231cc63904a108c611882508c9707f432548a583fa22920f6c1ed04a1191e323825093371d743c2899a9233046cb23441787ce147c9098416864b1d6ca8e84a3064a1c6c9758345023663c4a3b80c10c8e576c1f9891909765ba24cdc6431335156e253855b0eba40fa4ebc33328092746a088250939b213488d49cb861a0d52236c46d239e133476149c792da1d0a4e1ccf319ea07fc67349c19b2a35e41028d52937f4334c8849b99f4e081c79c49b790f25dc43c64055a1ae01524dad44b0f19068609081a129de020a4d9c4f514a126c6304820280130024aec490f8012243a4d7c009284526b6004935093530024b0049a380123ae24cec009268d266e00492d0932f002497745978012165a4cac009256d26460049292931f00246d846ff80121bfa152c00905491b1e00486c690830024420473b80121cea4c6c00928a50986004826093170024c37437380120dca4c4c00932b1177600485dc930f0024b4e498380125fe24bfc009166d25f600494b092f7002483749798012666a416c009105925de004991c92e70024c7e48c5801223124b7c009328525b600491ae92d300246f14967801246224b2c0092b11257e004921e92b700249294957801249024a9c0091941253e00497f489f7002427d45cf8012173a4a5c009221118ae004862a928b002496649378012471a495c0092d69249e004945692330024afd441980121062489c0092b09240e00495e48a23002428848fd80125552465c0091195177e00485de91f7002497048f780124d8a476c009246923a6004934891cf002491248e380124792461c00922c522ee00488c2916b00248b3488b8012474a426c009234d0f9600483e48acf0024839420f80124122101c0090acd009e004802681930324b738203041d20762a896769033206477981ff1eb9206610682071d8d203696f880d034606946c8480da40e3b723d0d8d116251e26602861917f91d3e00484e100ce421c01346fb894643acae646ed801213a4c37813d01511ace2c397488cbf3b744a18fce8c9b250c80c463d99f243b466f462f8b52562a179d36905e65dc429045eb8bd607fcce145eb9dca08146e745638ac63b946e782111df5158e2b1880d1ff1158e106820b1c59) (ReplayFast.packedGroup 6 0x2f4a1c0c1350bde0bdc52e84f902720c2c5f891410a4e5ff418fc32d25ca2e6217bc4a3027204a4387850305ee61544ab9227145625bc4b3971b0dc222d4337813113120b4412b86af0d6a18fc09f84e922d6126217bc13905ee030c2818129026a04dc25f91a10d921ba437086fb0daa23a442d948711f24e641c0840327460c7c2e08b8e91f3140c8d086e90e1e128c4c58397073a2734b46485b8c1a5474426860b2ea11b5624686d48df7128c010876730261bec58a99bb15f51b5636a831f149a2e3c5838b9106ea30e45c646d5861617042938bd51632033c26297f28b830c2c29d886d10ee45b441c941713690c7e18585250a7621b443b916d1072554c1a89731173504e609c85ef06160c7c2e0834f17322fcc1978a668b830c7c09c85ef095617044c0898514ba2e6436c8bf28b8317045308139149a0cbc18f830b0daa216a2e0c31f2e1221b48b685c10616456c36ac6c90a06583a2e0c31f2e1221dc41c8139173a60b458d431f8bde0c7c5f985c117e90c7e18f8a5f0bde29742e0c8f9069d0c7e09c85ef09f20c7c292853910ee20e42e0834f17322fc4572982b162d170627c831f0a4a04e42f7830b0daa17045cc46d582720c2c27c831f0a4a23e45cd85c1865e5ff218fc30b235604e42f789790daa136c08d9051170a2dec2e0831e92f313e42f7830b069e2e645ee832f20611b562f786d5178e2f2447cc13509811b5618584f9027217bc36a8b9917e20cbc3ab8ae52d325ff4417850d10424ca458b46d5826a13e42609501284e41441b28bbb0e261224b9c807d0c8221bc1c692fa827317bc09483230daa04e45f88a5f17ea2f241a7905111a2128c281811b0e260cfc4bc81352a02509c1b28bbb268a4ab47a541398daa17bc094813917e629845e5834f09f25c2446884a30a0621bc4bd89b70b82212c3a4911b0a422f5c1f9898b071a04d4a80942706ca2ef423b918e82731d2c47c834f0a0604e44dbc30b09f235b4364960e91f317bc1858a5d2e1221dc41c91d7162d1b5619180210daa297c5fa84f920a24954400c0c519651b5665480208bdf0c2c2f784f70886030c40086d529ce0d5441b91992e7222e4bbf847711f22e445c98b8d05de2e3a47cc5ef06161b545728355106e4664bbf8477117213dc29c882f1042110c06191d91bca2c6c5878b0d143e5d0236ac6d50bde0c2c7d3880114560c2c2f784f70886030c5cd88f910ee20e44dad7f3163123e627b85392efe4e8c23b863f19be2f52400c6d5061617bc27b8443018604a41918355106e4664b8497390a725dfc5dd93a308ee25145ea46d58bde1b5452683230042327c52f46d58bde13dc36a8a5f2d4a21ca36ac30b0bde476453084f715ca48dc4e58a3b196e28e22f7c2cb0bde298436a8a4d065e59c4950969915ca297a36ac2cb0bde2984191813914bd17be3908ad3059613dc18592371472297c29397fd065a58ba09cc30b334a28e2064cb150dce13044ab89b723de04e4386895f019117060858380869f17bc1a785c1149d17de2828b9e8b830d3c7fb830b0b8217dc36a811b17162ebc1a298f5208205145d68877018a34243ed86c91002030c89b8aa72252548c5cf4801a47e1ee6bb38b9e8dab17dc2e0834f1fee04a45bb8b8b175e2c2436a8bad15ca1d6c98f81dd13ea3cfccdd8ed313691b56820886f23665c3c553870f171604441858d090d921b545cf85050bd21cf236ac6c9208221bc8d9884b00fa12248df92470b620aec39f45f7869e2e922e0c34f174a0d3c7fb830b11f22ddc5c5904110d645f46be8ae5175a5b5c68486cf0daa66d48a1871302362c244ac895d0e0e4104435917d0eae1e742fb87b9110a1334437884b0e424dbca4a80c310022e8c24198bb173e170428285e3092a34a49194d7da08221dc3ed886f2366212c436880f10d645f45c5875712b2257418591430a661e7426884cd0e0e1c0c32a8d7d16124dbca4a81dd01862e8c82d866100f2084c5cf80b52d722e8282dcb090caa25644ae85f7028201e44648b9e9afb410443588210e26046c1858145018a35f455382cf05662c2413197e89afb410443b87db00f644dc3f6976701860aec8c08b9e91f3148c1a78b8b1fee3aaa1a7cd7d11f20c2c1a7904110ee20e482d8b752fe62c1282dc30b20b50d3e6be88f91fee0c2c5bf8b93057e0cacbe3834f17be20bc57288212ffa3794588505b857e461cb5b96dc9afb295c526830b208221dc41c97f3147123e66be905b147235f482d8ff71622410443b87db0a46046c18597fd29ce0ca41638145018a5d9c08d871305760acc8428a9f11f22c2a82dcff706160cb482d97f3105e6184bfe882117be3794572505b865a0c2c8184ff789da13e452b4d7d8e26046c1858a4d1726410443b88390fb62c1c1a891d7328e0ca4a738b9d154a051415d80c525f25d9c8428b8d11f344a42829233334e42aa2f7cd7d00423fdc2f788f930aa2eba47cc32311f117be19198550bde414482d88f11495416ec2a85ef0a4613b418591ab2ffa0cd458250518616297c8d58b868bdf0c2c5308b89057e17bc8c34ff786162dfc1918ba517be3fdc52b4d7d861649540628d7d064600845d28bdf14ae13e4b84887710721f6cb659947224a0aec5578be123ae41426bec02120b60c8c09b8bad1afa44945d74d7da08221b48b685230616))) (q (ReplayFast.packedGroup 6 0x2fa210ac0c9174e030c185825317020cacb1b821484a703245d3830b023605141a28be933222c4a10ac0c9174e296403d8ab100fa2ed403b813706160a0c195834b105e2044178813f042a031c16a8e0c818f032452c807b156201f45da80c30a0a17a40f180c6842b03245d3832b14b201f45da807500ee04d4061897512e203640978bc320c2509c5e78bd902022c4c32e825303ba078484e412f81922e9ca8f80b515ca2f9a063c0c9174e296403d8ab100fa2ed42f4872106160cac1a588350fae039c063812f1c11078e064846508f245c45e7412f8192296403d8ab100fa2ed42f485050e420b6c03b80c719a237e48b581bb036237246eb812f05ca389493384c3246504be2bb857b1c46389c11490330a89031e18580c9174e0cac1a58831101e20bc410881b018e15c42b5856d042a2b943bd8be6818f03245d3832b05da296403d807500fa01dc4ba89710616171c44180c705260a3438282650a8e1ed4589812f03c50bb638585990525031e2cc88831112435c4349097018e0bb413287ba85e30bc416a87210bd20e0406c8e131be606ec0d88dc5069e374a1c0ce671d0e06ec0d88e3d1c920d3e2b897cb0b322c02178ce7901b2380a169c0c9174e29648e68bb5024a04ac95180ff09e62f945ec84c1284e2f9ca8f8bc2827303245d3832306862f9ca9a8be88193032409c82f107262eac1c0834f0946140cc919099067e046c17a82d287270324191872102720bc45d780c902520c2c5d696610e9621ac63d916922fa552496486550042188430d8b091742030cc9a96c917450e0619180c885e304e406482f130aa2eaa178c0c925ca1c8409c8a4f01920c8c5d684d90e2a1c6c09a8b77257a49745d24213b11210d20fac4770912493a064c0c902722e2c1c08bab14560bc45d28393175e287c82088770fb621ac4298213174207d420a8ba288b3276429084e11a3d105623b8a4f17562e2c58481dd019e039cbb380ab173e105498981f308b1105606199bb292219741f38521176e33ca0fac13901922e2c1c08a1f05ee477458480c3337607742468cf319f612440fa421382722e2c0648bab07020bc45d28393175e410443b87db10da203c2918a4f09ee0c2c24180b5082a2e8c58481dd31d2312c10980c5173e1874cb680c2882b032409c8b8b070202d45d58a2b05e22e941c98baf143e3c3c30892370f1a04dc85782d515f213ba1c9c52307250e3e437884b10d6214c03e984f071e4d041da42f1894604e40648b8b070228ac5d58415175e287c29089d902722eac27b838105e214e4436884f10d6214c43784a3082a2ebc50f852107ce293c58481dd026e116406199bb091a5824a488c791e6e2e845d18491173d116609492371e7e42bc16a8ed309dd0bc62518139082a2ebc50f852107ce04a4185850d0a1614945d091dd174611dcbbf886b1042214c58481dd29220bc40618329124d105609c830b0dfa0e4c286882316110e4e09c9148870304e45d58ae5175a13dc18596611a1221bc3649549109646cc1c08b9f0912047c5274381826a42c217bca15235228ac27191ba82631c3c094931f237647c44b4865517462e843bf8b9e81930bdc09c830b01922b945278bad09f21d4409880c3091a5f641a790391ada2e84281886f0d92466c8cf91a106ca23ac5cf413182722b945d687510a4e293c094830b161204c45cf85e30702648c387923f31da1b2412b8511174611dc067925910d621b4429916d0f02184435786b70caa125c9fe8ba0870304e452784f906160e045538dcb22510e0609c8a4f070256ac32a867728aa2e8a1c0c713023604e45278baf21960d3ca1a8ba2826304e45728bad0a4e293c185888f10da21dc8b687db0262046cbb380c5028a04d41a28baf22b60e4c1a7431fab5636fc45992f90cee5e1a098c139175a149c447886f236621ac4298489149e2ddc08898a10fc62a9c15d85e504ae2c24c918c910262195433b93751745032617b81391456293c27c831f175e0e0406180c9174a148c584833b08b22ddc1a38111329a48ac5538ba3026e179420a8b9f111e1f8c43b82bb0fb61cfcb34878b016a41ca20ac505330e19cc9ce9889082a021c514863b2d4d11665158139149e03245d2852309f21164447956d173e2e842f1935704b2510a22cc71302360bdc09c831f175e28ac584833b03ba293c094830b10d621dc41088530fb63e14176851504c6100c5d18499018a279c22c976719e617dc27444998e26046c09c8a4f221e04dc5cf9669016a62b45d0440388ee199c83443818272293cbe28b08863f04e45278a2b05ee1d6c8f4931f065227d458481dd19e6148418f80c33376123479b8e310896033c5d1431fa63e19543878129237625a45d1920b173d0bde09c8b8a81fb03f401340c995ca0c8c0948503019104e617b834f0bde04e41c08ad30e362c5c18f85ef05ee2f742918ff706165ff21c0c5ef05ee2f7418594e685ef0bdc2f78b170806297427c84a3027204a418581370702030cb6d844310ee0aec5698ab51072046c1a295ab2f525fcc0a2906d0d022e6422b84532e3e580a201c2f70bde2c5c52e84f9094604e4c09860d17325474196875b30c22fc21c0c1370bde0bdc52e813902520c2c1c0832315ca48dc4938b9903ba2e1456982d50282395c5b38ddf01b6033c5dc8f45092a) (q (ReplayFast.packedGroup 6 0x2f9c196875102022fa4cb991d72452030c417883110662ac450a917d22da212c1678bc324f658c426384cd23021b245da915708fe0852080c0c9174e00845ca8ae517ce1d4401980ad179e2c4c19680c717ca1c4c08d80c514b20c2c1a2813701ea030c0ba8bc302025fcc5da97eb1069040628284912466490c1148cf681eb19dcad540c7823603245d38033015a2f3c58980c514b20c2c16580c700422b945ca8be7065a47641a58be9106220d438d916d0fae59b45ec9435176a17cc03e80c301d20bdc23f8bc2818f031c0648ba714b20b2c01980ad179e2c4c4b8830b172a0c8c5f3955f02062fa45ec87672b56128c8ee9524818f03245d38a5905960c2c16d91d9145648dc5f440ad81922e9c18580c7018609945ca80f517d207845f3875b116603241458be5018e030c5d38a5906160b2c1aa883310ca00cc062882f10a609945ca80f517d207845f3875b08f20504940954d0b6617cc5da883122da20d43eb80e7025e2f0c09a942717b213fc8fa86cd0da62b9422c80ad01d201d403b91b312ea25c45c082d506564c6c7a1810103bd0a2e0648ba703c22f9c18580c7018609945ca80f517d200cc0a091e883c30a2c14681e1105d0a360648ba7018e030c52c8033018a0a2c41a87d7311a2ed41328b95106245b4a8f8bc30ede28ac18580f517d204a45f2828d2cda26745ec41e181922e9c52c80c7018611e401980c5051620d43eb80e900f62ac40738077311a2ed41328b95106245b4a8f876f14560c2c07a8be908721c8416982b117020444589832b1036204423c8f190cba55940f087e50ad60bb48d180b685631c3c08d8345059e44a415882b285a703245d38a59018e030c23c8033018a03a403d8ab1311a2ed41858265172a03d45f4843905763afc97c985105635ecc855428b81922e9c1328b95305a2c4a132c0c9018e030c23c8033018a0c2c191802117ce186c132828b17d21d9c1a1870f0f661954a7c912b2a0e227a145c47915c22a3a132c0c7018603245d3802106462f9c30d847914b20c2c5f282cb0fca195432c996117d1031e0648ba714b21a240638b8104ca0a2c16d985517ca03c4589428b81922e54063826505162f9c3a88a2b17022e9c1958a5902223afc01980c506162d9c1a58bb5105e20c441988530b9645b48d9828d17ca1c3c91f85e331da1b2412b82b117b213cc295812b095e1e0403983650c22428448a86af08ca0e3493b42b180660a4e3878129244e3b0a146c30b01922e9c52c8b8106563afc1a5883323662d9c5da84ff0e020ac498d992519122f62145c0c917022e9c5ca832b1d7e00cc52c812906162b944f3946316ce2ed44b482d502823d0a132c0c9174e031c5c08ebf17d20ccc1328b950eae094a132c0c9174e0c8c01088f117cd031e01980c501922e9c52c89710616031c5f284ff059609945f491d90dfa2e54191802117ce5b2c081813523ea20d45ec86c90fae42c47b94265818e00cc09b8264846b1d8c38d81292f66182c82b82b305720b640d881ab0306259411a42658e3648dc1a2811b0252449445995ab12de28ac30598bf0c72059412b8234818f046c21c803301921c4c063826517d20d1489288b32b561d8ca5097b32aad09960648ba70616240458940c781922e9c18582cf063e2c4c4808be8806703245d3830b018e00cc15d8ebf063e2c4c5f4826512022f3a132c0c9174e00cc75f8a5905962f9406382c71562179415d828d0252099451598c533064b5c26a906b3252230a132c0c9174e29640198ebf02360b2c5f28713018e443c5da84fd058e2ac4589828d05760c7cc738be9172a0c2c5728a1517ce2f0c8eb852d08fe20bc419877d22fa212c364938122ae133410ad8bb17b100ce064828d172a031c5d38a59061600cc5c0811b028a0ca41a28be916261d5c1a588332366382c48091750caa2f3c26888c9239a2ed2019c0c9174e29641468b95065608545728be70ea2094c01980c7061662a45da996d179e032474480cf1625094e0648ba7061645cc5f44033842a03241468b95174e0cac52c81110506031c344830b16262d9c1a58bb5105e65b440d8bcf0a62033c12987210a0a178c91f870f2f3a63b40c982571cda398466c8cd7026a04dc09f85c904ca2a0c2748e331b662214723838d00661f74145886309e60412129c283019229645f282d5157e398c12b97a2842b03241858ba714b20a345ca8b67176a28ac14180c7025208541298feb12d22c4ca318bcf05aa033c72b8cdb05e5094e1468283068d08560648ba714b20a345ca814509ce085429b8be8842b287c3d640c781922e9c52c830b018604d410a8b811d7e0444063807303c62e54191802117ce186cb658831106645b48d9877b239a04ac3648bb509e642c45ec41e381922e9c52c81110616094a063c0c9174e296406182151702044475f830b018e078c5ca825386560d2c418883322da46cc16941e381922e9c52c80c3042a2e040888ebf06160c8c0108be70c365d4cb658be9106620d41a1995d2366228c0a28655239a136ca7c8693176a16c40f14215819249541298b94818f03245d38a5900f62ac403e8bb500ee04dc09a80c306160a345ca825317020cac088834b05e208544188833027e45b48d9943b277a2f9427980c717b204bca14428d81922e9c185832324aa2f9c5c0975332be) (ReplayFast.packedGroup 6 0x1dfe19f811b0a0a17a41679129261a66c4bd4858d0b911c2e58484f9289e21dc41c886f23661c14582870b06520cfcb4c8b068e1713e408d880102891c165848021277a0afc07f835306520cac1998b071b622c6a37fc0210f1d17be5cc8b910cee5f6a2e7d125160d14c627c986086bf0d7cb8441f583ea120c5e444c9b33e147c33b983108b622642f7449f83ba198c24f44c78d06405a1fcc30910f212f21d8d661230a4bf2191d31f24124db433c88c2842b19cc2518501286a5aac38b86ff0b9e1e0a091c073042a048c19182bf0efd0c8e8fd8352842b01cc37e84ff0596420c10a83530d9220bc8be85330e920c8c8d68c1a86472f9c1919635007e1d92091c0530e0a1e1c27584c9098e13cc27e81230e160d4c0438085105e206c8be85330f3e1d2432a878123f2275c0b8826307f20c8c1d896352de6027c934802687f302140438cb119762834251950123424bb42f492690a420efc370802707f214c44b685ae8f031e046588cbb141a243c60d478780e608543bf4781864658d401f87651832130460b477f80422f9c3b09635007e2e043b2c11b067e4954182830300be09c44c7470580e62b5c56c9635098224b456a925509e62af410ac2bf022222f2029c07303260b1c1a9882f106620dc8be91b32332049407f805309921344088853324f6142c29c821517ce58d44969255170108563ab8b9480a701cc163812501fe064c8a8812b2442131c3cf927b042a13e427980c30e16195402987050cce2d845b584c116d1014e464805f2b6a014c0229985195d1c2e6428c87098231f210ac4c70a661d5c3cf927b09f213cc93f93890e0a13e4279808f042a0f2c8aa8b60842b023c32a82148e0b327465384c11949085682f8b6912762d845988b6b01aa26ba100c765042902c610080b08c4b080431246fb8252271a2b0c54b0ac10fee28d83fa8dab095c65046cd8e1e4502040c4fd01011b1e09488c48d77439c11846b7a8be08ca23ec12911c504e606e8138833b067423e46b595ca2742356c40512dd1a4e20289e08ceb00f4b3142bd82a20af2146c153051919c6316867086430c846cc4659836e48f2310c363214d08c69f282308c0f0a6c9d745f782aa1afc10145dd8ede1772152c0bd054917ce32186c68b8754042e145ef908226322e4d685130d170636f86e50a890b4e33a82d28a8b257c47387908477519c11d4541a3824b12298c3e522b2080a295ccf319ea081c67f410386ea040ca134515817602a2288c5e7037a19f41ef44ef8ea20b2c55d89ba893301c4013448fa1aa622c4f5445f818218fc21b4459833259ba22bc6bb0ddd10566738cf5041a33fa1c9cd951b561dd46d3438194222e0c22f84dd16050d3e22d8461028265421a5cdef1cc6036c7ba430b80be009217bc1351b3e04e46ad42f5817a058c11d42f3a69e4432178c2f11f4104d609a89de81174b0c561808a85e3083476842ed87de18dc49542d3873a174497942bd813a01a4013429d99fa1482146c59d13610a2e0e094e284cb281cb1a8f71017a56c2129c44b0c0d090e7678202845345341fc8202842b41b498e41f39eee1a2c7bd41e9848639ca0f1c11b04f10786362876c83bf0b442f282d4825f0c24094897f025d05d639c84b90de104e606d8d48826b03747a4412f8d7650da081d2a511f903262559726816300d405840c780aa1fc2058c09902ba1f243e390a3100a359c2a081e8815b0a7416840338e360ae2010c0c9174e04a41858a59006602b45e780d301aa2c4c0638b811d7e0444198834b105e20cc40d91b3239a2ed40108be505aa1c0498d9151157e0a4407f807302e25e8c1319269004e02c424a85e707be01440ea40b181922e9c52c80c71d7e2e04088830b006602b45e78b1306620d2c41991b3239a2ed406980d5025200845f2931b01fe20bc40d87010522098c934802727322afcbd1817109fe0b544329875218a5f84a864021819202b45e78ba714b2031c75f8b8102220c2c5898331069620cc8d991cd176a0e5c418916d016200845728b9517ce1d4412981010186078ca8f807300f62f0c558849130a50406430851f333d02c60648ba714b2031c75f8b8102220c2c01980ad179e2c4c198834b106646cc8e68bb50a0a20d43eb80c50252040434484950bc6661c8b8804500e6165c09280e101d204ac07680b50162123c27981050fba2162080c0c9174e29640638ebf17020444185803316260cc41a58833236647345da8505018a030ccdd8a3717d2287c38781010646518c718410181920c2c5d38a59006602b45e78b13018e2e040618a3717d266ec75f811106620d2c41991b3239a2ed41cb882f22fa2f9c515861b027246947c884532c22378a063c0c9006602b45e780c717ca04040818a1f31ea03d409b92eb17ce030ccdd84530cf2115c30d8af119fe1482081c1010192031c5f28713174e02b45e78b1314b20c2c5f4833502062e541918be732e61d2c91483513166030c55888310caa0b3c8b6923127d60bd4b2f8bc28207040406480c717ca1c4c08d8033015a2f3c58980d3174e0c2c16d81dd0eae07cc5158cf332de030cc2181030bca660c3c5878723ba1484957844d0d59040e0648a59176a01f401980ad179e034c16d81f31626023c15e41018192031c5f28713015a2f3c5898ba714b20c2c0108ae5172a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c6cbf7832f017e2c5c1a986c90a0a0aec23e4031961e004c583816f16122c4c1588b0d206e21ac08d886d22da214c07096310a621b24194832f028a2c6c062871b247e4ff411a930880272c245898021147213e42888b0500262c64b84886b10de214c43291b30236495419f80c503060974586826516160e3c587926f071a133ccd18a9f00622c5c385927901fe117a018c5050e260b3c90682b700620c121c7c11b004204a4b288397092a085458d8b1131de2c5c28285e3330a1c4cc20920d008a1d92132cb130a222c1451c80131632495406298e52e1109760c18511160a2c4c51c801316324954062816f2e1213e407082b1142a18fc5858b0f0f420e3a0c1c511160a2c4c51c801316324954062816f2e1221dc3ed81832ece099458640138a222c145898a3902de2b9c0c18b0d04ba004a288cb13147213e4070816f161214445739635018603fc2469239277914465898a39161213e4070802116325c2443791b315d64ef2258c6552d79117e36490b122525872070c16f16122c4c07080c1161a28e409480bd0172254c81b8877107213e42418525015663a4062814524aa0ca48c98b0481c304a40b780bd01722c4c0608b0d1472254c81b88770fb620e443791b309f2120c29280ab16122c1c62598e901d62c2c062807b028a2a7c19480e106a64ef41658b05162e65d405f432593864f04295416f962605bc05583251472117c58684b300262c44364919f16164384b9c416f82de2c34589845f947240dc4378877236620e41928729160d05be0b78325160d05be589816f00422c24186954b004205bccdd825908be1aa47a78fef0bd612242888b0a88bf66ec01082390cfa529c52d8437092e3ee4585416f80420c9443c8af502de158a192cb1314720084584832516361d9c349817d299e2c145089721057e54749c98b1116320c4ca734325947213e41928b0d11725eac4378877018a46cc41c92550e0a2c12192ca390042004c3648325236621bcb849039163264dc06143259472004c36484f900420c94061845f161e11dc29e887710721f6c3828b0524aa0314bb380e7161602ac8cf97e30275117e5848021025218ac783894509265c34c448b1916160bb49218313091202ec3db8626864b13e4246903910d621dc43888390fb6228c3828b0524aa0314bb3993316165d1c587426585622c2a121c25712ca08cc17a898e817f004c586903710ee20e443791b310da45b4435917d0a4a2c24010963116321ca408d80bf1622226c07f813b015603841948b630289038601080ff027602ac81b887710722c243ed848328ca0d4a05fc11b161204a425180bf16365fbc1978757162e1e743898957308666ca05fc2850649004e0098b0b017e2c5c385826509662c141218b10802713e4244973900fa21bc43b91b310721f6c00980e90e0a0314582872924aa2c1a009cb092e7221bc8d9884b10ca21b48b685cb091213e401080c1027603fc8de90430026615c9e4810f099e2c1415d82c7162e2c443898a9f19c21b9c37088d11632149c8c68b07067e5ea42e440bf817e12c422f8b1110de467c3739709163102fe58484f9017e2c448cf942704861b9c07f8b0516320c4cb0b40bf89f20084820889b10da21bc43b80ff0b9646cc41c935902764edc3828365160a02fc05580210252410443b87db0966495419f870b20f2031458b827101ce0384282911108ca4fca121c4f905622c242518501233e509c36480ff048621948d99857162e1b9c58c8313022635b458387492131090e8cf8501094604a443797091632246437586e304850ac62588b1106ea0ac2258d39108bf0084060813b01fe28e427c8b09236621749de8b0505620d941ba8b110a4612c2158c2b1092e117a158c0c11472008409480c3091a40e4435887710e2214c3ed88a3256a2c3c3c0993301d22c6c039871b226e2a7c15891a515921d9c0be962307ce07bc83e88f72ace5ef2158c11b068a051409484b305622c44192899c8f032c2451c903910d645f4062811b24aa0514583834511ba2c6a3bfc021147204ec07f9120896728e4584904110ee20e443791b310da172c29184ab09f22c1c0108729018227c407f924927b24ef425984b1160a1b241b2811b15ba2c6418796d70c2210d41f780d72df60512394cb09147213e4b4c89cb0e0a0cbc15d82cb160a2c6c58b831f31ea030cb6c8b188e172c2416584f900421c2c5868265160a49543bf886f10ca46cc394936530ae1be458d80ff143a27c23bfd77f20825ce423b8b1116165acc587426589f2415413288bf11821fac41c87048e1713e4292870b0a722c14437886520a91c2e92a80c516120b2c2928183206e120c43593b510a6133437e961f16365944587426596120b2c27c80210222415438088b7117e03fc8cc89f12efe120c586418381861c2c58484f9289e21dc3ed886f23662194240852507fa008492a80c531d25d9c89b937701562c2c54f80730efe2c5c0c186c915d6615a0c1c021018649540629137153e4ddc039877f162e0cfc4a381830f0217242eb839907be4ffc9794183928e0cfc08d802106ca1e1c2e4871d0bae0e640c190ff16224c549eb929103a6099458c478786ca16241bc962d2ded1e0658480c3018a44dc54f85e102ca4ddc03988ef07be164c58893ff0c8658f458c98ef1635) (ReplayFast.packedGroup 6 0x1e4449892d50ebe25cc57380132d6e239c3a486c900120d1c8e1876f1fee047c5c48be117962984241905313420afc088903515722ef4039825705ea141487197bc823f3eec80290070a720534435917d0f3a45dc299894d0e0643a2078c0f100a600240108013068e5adc7f29691061a2dd41b08a4c81e304a401092a722f65dbc8d686df13c65bcc09693a7137d014e0048be90026296408f8be70e9632ac5c080f1067e014a091c5c902ca090a029c00917d20cd452c80211fca3e4c1898257156201ec0298d9681e300245f4811f17ce1d2c009833514b200845ca830f1202475cc599229179e20bc41886550cc219948be916d24f61c0c078861f03ba2f0c7a7849313ce5b82078c0f115621794187872112ea25c43448021142a095c5e18f832c6215b494e411f80262964078800917d20084094811f172a1d5c6558b8102360fe43c887950a3a1d743af86e50a8a25cc2a78bb51dc22f3cb5582d30e72023c55881671019047e52c812901e200849538bd909e61dbc0048be9066a45ec573976f235a2f0c30886350c521b2436f80b50a5221441018973176a4b9c28282bb06a620c42e592ab095e03fc1b281232f7903c60048be917ca1bf452c82cb002653cc5e78a5900122f945f482cb2c9600245f48be509fe0b2c37e868905b6004c19a80f12abe420c5c08be70d92495419f962d17c6034c0968f70817f490cb8682ec806329845298a553092292a004c009224a002405f82db14b200c45f2868902de2e02004c0bf14b2077c5f38b95061e047c0048bb516ce2e0452c8bb500fa008408d8345028a060c02f808a830700840c18d92801302fc52c81df172a00c45f28129092e07d48a983752732040c5c092a5001107d65f3830f17ca13bc5ec411f817e2f0c00980bf03be2f9c2968a59172a0c3c0188be5059613fc094832d2ff61df441788330d924f9c429884b236607d45e7867704022ed423f811e840342c49cc88c90212165a0fac467019e2ed4b0f90b1099e1f9a0efc021046900c605f80210252077c0188be683bf00840ef80bf15fe44940fa801283bf02fc0ef91250402004a12ec70f12ce5f6c2a594810b1e1a9435b4201804207d65ca8345061e4a620efc0bf004261545898b95061e3f1c7c582d1093e095a05fc0bf0576097416a985500265adc0ef852703ea13ac27c971b331229320fad6b72cb221cc43b8a4d153a2dd20efc0bf04ba0b540109855046a0b440ef831f0daa40f41588013057604a452f8b8703ea13e4088820130d249643f1886b10de2eec42991b3247e04049de86f517aa03fc2aa80cf13e2262492f8bc88403297c38780210252346444682010cde080c98e893127461f8c5dd813f22d50c7e12e80bf05aa615400996b7004208d438781df0576198c18f8503162a3464364838f097a2e6a1c7c3132aba18449d2431f817e097416a801330aa5adc010823530d23fdc18f83132ff90c7e05f825d05aa004cc2a96b7004208d415d8b9b17be07d4186989c8563097405f82d530aa004cb5b8021046a0b4409489671fca1b54132c313061a2e6a12ed125068a48dc05f825d14be0994bed80f5059e004c32a8bd528aa2ada132d23704ba07d45cd80bf05762fc4bbf887710722504009425d868a09741878264850b13e427b8a5c84cb008494c801284bb0d1405f8a4d04ba1c84bed82cf0bde173c32a94551549097605f82bb149a5c2443b88392d96008416c86d50d59060e1968012817f060c05f831f04b9060e0c182852cb221dc41c80bf05620c3c526826530f22e62132c2b1030602fc387831f23020992158c1832cba0a1627a84f909ee294452e870f230109961878a4d16ea632c5c6425dad6e004a0c1c021017e060c11ac1292d5228045cb94730c6a23b48dc89131da619bc2ad954a83070c7c5c38a5f09f207d429e8a5f017e2e6c19580e1857e474205fc68900420b6c310985501c202fcc6c8bf082df03c400940bf8c420084a6780bf01c24b9438a8dc70d9903861a1817d0e36594407040bf8a4e3fdc29c80bf25c9038692a92e30e5a28b205fc86f10ca615437c871b15a602fc43b88392eca004a05fcb8509e22dfa018c75b28961e3a009c02116122c4c0708013160e00c4582832b147213e415f813b01fe58349de40319472004c583816f16122c4c0108031018612340c18b0b056202fc58686c91c2a2c6411a8b1b31ea1d6c58b95ab0f2619543088ec8846b2c4c0098b07161200c40618183161602fc364848d09f214f443b88392f020cbc58b835322525a520c1c013160e2c4c01880c3091a13e429e886b023621dc3ed886f236645f407080212ece03140a28329068a2c6c09d875701fe08d2018cb1309f2004c58380e102de2c24010868900622c2c2448183163204ec14280ff16360cbc3ab853d10d621bc8be91b3046b132c8de418380fa2c4c24484f900262c1c5848929124a5c24187886f2dae342442591b30ae61b240c18721046a2c4425986cf237e2c3430a836731763d2c1c89906846b0384589891d06ca1dfa0c1cb0916265c2443791b31096004c58384f9061e34243b78489162e047cb0e403180262c1c589816f161204a41588b0d206e21b48b6811b03062c64b18853100620cbc24a821516361324b0e4183962605bc1588b0d206e21dc41c852500262c1c5848021050a)) (q (ReplayFast.packedGroup 6 0x13d42448169156a064c16982ef05ea1e4c1aa8243058a1d5ca9593810f3a26144c09091099a1c0c3838661076d0b16162831e848719c41214355823e05a455a816f10ee1f6c0298031057600840949699063e0b2c526833f0486282c2519408863f29745cc98b52ecd0bd60098335004204a43a4876111ce241c36a969917310bbe08f8ab500620aec0108129061218a4b4c824317320b161658a4c82d30e9408f82bb00620084094904f04e6023c0b4875d10861afc3c741698252256c02980210d8e1b2437285450b9a0b14406921102d232e2162caab13422aba11ac2bb0062008409482350e26460452882c7155209cecc182d30b8108d60188013066a0aec010812904922ad42f384950ce608d41218b990eae60ac3ce830904ae1ac2121c2d302360cfc92a93f91ee266c406a80d304e21edc09142358062004c19a82bb0252241c165952b30761d4c47288e1149a195419f8f7133620e042ee416f823e0aec018811b00a604a4b9c904102de092410a8bdd0596295a100c11f057600c408d8053025220bc41b917d23325ce4820816f050a092429c850b02ce0854009890717b9059e142853d08ee059c0fbc2cb14a905be094871312b646045d94167850a52ac5e9411f80a6047c009816702de07dc19a8353106e59c48cc88b92e7241045e38bb905de2f720fbc16f00a6047c00481f706a620dc8cc88b92e7241045e58bbd05de2f820fbc00914c205bc0298167050a00c408f8013023600840948329065a05145ce80c501aa3c1c9fc8bcb04e209cc2418cb303ee2ae4169812282df014c0b382850062047c009811b001205bc5308bf517e6598443b88390fb60d4cb658329142a05145e580c509065d9c0fb8bbd1572125412b8fa482df0cd41a9882f106e59c48be919931aa2fc20b3c0530062047c009811b0252059c0b7833506a620bc41b917d23325ce482098d51776077e10a8bde82df059c0298031023e046c0048a6117ea13e4b2c887710721f6c1a996cb065228540a28bcb018a120cbb380e903ee2ef403998b71571059e0298031023e004c08d8009004204a49538ff7209e4b5429c887710720d4c1948335065a05145e58b9d018a32cc573411f8062014c00481290026047c5eb8a55066a13e41a988372ce246645e990412cb21c4c5e6895717a9047e00980310236014c0048021259611dc06784c514c2047c1a9835509f20ca4196853d028a2e7443b87db01ce5d9c0558bbd02ce4fe47b8813b04e628b492484a30a0247ac50589191345059e0048bbd0bce0ca40c980530d122fd418982571f563e9424b8bcb1fe21954a0986af094a087c76c411f94c22f5c55c84f90589040e0949739208214f42328477177e2f340818bb08063002408f8b8902de00c408f8b8500122e240299671029b2b4c1a9411f8012014c0188ad3050a03c45f98a612742006c1988012803704441a99925105e20cc41b881b10ca46cc8cc82910e5659642b6801a81e30ccc1a9882f106e45f48cc93d322ed00c61008053001203c4018814d03be2dec2418b8702ce2dfc8208877107221bc425886b22fa13b45c4811f00260cd493d8353099a0aec52598bb23ce2de455185050bc61e0c12b9327262a0742100c053001205341008b8883bf014c004814d17120804029800901e200c40a68b7f208221dc41c8b871712285418981de829b002402980f1006261a47fb8235029a2fd211ac0f100a600c4c3480091fee14e443b883910d645f4a9a8a61024f633c009403181e2014c0048235024e090c07f942727465c54370802102764e64251811f02520bd40b380b912a645ac101867300260d7c01842f597ea297c27c814c8487014c004824317ea297c65584f9277a142c9dc424380a600241218a61066654d446c88db233220e4bc788b92cca295450a8a52848713e4c4d9708824f002402980f10a0608d4255811f171225244a68b871496149cb8486d910da2dd4427824301fe049a121c053004204a425f813b284e0d940558b7b2c4e40ec5be83e7092a19cc495412781e22e1c0298a4b2e1221bc8d9886b22fa00245c484f90e96140c11a82f5024e668c0398aa3273a080211ac021048608d45c38b7914961d2c27a973900fa21ac437887722fa46cc3ed82ed01fe049c17ac16f09950bb609d82b1815659a211ac2351776297c15f8111248d090e5c48bf5177a298429382bf32b508d61998709280e602c4d9420196fa07d69658012829b14e443b88390299077e8eb801282cf32a41898bcb2ea62dea08fc053001203c408f86370c7220f42c3858927460aec48e81f5106e3fdc99c411f81e2014c0108009023e059cc3485d90a9a152c7fb853910ee20e40fa82bb0e7e5cdc9d28563013e077a0fad6cb06a62e1c1998bf483bf1edc9d24183813e1eda0b3c503162a23449d28563283627e208fc5d90042047c97686e911a25c5448e873f05a2095c0998758823f176402980f130d23fdc29c886b10de21dc8be91b31072047c0a68a4b170e1d2c0b3816f866a004a0b3c79d09961954cd186af04ae2a8a0a6c333280e464c52f411f81e2014cc3480091fee14e443791b30bb200845c48be114c20afc088970f239a1fb455c8bbd00e6095c0b28505273a074c35794a9046503c6010812901e215242a5863512ed03c60948021254e014c07883090f2a) (q (ReplayFast.packedGroup 6 0x4a428285e3092a0e5c8b8816732461c4c08d98c51126443a0b3d9850bc612542829171008a4a9c82796828247047c435917d10a600245278ba700ea004cc8590cb08062e7c553851326ae0cf45bb411f80122e9c52784f900ea0084094956d2cb22e845d692a7209e2e94ba68ba2820700245d3807502622eb42938a4f111e49645cf847702022e8a03ac009174e00245d5807516ee046c52781030e360d1491b8145175a0314b3088770fb6047c33b87b30a3e5a8c3dc411f801201d45bb811b02060d140a2871b0042669c08f86550f664694305905725f20ae416c81b1030206ac9ea8230823f00245d18477175601d45bb8103246e2eb4b30886b10a6046c1a28145018a1c6c37b84451fe22e7c1c68ba121fe125caa49296820700245d5807516ee293c08d8013175e048c1948145018a040c0548ba28207002403a8b771756046c5d78123065205140628a4f0252040c5d6966110d621dc8be87db25925d9c32a8b9f2d72085424a8ba12a921bc424190228207002408d81230652051406a80d3018a004c19d8b8b09ee0084094810327f23dc45d08271004a047c5d28cb317c602f4364973b2c69048e37e800909ee004c4ae8959004204a49508bad02062e842418525117256842df9867119e4f444368ba317161d243a987550cca213c2e5833f24aa0c149fc80d301aa09c4012811f174a0db41ae88812c9e20ac24a83171fc5047e25188fd141602f409d41038dfa0024009863b02062e2cca093810a12148c46b88d9174a21548cc84032e722e8c3508b9e82070024527801300423c1c92a8ba3018a02a633391e280eb00245d58701050613dc29786890042293c5698111072a2e7c0548ba10906149445c90531ba24ecc9da903510d621b407f856d0d9201d442790b1174a1284256813b10c602ac209835a815300245278395173e044438084f70a5e004c344802122a62e94250852324ba41043f68bad10d621bc03d80752d52218c4328baf20aa48543cc86d306b5022e4659217004d01e6234924a80a722ac9e0954a8063069467640098062002408f816900f22ad4029886b10ee45f441c96e301162fcc00983350206599419f82571f25022e004808b2e09014e054805300f20a140b4811f0062046c094904102ce59640ef410390d621dc8be8839020660b45ce927d1731040e5fa89db17e102a603c8169023e00c4029800904925ce4435887722fa20e43ed80a9018a495400982c5305a2fd4a958bf08153014c03c811f04925ce443b87db10d645f4004816901525d9c5308a5d011714d4009407982d2047c15d80310236014c004802102521c4c0b7801301160b4c03c833f24aa48c4cd882710e5a031409185973172040c3e887d722fa21c4b9c8bbd17760cd4c6a410381520c4ccd282348153297cbb38bba80f3022c018816f002617943898169023e0aec029800901524944847915709d661a4081853910d621bc43b917d109646cc41c87db00f22fd452f8b9b177607dc03e938109124a2a03cd82d173a25545268951171a0cd48e5874b09a2133438187070f3a198403c40a98116004c0b4805300121b240548ff730d214e443688770b9620e408193b706ca66140fb982d03ea0cd45ce41f79736540cc158a15179107d602998612cca2e3450a89a1171d040e5f08bdf03ea2e4a054c03102de022c169801302d2047c15d811b00a6002401081290956128c10a86e10dd2080c1fa8521337a040c27a973910ee1f6c0548a6114be29340fac33530c102a638982ed2cd25d9c86c810b021202ac06280a90569040e5de8bbb14a2258c4b086d91719022e018816f00261c4c0b4811f00a6002401081f506520cfc1148351106e466482082010946455c045860d050e1482045c05302d205bc01880090026008408f871303ea0ca419f822906a220dc8cc90410402455c28185e50576046c0fb941b026654040a08103056a629485582570cfa005c00e843d03aa599c0454103894622e408d8181268a040ca1384f914a507de029816902de00c400480130042047c38981f506520cfc1148351106e4664820820122ae0aec08d813b21b207dc15a422984524b2c5fa830f173907de018811b004205bc08f871303ea050419f8329002605a415d8053001203fc0fb80a902123fdcc3497fd0a7221dc3ed820111361b2492882292596033c11aca612ece2ef2114cbd5061e2e42100cbe125962f32054c1810252009c08680a90946140c8ab86e10dd208a20fbc04d008208c411c82570d5217ac45689c083eb0aec08d81450e5a0adc9ea8a2d03ea3e2c7a78257035217aa0fac3491f26385c7a9820504ad05be0188169023e014c00490670e260aec08d801302de2ae451299a52e120c3c43b8aa50fb60cfc92a82b72226031486f97671fe61414554416f8026419c29387130576046c1638a61334a0c3c526833f24aa0adc88980c521be264c7f9850514a105a608f82bb0062014c0048021025205a4530970509f20b1c5f98ab90e26256c8c0998317c207d45de4169823e0aec0188053004204a40b4816f0e26256c8c08ff700264b2c5d88a55179a0b1c556998303eb1b24244853d10ee1f6cb3480ab24d604ea0b7c169023e014c0fa81f717a505a6100811f057600c40298689004204a4009833502de21ac437887722fa212c3ed8235074a) (ReplayFast.packedGroup 6 0x4572314c57103324452313c02113e1007e010801e8c430d0c1b941778ece05dc8d2461f804251ca30ac03524d9183e35297c88bdf0e9428b45e78b0217da2f2c0211c1d084e01082128bc7008476a45dd8042129c4e181530c06080a2ecc1290405173e23c84028b9b00847788fef03fe3d6a2e4c0211cc9170630d84028b7f0084455420d80421e4a098c021026208341088ccc8b1f00849d2411382263d941088dec822708140894573875a3d822b1d0eb2d4d157e3e688068ab7070444845458a8a3eaa20fc41f04a5153e30489948a8b3ebc3458fb08a6b3ad475b868b1d6514ce7c095271f0d0cf62a8855f0c920cf2298d76f04363dc2295c403091a2e9a289c1411d2114467538ea5041a3a82284c01d114913ce98588c289e3180c32544ef837e620226fc0d91d25133e5c583111759133604f88a489971b8c3758202899308446a444c58a962fb2103cf37040e3e0225ec4b31372081c3488f3689674c447c044af9e6e08146fb44a5882a2292250c043034d127e1f285a7241912660fd868527dd101e702840732363f321d9c3b332ee2ca2244c4f9236d11f6084971488d3225c62840cfac0e1d5c61440a9819e02a2233ce1d1c361a2c70f445f89f25caa222c1930c491106389948d0a065cd486a4413b1ce2cf43f78c2680d702940358cc080670d1408d80328807002406143f980423fe21dbc0211c210ece51e8a6b067629da1cac1ab2d010e4646582b884a31e54128878e871f2f6c32392f4870317fc3b6436d82521b843748ec70742080a1afc57b0afa40421adc77516dd01be037806d316257821aac02f2926527a19ec14f02a608ca192d62b0a410bc61788f808427084c6fb431fa0ba1eb42fe888a862f1d8450c42fba19e446481f42f59c52373c0cc8dda85df3bc41058e2085db3474676820d1a7507f6bb781fc85a7120c07587d710e222e20cfcef71d7a067c6b5417b8e7a05ec39f42c3828a0b0c0f142c580120c9a11ac1bb04690ad66678cf50416339a143c6b70c1217f4119416b801205aa142c0c10869090e0108f4e827700847c54137859613dc198801a81e70a1411294a7050a04dc07984a3050a089495480490156090c09d81f50fc2053c28d84df09c213540998287056a081c67990b9013e5c0c0b3842f018a050423280e7056e1f5c3a28871151a14f46878895195d0ad614281332552090c079813b094607d43f08d251a1a34cc6648ce3075a048453c428781e604ec25181f50fc2344466386a31a2a0eb453c428583ea128c3f0824301e6128c28d843518e62f02121c0210486575a079c28701e60a14aa384a303ea1f8469f429399ca343c0908cca850f0a14aeb80f2850b03cc121c9fb044d03ce25184a92b8a008469d84a303ea1f841118225048628c4079854b040e09a46794243966e089209dc13b044a06ec12c413b8042128c25495c5027507d601081f531123414112813b094607d4028824284bb02e4013422d8a3a129c2548305060e0cfc13e4223804204ea0facd05094612a4ae284dd09aa07d41f083dd0d5606fc12f41f583ea088c09d41f589ba135409981f525520894a5383e083eb4f0402481f5029e147428d84a709ba135411683e107ba5eb42f3858511ee06bc518821d0c1e4ffc05c8166845b07d426a977704ba08b40a793c1009212a405c80272b7a57f431e851d0f26128c67f8d0317bd0976b818137064907d60a784a909aa09741428049311628c42c295bd03e90a1612e851b09ba135421a81a700860f8452d8d0484e733cc667820519e9097601089f1009a27c425182438952043211ac1bf0e8908a66768520842b3b7477f87251ded084e7c0820b1da108063478f3d1f0e07fc76b41f785f644620fac0bb004d077e72f8e5b0d1e39620c0ca110202084a0b7c54b146105a62388487179d059e27084dd095212620a1c6270286081c1068ec482873d5c0ff8eec8263345c669820b19d104ae40c865282470ecc118411f8c06162c3284113840e38b2081ca11142e1482029c0531da90406096800d2ead03d6010993c811f00847c593e31bfd0206010856280eb37c43c84009801204a403a8ba7149e13e4040870f020621bc8d9808f173e01f40808ba30cee03d43d8894f16ee044409582bb25ae050498c41018012293c0478b9f0102040c43b87db0026033cc46408f80260024040807502022e8c0678ba708ee48fc282810310d6214cc2a80210252023c749849704ba04fc5d083e90881023e0048075010261545c58ba7149e13e491f86c902622eb4089801302022e8c06784770a0a040c4358853004204a4bd990ab011e0a4c5d2889b01fe27c42b08ba12f220fa4a9c844102860972047c08102521634761408180122ebc08f886f23662e9c52784f900ea004c010812902462e8c0b38b9f00fa023c5bb992301020444953904f154e04ac5d28ba105764cf2047c009149e059c5cf807d174e12245d781231746047c4378075004204a40b48bad254e413caf58273174a2e84b27808f13424bdc36482bb26fa36020b4c16700122ebc0918ba3023e21dc3ed886d22da172c5d380750a4e1d2c0b498c53306140c3648ba50ef24edc308836520b2593a0b4c009149e2e7c03e8ba7091200840478d9f2cd2362c24980ab0d522e841c98c710a2e04ea0b3c009175e048c5d180750042)))) (q (q (ReplayFast.packedGroup 6 0x1d9c52882bf02222ed427c850d0f42145c22f80ff140e2d1c1b1963520ba12c45a6436381560d8a28bcb9f14a22ed427c82712d5e633a286cb9f14a22ed413882bf065253541a9425584aa2e3223bc22308eb02ac05c8363817a5b7c1b0c0c506e50ade12a80f107da26aa09bc25501e204dc15b983717190ade5cf8271056e0afc52842b7976a2e7c15b8a7f0a4e0c4cb6842b7973e2ed415b831317750ade56f8b9e826f03c43f38b9f176a09c412a8c3114da04dc5964255976a09545cf8271065666ac2468a7d01c3038493a425585b603c412a8689056e1b7c30f8bb1093a1f1c23a87052a5e3e9215bcbbb173e09c41958527061e5882138cb7904ab0954078c0f1177909565288bb5173e40e443b883904aa22cc3b38bbb171a60b40094255976a2e7c81c8871114621bc8d988651b7e0314b6f80ab091a1a243ad98f504464bac07f86550d2a184410686c90a2e226cc2b96e92a4a31fa124c47511ba45fc93a4171861e007a078c01314a22e7c19a80f104922ed427c83610806196c13882bb16f20cfc92a811b0e2640e415b80c510d605c412a427186a65a2c70540f1976a03c40098a5103bb5f1420140f1965a29b40ee8b9f176a0cd40048c2f091a03c481c865b10d621c48be88a30f3a1a543a48611041907765cf8bb504e20d8c197835114ce20bc41b8a7f1042466427c96db24ea14e445c8c8b08ee143463b8bb115fa2d340ee8a1486c709c45cf8bb5186666945964271971a2e7c1878bba84932e7c1248bb881e329444418bb5091a2e7c27c903910de21dc8d988390fb609c41b1888501fe088c05580eb02420d4c078832f17ed0d8e5da903910ee1f6c41c848d173e1b241b1889b01fe088c05596df01d60314090965323bd0d8e1388883176a198c61886e7185909c65da903910d61b241b18891067e49548c180c504e25b7c51a80ab176258d42cb80ff0216226c5d9489191062ed481c88770fb620e443791b3091a221407f8223015603acb6f8121018a2e7c1a983292306412c88e488589f22e7c364889b277a302c3738c08910709245cf47e38596420a27bc6c90dfd09263f18bb50806092453698c31659092644184f73186495406286fd0f2e40e4435886f326621945d8977d04921b248d68b4c89ef13dcb6d886b22fa617451f488389ee220c53182c101e1220e16598c3163e0cccc9647e3b0e62942124d66110ee20e439087e30236495406980d5110a220c47e82232d5a097412496ca911b0cd4c3248898a3e083212ec0bd04b922163688bbd254213dc293904906924582441cc8114f21bf4c0583351691220697595251b7d21e615f80f08ebf04a43af40cd8222033214bc2d925c5061e0c2818705ad063e14b910b031d21ce79383ad1e3911a62348483189d142e19a865b06a6382c41b850b12d521a62f2818100a5218e0a781530c75153ecb083430a9e05f236fd31f0eb6187c37f85870dbe04a44744861a7b2088a42ecfcb1fa6103c702485b87d2524242cd07d0471163e07a84cd82762ba47d742ed8b1e020417684cc84d309a40a146af87f219c434586ae8f6f081479e45339c5a3a7406c8da682df027c0b787b6863f1d9c18f4021804214ca428c021187d12f601084bc8967008425944a580421292091c021024514460108510840f0084103433d80420cf2139c02104e5210601093c28403008410041fd804207f2143c021050d0ad601082b4882b008420a42ed80420bb2116c0210459208e0109682864b00841924251804209421c7c021071d1d96010876480eb008403a439380420e4a1a7c021069d04ae010812a828700840a14819804227fa408c0211945203e0108bd0882f008420b480180422ea23f7c0211e690bc601082f08fdb00844cd47e78042286a3f2c02115b90fb601083ec888f008422347e3804248b23eec021122d17ae01085ea8f9b0084bcd47c78042470a3dcc02113511ed601095ce8f67008464747ad8042320a3d0c02117f91e6601089908f2b0084ca745838042160a3c9c0211efd1e46010957888130084204478f804265423c6c0212a951e2e01096f28f0f0084c84478380423b3235dc0210d751e060108af285d700841754237804208da3bfc021299d1df601099188ebf00849534759804249120bec02102f91d560108fe88e5b0084bc6423b804208ea1aec02106b91cae01096c68e530084b42470b804253da384c02126611c1601095388e0700846b746f7804237a235bc0210d6d1bae01093008dcb00849c14231804208c2371c02127511b66010935a8dab008484945678042159a369c0211fcd1b3601087948d8f008474146b580423fb2358c0211f0d1abe0108ffa8d5b00847724239804208e2119c02104651aae0108d128d47008468e430580420c12181c02106051a860108f088d2700847c0467780423f12183c021060d0c0601083008ce700847f7467180423fd2337c0211f8d199e0108ffc8ccb00847424311972a0c445f340538042014a331d7c5002519860108f3321e617fc30082730a4113262648d86898b3e840108f81042237da0fcc4c503f1044e0108113323d194e63480c28ca30fcc29041378e0204da2e9c5050ba6445a31ec021046210ac119463b80421ad400499bb1da918e624684028c6f00843c8463580423782036c3a109d201b42d7462b857e) (q (ReplayFast.packedGroup 6 0xf761ee80f086f70dec0784491892203c224ac49501e10f261e480f087970f2c078437586ea03c21e6c3cd01e10f0e1e180f0877f0efc07843bd877a03c21ddc3bb01e1021e04380f08997175c078437986f203c21bbc37701e10df61be80f08983178407843c5878a03c21ecc3d901e10f4e1e980f087830f0407843d187a203c21ebc3d701e10f1e1e380f087ab0f5407843cf879e03c225ac50101e10e6e1cd80f087330e6407841a18a0a03c201cc039034112ce03a8ace895f01d457843df87be2bba250c31311e1122603a882d0c3d11063da83070682371a1adceff1dfa0d6c77d43b39256367a0cfc19f1c7206946264117822e5ab215ac4dd2bf106362f480f080df01bc0c64299ab0621620fec0750c8e5db20d5ce172e023a22035c08500ea053c02885910fc24c5485f850103fa0aec86a9629035606ec03586e70fba13043f6844101fe0ad48cb88430942174c1cc85af08ca0a64a56821d043e0834906810f027e23ac1d9848917f10a660d59629073216bc2e986e709821d7c0a781bb00ea45ac257822f27fe0a62257c133046d128603a88e7095d0ad603a80510b224c5403586e72c5a087c117876103fa58a40a787ed21aa1d7c26081bb217e021415a83bb21fe03dc3a7829880d707f416a931500a2164486a81bb2c5242fc3f08085096601ac1dd82d5029e1282035c075045e18c4280814f222e0f8c17b88e7041e132c0358520896707f416a9315217e14042c887e1029e01d43dc86cd2c8e1efc4d68222895f083c10644ab89660fe20fec1fd0b2242fc98a814f00ea43542eb87b886131a347bd41fd83fa4c542c8814f010a01d43dc83090d9a1e54117821f262a42fc1cc85010fc201440a790d503ae16ac3764309a17e164498a814f00ea1ee41cc80510a0207f43f080850f7e43540eb85ab029e01d411180b9131507ce0f98f78856b01d41178501029e445c1f185f3073603e4013951d014a0bda14cd8272a82254a0fec075044e07f43df86cc83fb01d4112822281871c642744085808a208c0fe9441008a0a6415a87bf0b1a49c437384b5217a021416c8ab50012030c12f9076810b01d405c80850252009c2518075022a49a451087b92c8e1f1a15ac1fd0d990a660fe86cd0f7e088a128c29b053107f6c4283bf079601d4b0d8631288204a40fe87bf0dce132c12882b515a63df41158222856b1404251891884a301d4318812909961b9c28084a312320b520fec1fd025201d415a8501025201d412882d483fb14048d084af080601d432185010c6207f456984ab06121a4c7ba867729fa371c8cb86c31ee204fc87f4693890a12345e1467780ea0c24321876f1fa219dc7eb8fb51eea15b435c94fd0db63d143a382e110560c6a257c129094301d415ac903023643fa0fec6e70df501d60a581fd0c6e1d8403a88010b7d01d603a81fd83fa128415a43a9895e1a4a15ac14b07520ad21efc14b07520f7c0fe43a9a74e203a14ecf9d1efa3ecc75497a10db907d64fb81f501e2147467c8cfb07520a72407c14b0bc612840fec1fd0296163a18bc51b0fc210ba0fec80f062e027c09681fc862f203c004814b12623d3431b841f062d24c60a58868901f052c3c68049101d107e051964887bf27dc15a43ab87be03c41d58931083e360a498c3a9075e36021d5c3df01e23e7c6c283ab1f2d132626488f08d7b2dec35e8ba0925b109cb5342ef85de19ca495d01d075a403a494c42921c51c5e81284679b4e0eb480a430d81b2119a098c0f3026109d618688f0840f081c7d040438e2e010c00e82750ab6098232ecc570cba2cf2493ca95061e29ba08fc58f023e023a492cb6f061e66cc5ce49178c9e020248ac0f912261d0c84798049227140c08641018202087a03ac0750225243e59b808e8c03120c29298e88bbb08cc2ff86010aa6152c2ee85208abf3cc47318f771ef6157c7ba49078466060c11d485f922a03c2291c52310bd24062a2840290e721cc6b948f995a2100a3aad64d1b21107e7ca83ad1f3d0286050841e85e70bccbe6414b801266ea095c3f90eaa052c0a18691025523de1a0963d0446052c3da48f1801266ec09d43e187c203c220ac415114a08ca24bc49701e123be86a823a91db5ecc08648eb9afe37cc06c8e6691d31bc4aa48fe091cb08ec2c388ce91c723a423148e1954660342018aa7155628943e18ab08d6316640cc940a899f1a4c34686b084cb099426748dd9f5a100a443c233082a27f215ac231056a221a223d04110da213c99280ff088d11eec618012888f11ec4d083670d92111a355ccf31a420b7c35548cf8476572c11848c9810a03c2462c0ff04451d3611384368d9f1d34367932c91830d1407c827f210a415ca9690d325d522fe4828402917b474493a4397872e03c20f8c9e7093207c4bc848b7b08603c220cc1ef03da10620d7c1af300608ea45ac65325062d6242ed6b716ee0cdc5c54407880e2172455d917310d225e3788cc08e571cac8114895b11208ea449ce7301b63e92448c7a712cd2216282981e8fc3128c0fa87e0910727b420147ef8fde08ca410c7f102b11f9e1ef80f088d30d2423446638a3e18da29cd96902f9145e34190208a1b0fbc258d32f01e10d8e2c28202856f122caea42718b7a16dc3124255846e08c409bc58b0c9103c62018b9f01e209c415b813704aa) (ReplayFast.packedGroup 6 0x6d44568dad1b5e00bc02a88208273100c3dc868d0d1e209406d81391a9e353412f99bb0436089c0da81930f3a350c29f8d44904b100c347868d090a356c6a08d611abe097ccdd821b044e06d40c9879d1aaa355c411c24101611ee66a880db1ac51ed63468d608f3b351c06d8d588c5f095cac1862f21e11dee399849b03420e5c4c544b380ea174c2599726807f00fcc3f801508791d2600495a88e370e6407847078d1266ea370c48b07651a06340831317451a0603a8bd48c9f100c1f0848b0e660eca30dc58b09e2087a1afc35f02b5134619482df09031ed401943b983d60c6c2fa876f0c91000618d8827104a428c402907100025f521cac00904bd0ac61cb821180121a020fec0090bd1063eb1e8032824b15342a4818e821f0c0401940cf8dc212ec77940a98902100a019c033154a29345c58b950806123403cc4f9058e49d445e886f10ee0ca48d987db33464e2c087887a806700cc03c80cf00120ac416781251846189c0548211185502a620181251656033c03c8c230c4e03fc0608a4d172a40e443888a310de123432d80a90d2a309430883ef24860a146218490824b033c092862701fe00cc1588009059e084400980cf024a03045268403172a40e443791b310d645f403c8033173a5da448284d1173646f41ca81fc842336fc46092f8824b01e45c740cf801200cc1588a4d08062e5481c88770fb6033c108826d024a0632108c0cf149a100c5ca903910ee1f6c01981a1024b59a4108801e819f01d403c80cf186e100c5268b95207221c4451848d0d2a195403a99bb166a21a49a181251875033e5268403172a40e443888a310da45b4246803305620b3cb5d85b1019e100c30d8313245e1dea067ca4d08062e5481c887111461234b5d85b129f21954293861b10da45b427c803305620b3c03a80cf18560ee413296d487731d2497540cf819e0ed6917877880f300cc03c81a1031a09b4158c2b116e901e603c91b310de51e45ca407985622dd45ca807900120ff439983b90b6200cc16784030ede0ff4926826d0e7e20f4ad2938e80f3100c344847f149a01f427e83fd172a1cccab6937710de21c4062884b1146193c34a807906ce2e6c32a8a4d00fa00cc852931f165e30f203cca4d09fa55b4437884b10da213c292847f00fa01e420883b507ce0e3422e8b908c9f29345ca807d05a602ac20788c512210ee623f8a4d00fa13f4201864f172a55b4169886f081e0ee2327c47f149a13f476f8b948c3318642014423815602f405c8361309500ce158803316e90ac64168b8a824b5ce443b87db0561044e27c879c806704943838033172a36fc0628a4d080656ac327848d20721954a568c452dbe3b2443880ab0c22228c08984228e0f2e3c5268125172a13e46df80c52ada32cc43888a30806108e09295ab11661d8c2114483891a196c76492c70c221d2431b4125971604945ca447b87b60214078412588f6293427c882d0e3626f46238bfb18920b2c383822301fe049403d807d15821ee45e5956d09063aec43784d110ca4ec4bbe85b10d92100c37f86cd0eba18441078ec9073265e23dcc47b0f723122092ca4d09f204948d9886f0f3b5b6c20147078e361c1c62380c11796293427c956d10ee20e405582cb06a6293427c956d10ee1f6c241882d17f6046c1948145018a039a3a9d0d52ab212fa38dcb99149a0b2c4468b068e0f293423d8075188a3124165888d166911ee2018b8b173a1c1c23d8a4c8e0f311c5268b95207221ac8be89051665022e38d808a8c9f1c6c52683450f622e5432a84f92cb2123445988710ec6228ca7c842385061e5c2118345172a12346df94ad0caa1a2452684750d2a088c30882370472569c411825e8c27196c19a879d23ce1d4cc6197690d2e1a54383856b0c26464231dc3ef09550e160228384872b0dd4a4641fd971e193c5c940339b7e01d43ad81fd0c4e4bac86c94ad25f200cc1ca863a92070eb41f048fb8b1a0e2244dd9ab0805193e44d85230d920d94327482d905a2932475c0c10055220e34584028cc320cc41a91b30fae049433080ea90c70e5c1ed485d8eb61bfa42cc39708c120b65ca845f88061234070845f00ea1284513445f88061234070832b06620ca422f892f08e9117e20182bf0222231422f447780ea11da415c1a1072e03c2411c1a9006520762bd8cac8cc302ac46244ab872e117220cc2f9083104ae09584aa823f01d408f44a580ea1982249c12d094902fe24980be8dc7218c47d432186421b8a408c92714e5203e03a8916897b184425e4801834a3e3a19cc85d06711fb696d813a8fcb4a541db47dd81e62d2a0d7c1af298d148e27685228a1312a4284453180ea14c218fc729063d01e629280788f7301d4408475f801266ca188c07506211d3e02589288e8f01d444146e781765be20fcc1f904391b7610497d6819f1e5c06744f180ea13c21afc57106bd0e3e03a838e8db701d4771467780ea3cca327c0750fc9192e03a8de28c8f01d4629464380ea2bda107c075041d18c603a864a84cb01d413245f380ea2aca2f8c5050c6d17a603a864e8bc301d440e432180ea0c822ebc07517dd174e03a8bea8a0f01d4318450580ea191a24ec0750c850e961d2849c8a030e942834383874a0e0a1c4c3a507110e161d2838487c70e942f840f187c603c21edc3db01e1))) (q (ReplayFast.packedGroup 6 0x18c420183750842042c2518129028623f40c191c5044e086c28a8141091661fc801901d204219cc7788f5b1212367a0c1c5a50b4e060c0c282d48307169c2d284030306061608d84e883072b4c7ed8fd90b72121c5f24143880604a400a83a10286169403284e911962b4c16a8fdb1b220ebc7ec41438b5e1c742458ad305aa3f6205dc0bb094615540948431123a4a94502919b07de23f426c84b50286060cc8a81850806061c341425bb0462eaa0c3c18725ca66e20c3c4410066569c2458704830b01b431f869f13d2014a0c1c185030e018c55a8754828702ec8cd84b5123a01b42a985490b46167408e935d080504ae8118f211b3e408440e8ef0823b1a9c201863107c6122c113821b03963c846cf8f5b1c424084c3d8ef08177042c251806d0aaa08040949437097212ec38892a511fa0e844c5406d8aaa1524100806d0dea02ec21b84bb044502ee2aa8549040201b437a933f0a0602ec2ea8009018228c408e85a70296237208ec0c108060474cdd8414823b0dd41ed406d823a01b421b84030aa61524060842f146204ac1f7868108f209a4178411d80da10dca0680bb0806152426580c1085e28c4245851b13fa050a036c31700da16742d091d50aaa02ec09485530bbe167c26584030a9210540e481cb0306030411c84330446183424581ed0a36013c1c488fd096e44bc08e8ad304b6381a0c1c55311e21a0423881430306248220ac23b0182122c178431780da16742aa80bb0252154c2ef84cb08061524c448317037e070c0b18309071203042198ad30c4e0fcc25b88cb279501b620a98890176058c18b84030a92030445784332486189c1f9857700da16a42d285a7091e12dc1c4810d2e5a0f3c2e497b305ed172610b81bb060e574c0198ad30e0a50647ed448f8252262a036c41501760c5cc4480c108660fcc313812911ba06a4c8a848f00d915de2a985490e22221437d81bb038208dc17b97b3225e009220ac4150096013c11144158402152420a8389091e100c68c848b056e1cac5f8448f8806154c2a4812912da15da20ac415091d15de2d2871d05aa2b4c2afcfdd126a3f62247c5530c4e052c48344158a92105438888850e7910561ba83990176002420185550a9204ccbf288af047608e4219924330c6146c306841501e213a4061810d038e1d942ed97b315a602347ec441582520f3c08697b30a9e495434182d515a6023412d40bb801202ec12f855e879b013c1f183cd27960dd4bf2406d809e15242d7806d0aed02ee060848f0176096420a459b84a209f22bbc39911fa0e222afc8ef086d0c267bc83091ee90f7e7488e8d0d163a3a12dcd8f01b239ea100c2010a0a01d406086630865080603a80c1071e0f7c2c68201097617bc02783c704b5133e1cc84cb07c1096e2f881290eba239c37983990e22096a1efc5050d99096ebf2920c840301d431341ff899e0fe20efc04130fd03d6344825e811b1194201848b08f2121442c813903fe097ccdd808d0432089412d80f503be55fc0da81c904020f7c74d8e511c8639f402c8577007204cc71a43df8d1a39741208e4e84031ed46b140f5880611e424284650916216409c81ff3376096c1128219011a097c06e80f504020f7c346868f048e3d721efcda50d223682100c193036a24fc6bb8d690a7e35c20ffc40308f211942458859027212140ff80dd01ea3624662868d0d1e361c6c293a70402091c6ba41ff880611e4232848b10b204e424281df1ce2172466c868d1cde4e9c2bf8e550402196c12091ed02a2168c3ff87231c76064c0ff89431cd210b45e5884d05f508065a783df0181077e09c840303be1a343478e6d011a3a520efc13908063a5c3488e71011a3a6a07ac13908ca100c245848501ea077c2cd88dd1a023ea49d386f71f3217a48ed8ed70402250c0cc81a31e2619642af45e99f32100c680846503261e0c2f48201227219da3c1c22f12863b5a37bc589085a0214868459b8806097ccdd95ed036602340c982190b361a4477a8f250a7e3d7a2cdcef91e5214fc7b141dfaafe3ec207ac13908ca100c2458859090a11e4346868f03be4e9c07a808d0b3606e40c681cd038a66045ae8b39169e290c16587830181166e9d380211e72091c59c8b4f0a0a03041898b5e81eb4e9c42c825f23b603d437b8f39048e096e0608b4e81eb476c9d38859299266045a780f50181077e42c81df04be23741e8825b2992246a12dcb4f0266503412d88870c4d077e42c81df11ba06e40c681cd12362d747bc8b390596290a0efc193337606cc0e582191e46166c7ae413988ca100c2458479090a12343ce813903be036c3dc868d0d1e2084711957f1bf5208642c882104be37e4667857f0e46247c5ad48218326208c6fc83d1098207146fa823110423702411c193337606cc10d81cb1bae379c2cdc59b295d1ee606d84031bfa097ccdd81b3037a064c0e58dd91b9a3894348853f1c56086c6f541df88ca100c3ce8139090a1ee46dd8e7104be66ec0de81930396390c74b86910ae23a6c312821b03bd1ee6201868d1d3a100c347846509161e7409c84850f72097c73947b983261ee473683d1038a130473482311c76208627889428f73064c20199bb036606f410d81cb03be39046db88231c991e76201846501be037409a892304be66ec346868f032636e46db821b044e) (q (ReplayFast.packedGroup 6 0xaae5ac85230ca509c600293bb028a04cc0028023048601fc01980ed0caa19a418192f506ca03fc20180130cb62fa42918be0830f14743b4818707c9099611d89012e5a161418188af05564bd2076c145026605b4002802300fe00cc12183fd018a087c10d8645063e100c0768f931a0a3b64132892d21ba004c7ce83e50496196c78a85a31f56011c5f4937714c1099632a979f1f4a122c24680cf18d20f148ea40ed804619140a28133000a01fc019831f0486086c0b68dff0c7e191410d821f006607bc2f9826507de165c49b80ed01f21554b938ed91ede3ecc01a817f0d724512132c6831f61090e01181450266001403f803327760c02102c5710c490706c3f849080ff0b6c0e086a304ca0edc16d83fd05d6090c86c972d0bd6199c118823900fe1ab20e0c2db07fa070470b82711ea608141708fbb21b25cb4805823104723ba403fc57b0c7e01fc31242719a46099605190ee83830b6c0e080a32776009487741c185ba0b7c9dd8f4082db05540a9872900660bac0b6818385be0b747a0416d82aa054c3948033259e0baa011c00500460432052c033065e2ca2012cd0705ba348a011c16d004a051405280d5000a04cc01184a901f20c0401981c130fe1fb4138830100660bac1328257037a55fcbca81b30472060c15790cf0c922b4c39f81a109e509c6180803305d609940b2823104725e540d98183107a0abc56941c1860200cc17582650176095c20181c10a9615340b282392d4e12742bf82710e66114c226845107c2148426c87b10ed90706180803305d602ec9eb830100660bac1328257038206fc0da81c90472060c15790cf0c922b4c42185de83830c0401982eb04ca095c20180d3038208e4867864904e21ccc229844d08a20f8429081a111ce4bcc56982d5030509c6382848b0fcd0706180803305d6099412b8403037606a40c182af15a64b5c32784d903421dec3704185865a22f20b6c02502660e5435d4025828a029406980d5000a0094254850901f243bc826978b23060c0c3b48185262a04043ee816d03825a3c872954512010706201810102a605944d1839d030e2404be485a90b4a13a415c8269074e06840e086e084d30b545699076830f177c2658501279505b6a26990302da17444d14185828a029406a802501f2034c25490ef0606460cbc5904d0a1200140998185072a05140998005014a0354012850901a612a487780f9209a5e2c8c18303030a08ec7c980090026233cae4954521be3ec41258f14830b1da406a802501f2064c0c2823b2d4e5c9c00484030026233cc1a85692a8a3eac6ff8ed91ede3e747d98fb10c2a16540a386b906b24e7a0c2c1930ed2035401280f90f1e0314a4e825708060614039957f2f2a06ccc3f82af072e09a430786052a8a0e9c9eb8187080e197a134c45b08ca03a43eb88710fd22e9c57f81db9fba3f6c3458fde830b095c201949d01aa009407c84a903b6054c06980c503ce07240d88185059e09a43df81750e62193cbff86e1072d09a6201801304d22e942958ba1175e2e9c5bb85292ea909a61348a5f17be2f9c5c3836b17e909a6009801f0806034c06287e50726037c39584530ef6423437c87751026401c1988b88830b100c0ed81530de20b541c880130df21c748a5818483cf007c0a981e70de2061c7e488e91fc23f7400983350eea2fd20f3c5df074e1cfc0ea92d70f7e0644ae0864e830f100c0ed86f115a65ea415782b30026452c0d786f9030b4234aa4881322f1060e7e482df1e8d033e6ff80df1b1502ee7c982dd1edd02960a297b3021a001609981450946042408581290b2e0294004849b0aae388405d8ef105de00d40c190211f4a400c201825f032600140674183b1e21a0c3b390570c161c1401940cfa00619cc32a898d15a21b54c0881c91b3e4074a018909203e086c7ad40058ce615a41938d6720421fc486b8805102a079c7ad80a321de009406782db00d23efc79082890496001205dc55709363e9405d99bb02d3059412f40bb893643940b481bf037a02ec3f34169a1ca126c20184a3097612dc035802b333205a40c181c3037e007c7c98fa508d20c220c1d1c5037606f40d484ef0abe03c49f08ad282d363c489d87a30d05033e051854121dd02ee1a683b308fe11ca052c009040204240a281290216165c251813302d2060c05d80a509c6033c8cd84571d8e0fc48678434819f1a0c201820109760dd424583a5204219cc5688b6f0daa3e94492872b0c0e527418040a5821204a408585970176128c274912f11fa029406784bb06ea0e941d199950285033e2518651040204a48cd92a5267612cc99b83a50732033a05dc4030252140c25b84b509160e9405d92a51d8223f402f83b28307100c10081090252042c2cb837f0306061425a848b074a145c339843715a22dbc1898644830b0dfc09484a3225e59f499d88fc83070dfc09484d909c659f4b9e933b086e23f41d2805f07c105a608481450252042c2cb84a3026605a4933898d0f621ebc1bf84d92cfa4bd20b4c109028a04a40858597094604cc2a48719131a169c89d8641096a0e940a1c06d0aa61524318840301760dd41fe81430b4616a42d691c523aa089c10d8169203a388477882711eb5050e05d806d0aa615242018375028616842ce91d5023a05a47d24143817612dc03685530a92) (ReplayFast.packedGroup 6 0x58a411b889720fa2b4c18442458806588cbd9808d1b3e090e18683de845b033c7d2420b80da10cc1f885d884130d0c01941c18efe00ca0d5d06d0b4a080a0c1c3410065047e06c8209023e04640a08e74823f03640a08e7e82331dd4170831b21861b72035c20100d5040e9c9803281ef159c01940978d8266f203fc15311222a04343402980fe02ec019820b0266079c0078119023603dc27284e109b61dbc03a918327261d840f693ad07de1e644448029009e013402082c30436100c2aa85830322025c12980130636242c41390a30cea05fc7cd4097826a2cfc1ee4081817600cc10581530266003c27384e509c2136c0048081009a186c4c581ed3376023a040c00900fe02ec019995f0416054c09981e7001e139c27284e109b6025c4c5899703da55143258080812f0024201807f017600cccaf820b03ce013c0208097030650b204bc20b00fe04cc02096490356013c00480bb0066657c0f3800f0232046c27284e109b6025c98b864f0e66600c12f81c9031a2b4c0098fdf04963c5a04bc0970896134c21a864e8177003c09e82db0416079c007811b09ca02ec081822c81770b6c8cb80ba8207003c27084e50232079c105813305b6047c081811b01ee0704342904713ea097c006836f042e064c0d7987f0796090c12282dd1c2e3ba480394471ffd091635686d310a2250a121ce011db63f04a238fbc835f06bc00f41c185b6079c00784e509c20704105411f82a6047cb24822d0d4a0702116c60d08b9070683290ee823f0104c3f84952165040e00781e7041604cc08140bb817604ea081c6032f22046408d80f709ce139427084db0c1a43bc08199b908ba003410d836f023e0704b24420b801e046c375827902ab055401941e7801e046c09581e70dd600ca0f3c12b001e0b6c0f18155817e0baa095c00f023228b4099810f2382003c08d80f709ce139427084db0a420dbc004811f02a6155c24d8673200638847df8e9305ba03640198d9f0082262ccdd81ec823f054c09d96491ede3e4c02082dd131600cc08f81ec821f003c08c811b01ee13840878155275a04cc09e812b12a623f4027804d0082078c16186eb0aaa08041fe80ff2c92657c4528687043610dc004801f04be0d6c1d2819312860aac80b412b8ca20dbc373410f803e003c09e81330012043c373812b1ede3e4c16e803303da023c252858e8257003c09e81330012043c37384e10ca266ec0f6821b006604ac97a83a5079606be0d582dd1cee380406c8d8c821f05b42708953009e0104b24801f337606bc05fc0bf021d06be877821b25ea0c0a095c00f09ce139427084db086e22bc02786510606262c877814f047103b60a785e1047101fe09e800e808f3dac16e8f8c804b01f4011ca4f061e297a007c01f00fe05140998023001a003c0268041004a5e2c02780ed0a3a33b466a822d1996349c181820b01be15f4b908d2f1a0a0a0c10d860f18e634f40238cad1a6e1ff467840ed828a04cc011800d001e0134020807f004a013c005800501da0024bc5840302565f240c1c4d3024504ae40780d703de100cbc5812b0606460c3b48183035e0d3c0918397306a122c3959513179106be8c183030ed2060c3c7880f03de05b4062873308a206bc32793cb306a24dc11d84c104bd06be201880f002607bc26c81a1030e086c12f81e703620ae416a41879f663ec432d91788307203c0f7840302da031447286f12e4e097c0f385df0e721cc4bff81228257203c06b81ef08060bfc9628455108e048c09585e718c21cd41fd93ac8257100c091880f0dfe60d411d9513035e097c0e4812b16f6004c87e8bca825b373c6b580df1de104ae14190b70256122c1ee40ed80fe05140998023001a003c0268041004a5e2c16d804f001600147b88301060a1b1428f82390d66433c118863502da035c076840321a260d412f85692a8a064c091873308a20f842758013025a0d7c3f887f70ff620144148849062a0c6c0c18f531ed23d847b383350b2a57c42e341838306385c80480991005060e19a824517965af45f4412db2023ba2091c6e10fcd03b611c89650246522a012c12d003e009407690d904fe1bfc877823902630024ad2412d80661474c3e80ed21de0baa076c03321de02fe0c192ce80ff008c020804d009e0034005816d026605141c7807f046208e431a86330c7e191400f80d704be0fbc2188453131a02fc01285210eda2a040f080ed0d8206440d882b2804b00cc842802481db00cc3b681e10d820ae419c92ce817f0514011800b001a04cc002804f009a010403f80d707de10c42298451046208e431a863f04be1914319816d060a1bac49b818725e501fe03f949d0bca1914201949d0c065e4406b831f07de10c4248845300263ec46c5865b00fa298203fc43507de035a011c133028a007c12180a300462c0c09681311a09008e0a28133000a008c03f8033048603b413880bf04ca490cbd9853906161a0c7178da901be4082132c0bf04e203b40a28133000a008c03f80330486007c2f9831304ca005cbd9849108a623ecc3f902b1b5240bc03e877514bd099603f8033062605b42cb898f061614e41d280692f920f248048265205636a479690272776085c2b585991f863bf4144981486274bd49dd830285df250c80b40bf828a04cc0b68005004601fc01980bf11d9))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4a00dc05f07920f2c002855106fa006c2548d37199633b42cb822d19ba341405c813300ae097c0b3880103620a4a00dc70300be0df42c685510a9a0f2c025803107920eec1e38005005a006caa28dbf32be00cc069801d01720a040d787a9027e13a2069c98b0f520dca00dc00500be0f1c1e583bb079200c4025858d06fa1c0c01685690aa215342a4801f0922100c232908d23fe24044cb846313160ca428f8109044614d40558219033e0a2415680d30035067e5f38bad14be2f2416981211179034e009827d04f6005cbc580d280371be419483070066130caa48a8d15a60c3cc118be714be006c5c34109826608e430692552f16004c92480d3838a0644144402d8aa2007c248840308ca114c2cb80d3120204544c5825f005a01c608481d5055a0aa4038410985360a84038c08124d100b62a8898b211a03142a6854b0a9250cc0ea82bb00e21c7ccb0803303f608e40558141010214d401680e70fae20d443887e918ca31041a9402dab860e4c3ba802d1df63cac8158f6500b245bc35840718e1e05040d64067975a0cc45c3404b8096109cac0838b0445012e02f804b092a109c2c483bb07960f1c251837b00ce086c1158109290e04bc3248787044604a42ec88fd12a6262c2d58070825f17f4bda410980ce08ac04ec1190445025e0a8809680cf017c1bd84a300961254213858900620f241dd83cb078e00140338221013a113415180c7057a0424868951d0f0a4682063cf3f1f56362c76c8f151f62031c96e409d81720884251813320d643448d087870f0a04a42ec951d0142027479f8d8b1ce63c547d8809b218d0276251819e80cf017c0258495084e16241e580052c921ecc12188ce8097109c02f83cb09361aa4025892d0946017c1e5842709361aa4025892d07760f1c002812f00ce1ecc0a0806080cf001402f83c707960eec1e48589084e126c354804b125a04bc316809d01ae40fc00c806900ce44bc0e98ec70d82259438e82d705923df2097d649017259240998709025e123a025c00b001a012c06b964885474ffc9bc869d04650a26357908d0eea0e4c77d8e9d1e5640ac01782e484ff4014804868b200d09e69eb874f0445067e2d5898a8063017c1e483cb000a067c02f83c907760f2c1e38005006109c600280c1084e08e2018c193101a09a469b8031199509a615195e084cb05ec16c424589464f5c1114243ac82280a117ca810a4101860408a0280bf002423283a50e66109c00280c1047208bc501804f00be02041f78141045a509202fc1ed02a60fbcc3f805f00c256540a2862105fa5514a8e8388845f030411180ff06ca080400f8033045e2e9c5278bad250e568a117c30f14be24445f3422d99aa332c06c8cdc843f38a474c80d91b45082e02588ea83d3196c87d41ad802607143ba81ad2056092c79541c594be2eb45fa862b170d06b63ba900681a3166c48a406580be035a028d1c50805001600480510806019405c8225043a08bc00293150b2201ac3f0814f0a8a06ac12993ff01a207a479f8e731f2608fc78a81330a4216a4ab7906d07ca1e9cadf40d188060194112821d045e00147d78f3f1ce61a4c04d8fa529ae525c24d880b1b1610e43e7805701a10146032859100a2001401583c9080608940d5c6931f490196032806b000a16443f0800921a101fe06a849a80db4704a128790801f003c201406580ca053c0288591000a4c5403f802b096a43543f0806d0cfa085c0df81a9035606b4aa08397004e1dc44c541ad8806126c2ab871b1b3e499c12141ab896a025c24d80f109ca091411140978b2e01fe084822280db019400287e1046e01b400a807f01aa592203fd1c1044643bca12808080db08dc0328005262a053c111841f11f9019600293150b22014401584b500d643543f0814f037a07140d6855b292e23241df823711ba088c30487bf11fa042437d80a703da028c844987d08ba0d2c03f868315a61e9c1574005800a189a007c6830a890016007924906ea12dc00480150b2201443f0814f12a600140a0806508360e94290839f2b2a025c27440658012100c007924906ea122c25b84bb0182164486a87e1029e06ac1f783f1084201b410580651b3e0bdc93381bf0485082e201888b12da407c83a8ec1280640820d5c0c1029e10cc113863305ee07142ad80650df6050c060843304ca148204bc6c10355010e2748521284a215c04b400f80a203042c8814f0446003c1c488fd0086030485a821f0dce046609e8244808701440608591029e088c0078389096e23f43f0842730fe010c27284e702320fcc060814f042e1bb208cc14f11fa030408c4043829e014406085910446003c1c488fd084e010c0a7805101821644111800f071223f408cc41f046d010e10b82450dcd003e06080510b22053c11180ff00d61f841b283752e5a5f94004840300860f1c213841b07920eec24883cb0a4213a40078245003e1b043d296492e6e06ac10b908d05563d9c8158fc3023238ba021c0510182088c1ba97e50086089c105822c84cb1b044be42458282003a105c40321aa16443f0814f038a0f3c1df90eb09d21b040d591c4808701440608591029e088c1ba97e50012100c086886100d643543f0843300da082c92188af07e209140de81c5035a0efc021826912da0f3c27442458806043412281bf031a) (q (ReplayFast.packedGroup 6 0x4600c801130fd003e04a98208013010c03181810012125c094800f0086189c0268081027e0504373803707aa0f0c1eb8201016213a406182370c8a18cc86e855b12da1b047be8381067e2b4a061c1810012125c094800f0086189c040813f028200dc0de825e8163018c27480c301a61c543d2897d0e7605a4480406381e6341201bc1810036018c01b92f480c7060400d8201092e100c24883fd2c9208b400f82270a4214cc1f880b1043e018c341907b04be588c1a28343227606ecad384b503421bc45698e0d1e8e047c6c840b187820f4c0df858501fa13a2031c68b0ad63d9c80b866b1c5d010e00780630302189c0048081028204240c0801b07fa0f5c7758dcf1d963bdc04c856f0c45003e0c086270012124424b801b010204fc0a08043050a18341a180b1042e003c1eb96488163018c004818100360ff47758dcf1c8a3bec2ba85c480870604282804280c7055c03181810c4e0024248849700360ff404080b1047218f412f81931286131c0c0801b202e349c3d390dc816306043138081028204fc10080090162010e20e821b008502c60c086270102055c03180090922125c00d83fd050a4cec11d851b21de097c1a181930d060bba031c20100c6060431380ff025200242488497003611941fe812b027e0504058821b04be0a1499d81930a360fc4306894306860cfc45a88fd021612d48cd82450736578c4c540b182ae08ec20e8043ac920f541e18d050085018e0ab863d0302189c004849700360ff412f8193128604647458f551c32091c0584037844e5922004c181003600241d283ef086a18cc322850508ca00dcafa8627010201041948141027e61fcaca801500320e7c03181a7047e03340198685045204ec1878ba724922ebc2938ec7121a2eaa114c193044e19fc540822f045233cc678853f19b9033611f8181003600241d283ef086a19143138081028200dc020987f00320e7c0d395950caa0ca4308840308ca0cfc34a889f114e45f48cc87eb2e2e5ce46338a97019a307212bcad31ef908fe0c0801b00120e941f784350a0a19143138081028200dc020987f00320e7c0d38063002e565409f86330806095c87a8ddd047e086c6829424847f0fbc49b85a50302189c040833f04c20c1c24f89130dde08fa130c1810c4e020419f83ef324d08fe16a8ad30cde3f6c7408fb71e8e3c5c7f085b90b6e08fc85d4257802a1a14201867f1bba08bc6798d37207a33c466e85b9047e2dc20d3c3ef1dce238c25391dc806f060431380810282006c00483a507de10d42828611080611941fe801f2c92089c10d8109034e16c434c97ed115220e412b8d531af2366c01b815d0afa51b43e4425781020ca403e8a7310220d4c19f8afe834f0ff410f81a70b6e16f43128e19075a354a122c8fd06da24720c0c14b0301069e7aa85731af1060612281a7048a01243c6824500920602122c24508561792122c63d0476027c12241a7834e05bc0c041a7834e16fa128c0092a890916249863c84873e746c583ad1f55084e5f38bf1175a5e045fa41f3883209820f7c0050e9907b60f78032822b0c9cb11859d051a560c08a8436835f1edc6fe416d8426186c1d441538a3610c204dc09b086d0456002823881fb25b42cf85ec81a3225421b40bf83da00ca04dc0050475025e254810d044501fe6ee859d0f4e05b44264071818218cc9f6405f924622b402f90c7013602646da405f9c9603646ea404ba3fa007a018c58909460e2c122402d8ae200e200dc129005a006c02f837506f6128c025803107920eec1e380050012100c12f8233047602e4038807f11c207cc12993ff050e50941b9407f825226b42748713156a3df2038c12905a20b641348251053e1c4c4d682b8805b025c038802d0172017c1e383bb00360dec1ba84a302660b5408d8251053e04a400480fd00fe051204bc01b025201c401680b9000a017c1e383cb07760f241bc837b06ea128c04b80bf20d6054a05fc0090935025e05c80970936035c12b9632812f02e40948953059e128c2268521012e074c10c86411d8e1c3c398870d0ed6007c8d0847d01a20d1c05f4097857a0454a194071805a006c02f837506f6128c02583c907760f2c1e3800503aa0764831821904ae126c04b81af0aa641ac8368069057a32d40c8811500e248320d7c0b90036017c1bd837909460eec1e3815392da262a04bc05f00360dd41e580050792076412b849b20c6075401680b906f6128c1dd83c7012e113403482bd0a4223f408a9269241a0aa4a19409780be006c1ba83cb000a0f240ec82570936418c0ea802d01720f1c1dd837906f6128c835895306e6262c8a68133055a222c455402d800a017c1e383cb07760f24025801b06f20dec1ba84a3047608e412b81530806126c0d781d5012e088c83587bf010204fc366801f09d200b400982ad111607120d7c05f00360dd4002804b0476095c24d823902a60eec1bc84a3035e0274111906b010204fc76341af8036017c25183bb078e0b5414f81ad813a477a033c0670025055618081548037002400d410f84660be435b401b80be0f241dd83cb078e001400d849b0852106c3d6837704e2189c12f810f028204fc1168857284a010c341834725e61b8a00dc05f0922006c13c41679dee3bec4338efc821339146b580d91b9d00b61c987e501b2) (ReplayFast.packedGroup 6 0x4e9c2f180210012003c21683ab084a0dfc0fa91388043003c004809b02da017c118884107021a3c0d7802080bf002402f809b8012034202fc60314220b5a007c009001e03f4201805f022a026c26284330256085c076409b8806003c02f811501fa00245e2841504660bc447884790269017e20180fd001e0024060805f013504560e4825881fb100c08a800f0afe017c060800f01fa04740e695f507a1047604e964881fb03043e6800900e2003c952822302a6053cb2481cd2bea0f641e2804101fa262a08ac57f001e0cfc08e835f062e050c12c81151a0a0f020a1c1c90386178a02fc1c901e900ce7d9813b0eea3eba007c4030066003c246805f0622007a02fc403001e11e424680330402007c02f807f98ae0c3c653405f8182050c02f800900e200cc0c08403001e122c07a82e504721304265850d00fe04a49af83428303100c007848b08f212340198201001218ec62b8171194d003e0a1805f080600cc0048fd91de20604749814b001e064c07a400f80120ff40608e21006a003c14741818012017c77883fd0ffa3c840ca8181018201c47108035051e1fe43e5815d016e3d6c04980cc83030aac2e641438286100c0198115029f030404e4143880600cc00481150182224c6ff4115801204ec7d2848d0621017e00492a9037e09640f74033880600cc02f859d00120304038811501860fbc1b6829a8067017c019808d02320a4a02fc033091611e4004805f023a03b4383813513ba07fa09ac009026a27bc31d8680826b0024286868081db017c08e848b001210dc1ba94830e0e002426482f701be27bc6fd868d1bf9017e02f80ed025615fc18b833f0e0e09cc1e0412b8472296c11b405f80be052c3f7405f829615fc1af833f03f60bbc212842d0916002407b80b10bba559c0fb89f709ba0f72019c00900661c1c67d805f0efa081c0a78585062e0cfc1e0405f80661c1c004811d00be131208ec57f0731017e04f803300121c1c67d88a4806703040c0813504360474019800902560a040588063028244cc0a1843107de017a0a1c57f0c6625b410d80630842559c0a186bf0e81050e3198142825718cc09581290287177c07a4135830204741468231026a03cc0404135830204741188009051a046467d91dd0d3604d4290842100120ff47d18ed11f2a360c735857d26a6004cafa81b928f904761468009044e5ddc08c82f680670604004811d086228141f78033043644d4058814100bf002407a83ed022a064c02f8d9e8067002408e8153030215fc01983e306825fc40a140338462002408e8a05050210c41f792a5051a06042bf828907e2167c2d181cf00ca01041a5803315a50a260c9814380120ff476889431f29047614681810c6615fc21081430252047414482a08287013c00483f102860e22150c57f0012440467d83cc823b03d40c0857f0396047431782a11bb9047689a84210c6615fc004811d0513132c14441818012026c1f682230232388426f8d9e801306040608008883706341cd83e083e71a242fc403383e600ca14cc68905310456344811482db1a240b640fd8d1203f2030c0610065106634493fe80db01b401942db8d121dea052c2db0149104e344873281db1a2407644078d12126a1dcc68907710fee16d845e879b1a241e641398d1204e2046c68901190fce220803287e31a2476043e38d120f8a0a1c68902850fb6344957e87cb1a2432743df91ee00ca1edc68911c90f3e223803286230b6c18843cba35a00ca1e1c2db2b8d07c616d81f08783260c01943bf8d12233a1ddc689101d09563448254852f0a5c01943b78d1218120fbc1f700650ebe2a78032826f1a2409b43ad8c4200ca0bbc17700650ea6344855c874f0b6c87741f985b607e21d2c2db08250e8e16d8498874314c401943998d1213c219ec68906790c96192803287271a2489d43918d1265f2193c689064d078616d81e0871f1a24ca94117822e00ca0f1c2db03c50e2e3448eb887031a2436d437f8d1219da1bec81900650dee16d8af486df3dc4019436d87da00ca1b5c2db09850d96344962286bf1a242f0435b85b61f1a1a7c68924cd0d363d08032868f1e6401943438d124a7a1a0c6890e450cfe34485d686732b2401943218d125d1218fc6890b850c5e34485d286270b6ccdc430d8d1229ea185d85500650c263448646860f0b6ccbd43058d126662181d96100650c063c5803285ff5e2c01942fd8d1243d217cc6892af50bbe344864285d71a243c042e585b65e4216bc689095d0b2616d94ac85871a2486842bd85b621d215cd837006505f60be803285671a24c1a42af8e5a00ca156c4fb00650aae16d89e6855358b401942a3aede00ca150c94b00650a6eb8f80328527281c019428d940600ca144c93700650a1e3948032850b1a24ae442818e1600ca13ed635006509ee16d904684f31a24a47427785b656da138c2db0c1909a634495b284c31a24adc425f864200ca123c6d90065091692a8032847f4694019422f85b621fa116d125006508a616d90d8843f1a248a5421785b627620fdc3e50065069e344907c82d31a2492b415785b61a12095c7690065047e3b08032821709dc01940f385fa00ca069c7670065033616d81fa81871a2433f40b1860a00ca031c3070065013617c803280870b6c1a34037867e00ca00cd5c30ce1))) (q (ReplayFast.packedGroup 6 0xc35e4187830e100a1c2c00307090e0e0018382888b000c23d41238246100a1f8c3f108050216001808487db0fb420143e580060f942014443800654f21edc40300060f6a220c6cf080510e632e8402877f100c00183be8777000c1dd840284ab000c12a8402886f18ac20143b7876e100a21ac50b080510ce23a8402856f0adc201443180061d1a09bc403000604da1d4c3a908050cf6201800306790c96001832487270e4c20143918722100a1c7c38f080510be76f84028717100c001838a83fb000c0fe442d8806000c3c4436586ca100a215d27308050d3e1a7840288533d442014427a476100a212d3030805108690e8402883f4ae4201441da4b6100a20dd939080510569958402881365fc2014405800631d21fed5dd080509ae001826a86430c8420143ef8006211a18fc31f08050f8e6348402861b0c3420143098806000c18443dd800663c21eccc5908050c16201800306090f36c96840285ff000c17f43c5adbe100a1e0d37708050ece70a840285f3100c00182f885d70bac20143afafb2100a1d0c7c308050b0e2018003058509be1378402873750e42014399b0ee100a1c4d8c308050ace00182b308050e065b2840286ff000c8e042538006094a157c003055d0ddebaa840286eb35ec201436d9522100a1afd52908050a16201800305090d2e3e0840284f3100c00182788687000cad742698806000c1344131800604c2130c403000609821a0c0030e910cfe00193f0865f4fec2014327aab6100a18bd08b08050c46a8f840285fb441420142f7a49a100a17ac403000652ca177d3f508050b968e4840285af451c20142aba70e100a150d36f08050a6e9cd8402843f087c2014293a11a100a147c0030f7d069e0d3840282d305a42014289a946100a139c657080509662da8402849316cc20142378b76100a10bc65b0805081e30b8402840b187420142018006440c20141ff8006438a0fdc003193107de0018a8483eb000c52941ef88d6100a0e7c691080507362428402837f1a5420141b9a202100a0d7c5bd080506760018aaa832b000c543418180062f0a0b6c6970805054e34c84028287000c520412b80062f22010c05f0286100c001812b0596054c64a992d16aa630c196802082a704ac0018403080e054c5a898c325122f2a0a9c403059664b4194814f825203d2095c0030806324c64c89f301ea2d4c1a280372f8a2f2a07ac12b0805017e0018403022a017c07a8bcb02860d142028081029e324c23b8c98829f000c2018dbf068a56ac16584ff246e3254221822d059247f20a1c0030806304c4cc8c0f18220b2cc9683290257020423b40f58806000c02f80f51822630c59040f5800604547d280f502562d440019781006e0e845aa412b80062d4a07ac0030806045419a98c32006324cbe2803680bf03d426b84eb034204ac0968403000601f40a1805f187204d4646405f8006100c5a88b4f26ee092402f41438006100c08a814316a214f49bb886b018a45f41228461065e15920a1c003178604d620197c500be4dda095c00301ea068403e81351796000c20186df31ea303461c812a826b000c2018c1319363254c988dbe81eb000c20180f5026a304c64d8dbf018a046464a96df027302ac1114135800601c4c7a8b7a8257000c5ab98f5164103d60098403022a04b409580f51f4904b60018b7a8257100c32d81150f2e1c4c08d82cf1f12100c697902104da0bf483685de823b000c5d040c38186100a08ac40300061a4a07ec4b5097d03b608b825c81bf2c748298aa081bb19cc17291fc81b71b241e540d182823ba2067c79f2e2e1bf454c40c189ba332c69389031a6d02de05c898b0952097204dc041249261fa04bc4e90c82025a049c1a111920e6c20d801b01e102360018345110202043b192bc80ff000c5aa407180062f2a036c00316ad017e0628244809f000c03680d3045a01369d68062807f000c01f4021845a2f2a007c00328dd00262818752800f02fcaa040038806017c001800700fe04e2003c00701ea002400780032f3e3e8a003c00300fe02340c9805f0042003c00483fd00a223cc710901d03de086c77882051eb5000e00480711f4a0024038800f203a017c710804f00420ff40f780f52982071c77881931e423f6401a85710c2a18943f887f91eb6435c40a87cb016e024c001800702ae06747df804d200501c6027805f0042003c004807130c637fc0f794c10436373c17a8ddb1bda14fc6de807f8042053a038c00901b61234245847900420804313814f010218ec33294a300fe0822027c05f0042003c00483fd00e204b404d804f1aa6368c2b88691019e369c07a821b088a35e2027c09b0012003c038804f003e017c01080df01ba033cc318dbd043605046f68e1705be0a3204dc071009e017c004812d001e00841fe8e21203a367c2b881a50c4a3d6c304840880e300840078009000a048a027c009001e01c43f3804f06ea0ddc02f809b29460e3c14c871b09aa02041d787a70ac609ec11c409b801200840a7863a80e3017c007800900e2048c02783890b12490c19340718916003c004809b00e217bc1d940718252140c4688021001e0024038896d0e79026e245800f00120adc6cf807d14b9017e06080218296100c004800f00be008425e8fae8043017c004800f11ba2774010405f8042) (q (ReplayFast.packedGroup 6 0x15b48868371030e20ec0db86291e2906460468051050a053403183ab1f563ecc7ce8d8b32563b642b6803d034a527c17987f90ff63aa442288490266028c11885951f620c34b2440518b12006c17a8050829b018c0a681910b1634141614191829a00ca0c3c3d504c905d631181af033903060318611006603040a6c1bb072903060318611011a00640e7872b0826018c04686110032053401983950c2200640e7872b0b82006c07b80330c32071c26783e10182620c1cb8405069e0a4a0a6c611039e1cac2e0801b01ee18640a681a105b210140c9864d1dfd053630881cf08261caa07bd19b082612d2046c063011a184407b408d811a018c07bc16b0065023600f85b1011a0c3c08e8ba7015222e443888a302a5023615985ff0c0615fc142812901ee02c413182952f060b0a031c0630b02053404681c9267e06e2046c14d0de2018c2c0933f07e212d40dc81c307b6506c1308233013e567c397833d02660c7c1de898a80c7018c111814d02ea0984378933f2b76128c16a81150102023401b829f018609dc0ed85210892101a031c13300c505e67498ef11eb614fc7904063829a09840318b3705d9018e0a686f102f203f40d581c7024616348649337022a018a07ec413003603f2031c1ab04321c14031417985b205360bc81ad0e6e05340c3819503461cc439c81f7087607ec1dd82390322069c2c68383003620aa0fbc1ad029a0654398873903ee07ee11a839483ef1cdc1dd8191003604540ed419187761cdc0c841ad8e6e05340c3819503460d0c0a58190834704a439b87392a02088c374814b0036082c08a871b1176076a0cac14d038e0e520c3c14d02960a3c0a68737030e071c0c8c0bf0245061e1ca814d829a05e62c3976b058505360a684cd03560534203823b017a04a439887390e6e3414119809f1202113c4c5414d921e001439b92bb029a1ce448084bf08761584121873712021ce415883e0829b4aec39b828f13ca05261d580bf882602fa081c587040103ce18281312e4d032e0de8394814f19cc2be831c812b07f410d85b100a2006c7ce81011db215c47d88595044237fc01a813b1a0a02540658f15033218543f887f70ff21fec86b8829108a2124a5b8e7307de28cc08183db1f660c6c20980a386e21b442e3409583fa086c2d88051012a028c053840708c6104c1cb409583fa086c2d88051078602541f78244812b07f410d8fb107860a0c2ca81011db208846ff80351a0a040c1ed8fb302fe1fc486b80951e2a06640bc824b006e3e4a04ac10103fa086c76c822107863414baf810307b6180c10085b100a205247398095080e5474231889901e505260fe82211466051e01b81ac81e7061c00940cb8b6207f410d80511a0a032c1f78069146606440818284819716c40fe821b00a20884b248149080e4c14ab840958c0607f410d8fb101e603340068221018a59246ff80950b62014400d8f9d06b2165401a8571028e53d40c980130c2a093c13980cb0fe21fe47c985470f76143c1338f6e81e707f410d80f31f26093c009414983fa086c1108dff006a5924ab894cb050a06dc3b78f7d0ae207f40d181490fea359a0a4c1fd07860c6a088c2170221050e90183168257401c0a0853282230c5c90188be81db0e546c140db9f4a3bc46cf81b5195a3c8205fc40700360e5c42f4077872e101a02dc0bf00e20a0c03a807700b6036c02182c108de0c9c41a87d7142602ea02dc0bf065601c401081150eb62f94160846f106a016c45188f501c3187c24486110caa06fa05dc1150176088c05580bd01720d84073407780e22da403880bf01c21d6c1958021058211bc522805b8e0220cc43282e5105e206c0a491b31062172c4278115022213fc98d8661242a4114148857900ee092412c86b90f7a016c1ae40e181b60b04aa88b6c81b72a4c29b8cbc817f01c406d8b69017e2db41378a44817f0d5c03a811502fa082404080bf148a2da413e80ab017a08841d682a9018a1b2407387d92089036e06d80e1057e2972070d765105e45f417e80db0662047c1418075197a0824040827d05aa0df206dc33105821c0419392fd105e20cc40d886501c22a5c27f80db0fc503863808075038205f4104826301020a4413e92d904421b24154407180420454292807106520cac03fc28700ea02040764071917221dc41c8283029901b605d84230445008608a8021030201b403f8143025601c419980e082870cac1fd8142825704ac19880e181c2050e44d81f6825708241ab80f5028501fe0fd889b066201fa036c12b03020084141811500da1b7c3ad82b910ba101c3368d2f06261c12036c11507ba01b419880e103290f7608a833301c20a0c0a184470869008601081f486471d6c08d95ab1b7e0d141ee82c908321aaa076c42304f9017e03a824502320354076827c8043017c010812b0826101c03a801b025a04a40d0839708060674167818d06460f84039818100e204d40094403822a01e40c041f383e6100a14cc2990805076e47984028063076c2014003800600c213fc27f0805067e001819e83d307a420141c5838a100a0d5c0030356100a20cc0030832100a22dc0032b59115e241840288ab184c20142db8806000c16d402b800600aa209c0030826100a21ec0030879101e2018003080d0ee600183b90805114642d8402888f) (ReplayFast.packedGroup 6 0x2d0c10b81dd05560dd4963824904b221f418c406b804201d4071808f00520734056839700d601542758ba728a221ac8be80f1015a273c5a082fd03ba017c60140f188ae004a035c029015a16c437284cb00d603c44e48b3d05fa0a8402f8c0081e300840e684f928a221bc438886511460aac4998b4111ce1bf427b872680d700840e688d711b2228c8cc82ab24ea2cf2014c02101c6023c0e681a1031a01ac03a8029017e235c46c8445105621548cc838d24ea315c21c916480d703c40104029804200a4194818d0342038c04781cd0f2e01d405f87e7088a20ac03584dd072223e46ce986b0d6a406c77783190fea4b72014c18d01c6023c04080fd00ea02fc0498223105600a405c80d681fb00840c681a101c603c60e68c6504da149407840e38042073430c852d00621d2c01d81a1031a1cfc3a286c90df21de446388cd22fa466421395a31679023e3cb8073020a045c07180ad000f0084464802900860d5c0428075010e07340478133000e23f401380f9060203f456982d507960a8c7ec8c61043604041eb81d081fb0e5c0d0818d00ea007425480f9131641ac42180fc811f0e5c464802900860d5c09f808500ea088c12e82a50952042c835808f031a22dc07ec71112da083c46181650b25023e0108075039a2b4c16a83cb05463f642c380fd0de500a603a80292096023c11140e38042073409e814101c61f443eb917d10e249d460082fd1679045e0398105004201d44648073039a041c4e48b3d0246031408c80e904461f4412e917d0542045a091c02100e6041c59e82170236021403a81cd0f2e051412283290eae0a8423688d718ae1f5c45180eb037e02ac2078f9d201e349c80b81bd07aa5aac175411d83421c4c04b41078042046c0e6852509f25144435887722fa1f6c09a80e30652050401b839b256661aca078b391682195437c83970342483a071c021039a00a40a280e30445041601081cd18ca13e4a28886f2366041405192a3180a04d45a141058042319429281cd0342063413680f1980a0ddc5a1403f804207f418480b5007e38b2060c02118022cf462a8217028502b601081cd0f2e101c1ec82892041028e010803118d502660ee803701e9008608e80210302026409681f5023a149c14d88771072049a04cc099023a128405181150252060401b85270845028e04c814681370204111409982e20472047c12904b9023632a823e80c304bc41e8200806300c45f2876f0c3200ec0468fdd026201842508031286e3f840e696391fb2006c07b408d80622f9403082cb00622962030cba7006300c4009405182963eba018c0a900620144030937f14e9018602880a90c321dbc436887122da228c0df841f0caa31b4181825b05dd0146054852d0c32044414d83b310e2228c0df865506062fca018c619015214b4a2488711146014401d8317082a107c1af865500620c0c5d783b1025212845c48a61006e10cc03040318b6214b4054944910da45b430c8751102e1de436486d10e4a00c47be8fd9044e006c10a941f1f9d018e26c84e300ab03c400d83e480a308dc0a9403b8ede006201ad977149100ce098821b07e50066031808d018200cc0fe82ed03fa00640dd85bf02de023a00cd88903fa0a2c38b90150942047400c902d154e2bb468d8ba7046e3ad45d28441007500ce031814d00661ab401a8efe80670aec031808d018205340198051050a086c1a0809b0ae2028c00d809900aa064c0d8815b0fe2435c402801f006a3da480c8f2f2eb21b2c8178e9f0bfa114c10840a380c6045481180350ce5026604c81c70826048a04cc4132bea048a01ac2bb00c60234060814d00660144142821b0682026c2b68115006a3b2c6e78ef10132006c07b8eeb014601540ba81af06ce2aba051c1c70362004c0848ebd028208f47744055830e099416c84d710bd00d615d8063011a03040a6803300a20a1410d8341013615b408a80351c42335400d8e19007a19d43fc87fb108a212420983710da218a416180a31bb500d6031814d011a030401980510436045401a817f0ff21fec422884900aa3d6c209803300c60234060814d00a2086c1a081151eb6006c7aa8cf305760a1404d856d06e21b4431482c31e06028e0d88125015a055202ac03502fe1fec42487f9108a1f2c3fb88290fe220143bb82bb00c60234060814d00660144142821b0682026c04c815d01460b7c1878805072a064c0d88105062e01544038e5302823c6a082c115114e466429d8ba681471ddc2b68115057607ac1dc81e5062a150c1f585fb0b1206fc1ca88a11152064c0e381b1109e20e42088353014608f4439409b822a40a43388ef71a6a34e47148f6101de054c3b98777006a026400d889f115205fc80988390fe21fdc3fc880510521f2c0ae84010a320b9c0f583150bea17ec1a9902709a2030a028c019205a3bec2b681150e56006c07b9015007a19d43fc87fb108a21240288eb501360dc436886291e5606c41ca409b8136119a028d015095a44340d78467038e2aba019c06300a200ca077c11520390146031808d00a203040a6819105763eac7d98f9d1db200f433a87f10fee1fe43fd87df108a212409d82210266196408a8f3f1d5224e478a910d020e04140cc983f01de1f5209dced91f3a04547d280f70276026c111413b807a04ec7d987731f56)))) (q (q (ReplayFast.packedGroup 6 0x116209818d017d007645c8020802b008430c80a90a4a21b4438916d11461de421596f080130054004800f068a2eba00acba70042002408d8145018a020409c89a68013008400c800300120114035870f012202a402591e9009e07f4026813105f215fc2c4891d00a201a411883a3002a003400e988f010202243c980bf008d01a6001804500d6024400c80090e1e012c02791e903fa0cf4032c02101521494211404f847608cc04f83a280970084022800300d60244054870f00120064032833d009e012c11d82331f4233fc1bd809f017a0b6a032c0030dbe101c008404b83fa00640018009009608c41df83c30afe162400a800d01120522025c02103fa088430880450006024445c838b10de21c402891b3114613b4032404580420064001804506d6010c0e6804b1e1a33bc09f80168097002400c8003045e534c0c58233263e0a12022c04502a20624034800b002a0dca022c00300961c3c00c86a11e160b7c16e8f011e0a07c40f181448013008400c80030fe60024025808d23d202642168619008a2d0a04cc7f30012012c001870f011a47a4788858b04f1023601080030fe60024025870f027e07347868cef002d0136387808c80130084004800300a201ac387809101524dcc276886f10e246cc451804d0c2204042c58065011b47a413c4065804202440548141037e01945508b1d2e1e28f2032c241049a3952026c021009a435444e404da3b60134035861f009e0192035c00f168a2b340b98c0680cb476c00c81f907f23cec17082bd1ed9014659d8ac502e62ffa027c0210c3210b45a18173159500260048002809b00640fc87f3057a1d62025c019001e2d140218c07008b0cdc7854033804207f40324019974e000c02281fd0052034c3878019009601340278183031e091c2408279069a00cc07c81010afe162448e9249021a010402894bf1aca2a9a028c2ad03b1013e02280290032012c0988dc70381013606981fd02060be40f681830099012e0108019005202a400186df10ba013c2038d2e8033011401480d300060064283827d045a1b7c42e833f223a097a00cc0210a4a006444788711146011401480030e1e1844054806a8033011402882b300060684014870f02061d0c00c804a80d702340df404b804222e443888a3008a08042c482b300060684014870f02061d0c0fe861101522d0c1a58c5b037e218c32a804b031e0b42028c029008a000c38785fd047d0116022830900a10116010806b117221c445188770fb601140548003001e02646378b450c3210547d783170b620e5405f8073036603a41268f2a81330c2c0014077831a0e52035c021008a0bdc5d6406582960ff2025c0210826034c45c88770fb602a40c68093017e01cc04380e904120704062814501f60d1a022c00f0c3e2eba001c021000600c45d6402b8042073411695ab068a36fc33c845301b9000e001802b005100fe01081cd0646017a015c021039a0bfc30f81290a0e12743ad86ff091219ec9b085f70a420c4c22587048053003c5d740038042000c0188c6518ae003c6338b3d0696184430f400380422e8c45c886b10a6114443791b310ca149420380290062003c5a28b1d168628f45a082d70eb6411490a91b525461b242d880ff00e6083411187e700060bea014c0210062003c0148a7118ba316c4e28c57068a03d2014c021006207bc014802b18ca0d146df95ab00ea1d6c1918081069a120414b827d07be01940b481f3043a074a015c02100520fa40f788b910d6214c1a28dbf2b560ce420382c9009500a6010800f18ce22e4435885308a22d1200fc41300ed003e0078a4e802f104c45b840680230e547d2400f8042073400f807d0826004400783671b3e0e14807400f8022003c00f807d18be04d459d40118042073400f84130022005c1ec9020802f00443cb828880230084251800f0236007c209807d039a1e5c008902104a241b40618559073a167476382b718c604d45a04011842e004a007c021003e13f40078ba70a4a07747558b1c801f00840e6801f0826005c03e8011001e02b200bc1fd0612407a008c021039a064cafa80ec801f00a400f841300fa1e5c00780210ede07346cf95f5010a403c1b480a7007d003e0108413039a367c6978011001e3ac4099804103be005c1cf942f20d60944100802b2a25003eafa8021082607343398315104e428c035900f008a003c002901f0f363bc2035c021082607341b4815f007f3bc40de81aa8053008400f841300fa073406a8d9f0ce657d401f987f0326058c0228ef12ba2403a00fc01f005201ac051810700f623fc04c8aa08147008406f8021039a13e4a28886b22fa0bf45bb406b803e2cf4563806b1802207c17e406b80421e5c00f8395167a085c0478ac700f6272401481cd00be01ac19d838118c5023e01081cd080e0a247d1406b80421c4c0d0811b042e07341cb805f116e483432082a10a36331467d826b11ae5c443eb88a301d6103c0df40298042007c1ca81cd015a3e9401480a3034201ac6328b3d018210a42048453048901ae01080290146073429284f928a221b48b6806b0c321d2c3bc842f0d9216c40bd406b80422b2c5a1905300f604d4602402980421c8437e8031159631941668420803f00840e680e30052007c03589d313aa319405184f928a221ac438917d1146) (q (ReplayFast.packedGroup 6 0x135427583c707aa04a40a58225004a00ec40688b900ca269c435886d10ee0ca4062805722fa172c41c813306a600b410380491d6600e477b404980420024000800b005a081c1948397110601240b38ea30142048429080cf1dce2a6a024c0030012008401c83551d5a0b2c98786d7279900b68128efb005a3ad2023c14b00160e5c02a802780e6009601080ab05a600ea005c02100020e5c23285b107920f4c012800b004e0e5426584c1008e046cb2286ef01ee04a4546803b040614944d3841d07ea2b8a023c0090006011c17f803b0026297c5698184808f0024018c1c50025009e03b800b804a37fc00580b9013e014a005c027001603540998009067a0dcc1948001004a11940cf8ea8804f000c004833d00020f4c01285b1072e119401880c50266009c05e804903fa09d4288824500ce067a013c33d000211941cb85b107a6009401880c5026610f4013895306e602dc2549269279641ac36182b306c6043a018c0030042002407389a70fae1f6c5b58a95106a22a415598cf06da32fc60d80bd011500960108031015600041e483d7072e011c745840f004a14ca023c0ab013900ee0048be680630084055800107920f5c1cb80c501b231c4012c12f056500468cc88b917cd000601081cd1f4a008400480250076004410c8225018a02ac01881cd0282039c3ed88a9008e12c432a816d037e19cc7788f5b23fa0002023c021004a0504008803b0432073428f83f501ba02c2012c0210022073402380bd0092052c0124047806212ac1fb8011087a011c09490b30652008400480ab039a3e94758822b0cc6067a023c1330023008401881cd1c4202d4023804f1d2603646cf88c90021013e0108009039a38840598fa50ce600c4023885909563a4c1fb822301b2367c020808907da032c0d9819301de3bc493687f702f220a40ab831a808f008400181cd1c4202cc7d2801102821b5480181bb038e07240d88ef11b3e4074790805908b20cc435840318042006409481cd008e2964292803100be01fc0098a4b0412106c53040318042000c52c852500ea04a40e6806d06525a5c0268a4b15a600c436f8a60809b008452c8525053621ac8be81cd0646004c1508a60808f000c0108019039a01f402680470646004c1968399009e149414d813505a621bc5f980ab109646cc11190a501fe5a4a027c00300420cb41cc807d039a2fa45f282a111a6235446b85cb109646cc3eb90a518962f6405588c5220d011e0018019009a04a402783290656011a027c0030032013409498cb07322e045c280f50dbe010a026c003004201f409481cd00be004c02698cb07322e045c2852505360f3c4378c3516fd0136001812906520cc4023c0f51701008e194806c8033008400180090032073402383070ce6400c011804300fa004c5f3813517e9011e001800900322f9c52f83fb00fa2e1c64b83c08033008400181cd1f4a0e5401d804700fa367c06581cb038e06cc778901d0daa3f647908141057e0064025c05d08b1011e0048a5e807700840e681fd040a052c7d0403191be0082014c1b3072900960fe82f0803300840e68e6b0296008400481cd1cd60e5471f86c700320c6c1f681b3104e3a34a3a8e4a8033008400481cd0d8e39ac71f8d5d06360e5401788270326498200ac8a3037d003e09480ba8013000c0b880210006005432a8031001e104c0d08407003e002430c876f0616006423180c5004a0e547d78d05027a050414280171f2601bc389998d15b63c52012c021000600c420981a1039a1284296861900760634022826d0e7e01cc36480e90fa61f5c8b688350ef21d2c5b68a97319e307200cc021000600c40078407003e002430c876f089a091401d806115fe3f7200ac021000600c40e686190ede06fc450916d06220c2c00a8faf1f620a142fe80c2802b008400180310c3207340df88a122da0c44185800f0942006c0048015202e40ac10d822b044e3d9c7178efd015e19d43f8880503ca04445f44015804200c4185800f08260684203876f08960e54128803b031a4c2c81e83b70a41003e0108003039a128430c876f1f4a19cc80f830f050a08ac113830b001e0bac810400f800600840e684a11f4a186480f822b1c4202cc05782271de2086c7ad8673061e17ec0f58809214605640c983948013000c01084a10a5a1864054829b10e20ecc4518415037e00247d2901f043608ac1138f5b1c423bc42fd80af0166447c83840098042000c30c80a90a5a0a6c43888a3037e195420a85b110ee1f6c41c83b30062128400f8413080e02fc0d091ff00e603a416980c50156091415a84632f6a147c111828101020104194898b06a61c444b682bb2ae220f4795824d0025000e01080090c322e9c45c8871114610542d88003007600643a8852510da45b41da4009975a00240a5800f175e00840e680090032000c36f861f31ea101c10d835b0e090026010801900060024014931f0dbe1d6c30f85fd06ca184419f883f002a02a42038d2f04f61c1200ac021167a0d2c62b400980522e9c0108003001200645d686190076005427584f509f20634011873f01e60fe200ac02100062eb401d80190ea202a43879451004a068400a4025804200640548bad0c320ebc2098fa1050a009452780131b06008403980a9206e0f0443880c5114636fc0df957128f9) (ReplayFast.packedGroup 6 0x28bc5458001082601140398007018a109200cc61100dd0036002800b0012292a005c00500160034094804d00bd002e008812900160ca4040822300ca29140128a96801b00440058289080e04a408a800d01024004111806507c50036008800b0512101c14181150282003400c808f1d2222c41ca8d9d037a0fb4014c0291dde406c0258f1e8033002c00c400d806e002c00680198ebe2982006c0110512101c08a808f0d6a08647ac8a5914aa2984174808a801748dc002c00508260062002c03d00720044019800b080e0014016800d096a015c790901f00623bc41ca81932d421fe43e280352042076c1e8816b01b6367c7ec8049005e01640414035872a064c6978289008e08641bf8387006a071c0354047851219cc778901f2d421fdc41480471a5e08e40bc91fd0172035c3d4912e80af00e41bc84b5007a00cc0058407005a34bc1ca83a90366076c38d834e801b101c0068057080e05a40ed81b507290036203901f00623bc43398f2100ae0864710806302c21fc43fb90d71052011c1ca819300b60b140ab800d03fd016e81081db296e110ca2c8e9280af08e405e845b03fe0b140ed403d8072002c203802d1a5e162416140398016101c01680110066001477886731a6234b4807857d007a00e4308822b043638847ad806700ae01740468809104e02943f890d7008e1c148fe82e905ce018428c8f21113e00a402d40a582c23bc2046c0390262002c203802d002200cc0028ef1201e00f42be90a3215a05fc1b880c92045018617482e70a3219d444f87f1272e06fa01cc00b080e00b40088033000a3bc4807803d0ce634c4696901f011a01a4030803904323d6c33a87f10fee435c4028829008e1c148fe82e905ce14643e8889f00b601cc01480e51b863c8202dcd9f0fce16c4899816d1e42065cbac4005844a09a4002808c806b08e414c81f30e3500ce005802d080e3e92016c6390b9e00b2008c14b03fa10c47d7400b802200cc0054003806a000a004c00900b6000a038c00900e2000a051c0a500050086228802081430b4c010407980f2000a04fc8bd00050276c3980028137105c0104099879a000a04ad93f0005024e655800281230d44001408daa260082045c43f004102261c4800280ef5c740014075aeca000a037c34b004101b6197802080d71b540014069881e0082033c0af0041018e059802080c30ffc010405d8802008202bc40d00410156294802080a714940104051858e000a027c2cb0005012615f8002808f002418d403b8822008201cc40b004100c61038020805b0024653402b865a000a013c3310005009619a800280370d4c001400b8042000400d80110016009c44e8fab050a00940158255005a17f47d8402b843e0252012c0210002006c0088027113a0a14308800b1f560cf41cb802b04aa04dc01280948057152c2fe812f02822632013c02100060024000801b0022002c2328031202638a4207902502a60a1411388a7115200948cc8839004e22e40168a9516d600acc678c1a8063004404d8021001200e40088001072e002c01d80470472006c639813f028201241ea804f048a00c2027c04304e25aac10f846280930084004800300020e540a08329007200441cb800b0076011c11c801b10a2064c05f8c71025604246a58883127a1fdc414804905760d4c417883722fa466445c8cbf307632ea024c00900160e5c0ea8321063609c423140478042002400d839508ca032c0d481bb017e0154aa18ad3216e084c01b403b80420004005801b002200ac01d80bf05aa2b4caa1403b80060084000801b002231cc4288395072e002c1ea81c7037a550c11c8349007619ec01280471c2e103c7ff4047800204fc3d49656807747fc181827f019a0504bda403980060e541cb800b002218441428227043600940138595005a00ac0be8039065a011c03181b30076034471b40478f561ec40a08ee6807700240018571065a064c0ad87fb1092171c01d8c1b14d20b2c1e6403b8006002444d8be6807300240018b6b148e0fec593402d8042000c004803916d6291c5b988b909f221e443b8b27107200ec1a982bb059600b45b840398042000c0048217153632fc45c83a110ee308441c803906a600ee194809a8073000c00482bb0596330c016c1a125e1009e01080090006000423281bf113e229c454917d233220e445c8a9516d6633c60d802b197e0cd415080372011009601080090006000400884650caa114c17581bf1b7e229c4549199107222e460d8a95319e2daa008c011005a0094015803a804b00840048011004a00b4055800b072e009c02a84eb007600e4062860117cd00ee16a8256807300241cb8001002234140058025004e015483580b9067a02f44a981450266006c01b83a70fda078414a82a7053a559c0cd81d72b2e094c063402d804a02e4008833d017a254c055800b000202fc039802d1a0a0b6c38980210012000c1698a9516d6306c21b8cbe805b06841cb8d052a410096010801103fa08147d740118042000c00480ab001600041cb8465002206840a580bd017e089410c8073072a024c0d9908105a603ac5068a0f152a2dac3e887d70fb602dc8be883511521c3c22a8cbe8023052c0048025025200440328be680230084004800305760ca41a98011106d0096001802100020d04055800b008e))) (q (ReplayFast.packedGroup 5 0xc0058007183a2c8c0448c188017000c0028017001a007443888a310ee20e4435917d0c72046c00380190652006c02781410042002cc3581bf004a007c00082891246387c6ce8069010a4032012c00717e5007e00180110826007c00684f900a618e4005841d0b620084111811b023a010405f400b80060084111800d023600640a0801d10ee20e419480910c7201e400b886d0b96213c43580530a5e19540128001056a007c209906508c60e9c00280110a3e0f9c07f87950c6e1b24114861100161fb401d930f044e33ac1718eda804b001c01340218006046c00680190282007443b87db000e02acb3480210caa0094013c1e900250096002800d003a21b442780530c720e5c04d84628043000c008800d003a21dc41c811b00320ca400d80ab014204840398133009e005c31c886b22fa13e4029800730d610742d88021000202fc5f94021800e101c1448eae8033000c0a28081018a088c05583c4802f001400680530c7200dc03f400d80220014006811f006e0d341ab800700be0c9408a840705120f8c695400d801a2ac40018115000e014403d8661074a006a006c00d0006001c5f4809d17c900360018011022a046c0038713059e0e94006801b0cc201cc03e804503420004685839307c63f52006c011023604a43898283001a0064000801f0826005c0d088c9010e12a412e80968033004408a8007080e0a241f19001011e06f40e580290a2500360088003022a001c022800105120f8c8008d9d0282048449181331d5d002e00180552555001e0028115000e0c8c17f40078016000c0898871114604540068329013e001c569400d8006053c002400b800a00348f4800b003200245914019800a003408a8018801700140068115001600661918005022a0d5c00c400b80060044010804f0016003408a899f0102088c05580bd01720dcc06280e70fa21f5c429883500da006c60a802b0002114c226817680430014005800d23d2008460c400b804e002a010c005001a47a450481150646006601f82af03ce0f7c2038cfa801b0d1400283290016003460c86df0c3e2c8c00c8c14801b001400183290016267c08a804f003620d445180e08017000c0028049003620d44518009000f001436f931f071e001a001c0050016003408a8003148a008454b86df23d2101c54481412b19008653282fd11b620e475f80748007002c0948053053621c445180070006292a003c005022a0382001c011000a002c0068053053621dc41c886b22fa04540108003149201dc1cd92191446290c03f80010282104c0038044804300440028053053621dc3ed886b10a6045404a83770042) (q (ReplayFast.packedGroup 3 0x14003800b00020024021814e8013002c75f8011000e002c00080a30086006c41a87d7001d000600282a3022a002c308801700023afc0068013003a085c00a88708003000c00881150012001c04f801b106a1984451807302a606fc2d883e3017e000200bc00500220ca41b7808104420a32006c0030016001c0248b888013000c005800d002e002404e875701263062004c005002e002c00380091839005e00280030022003408a800b000e014c0388017009e027404c89a50045005e002807100162e12006c00500060454003800b05460d5c3088009001a007407a88710652228c04f81bf009e2c9410b8c1e801b) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39384 : (runProg 6 (evenMask 217) (s39384,get4 s39384 0) p39384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h78 h79 h80 h87 h90 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s39384 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7805,(R u1 Z4 1)⟩,⟨Z1101,Z4688,Z1101,Z1101⟩,⟨Z1950,(R (R Z5667 u96 96) u112 112),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z161,Z3774,Z161,Z161⟩,⟨Z1306,(R (R Z5031 u76 76) u112 112),Z1306,Z1306⟩,⟨Z2063,Z5806,Z2063,Z2063⟩,⟨(R Z2836 u87 87),(R (R Z7136 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z463,Z4280,Z463,Z463⟩,⟨(R Z1513 u77 77),Z5484,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u107 Z2270 107),(R Z6482 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3009 43),(R Z7489 u24 24),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z970,(R (R Z4457 u26 26) u90 90),Z970,Z970⟩,⟨Z1775,(R (R (R Z5593 u26 26) u90 90) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2550 113),(R Z6822 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3183,(R Z7654 u24 24),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R Z7841 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1131,Z4732,Z1131,Z1131⟩,⟨Z1975,Z5707,Z1975,Z1975⟩,⟨Z2754,(R (R Z7026 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,(R (R Z5330 u87 87) u96 96),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5842,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z7190 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z579,Z4364,Z579,Z579⟩,⟨Z1554,(R Z5524 u87 87),Z1554,Z1554⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z6606,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨Z3052,(R (R Z7556 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z1003,(R Z4496 u112 112),Z1003,Z1003⟩,⟨(R u107 Z1830 107),(R (R (R Z5609 u26 26) u90 90) u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),Z6875,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3237,(R Z7674 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,(R (R Z4971 u76 76) u87 87),Z1161,Z1161⟩,⟨Z2018,(R Z5745 u112 112),Z2018,Z2018⟩,⟨Z2777,Z7077,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z293 78),Z3864,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1420,Z5372,Z1420,Z1420⟩,⟨(R Z2204 u110 110),Z5871,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2930 113),Z7414,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4412 u87 87),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1611,(R (R Z5548 u87 87) u96 96),Z1611,Z1611⟩,⟨(R u49 Z2491 49),Z6713,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3101 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1029,(R Z4556 u96 96),Z1029,Z1029⟩,⟨Z1869,(R (R Z5626 u26 26) u90 90),Z1869,Z1869⟩,⟨Z2649,(R Z6934 u24 24),Z2649,Z2649⟩,⟨Z3337,(R (R Z7729 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R (R Z4990 u26 26) u76 76) u90 90),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R Z2047 u111 111),(R (R Z5779 u96 96) u112 112),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2802,(R Z7107 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R Z4069 u26 26) u76 76) u90 90),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1471,(R Z5423 u87 87),Z1471,Z1471⟩,⟨(R u107 Z2234 107),Z6198,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,Z7456,Z2975,Z2975⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4433 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5572 u87 87) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z6744,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 Z3141 109),(R (R Z7626 u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1056,Z4600,Z1056,Z1056⟩,⟨Z1887,(R (R Z5642 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2670,Z6962,Z2670,Z2670⟩,⟨Z3418,(R (R Z7768 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R (R Z7816 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1105,(R Z4698 u112 112),Z1105,Z1105⟩,⟨Z1959,Z5674,Z1959,Z1959⟩,⟨(R u113 Z2720 113),Z6996,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3799,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1371,(R (R Z5037 u76 76) u112 112),Z1371,Z1371⟩,⟨(R u8 Z2067 8),(R Z5810 u112 112),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2840,(R (R Z7151 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z492 78),Z4312,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1518 u77 77),(R (R (R (R Z5511 u26 26) u87 87) u90 90) u96 96),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u45 Z2299 45),Z6534,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),(R Z7503 u24 24),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4462 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1781,(R (R Z5597 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R Z6826 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3193,(R Z7658 u24 24),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R (R Z7848 u64 64) u128 128),Z35⟩,⟨Z1136,(R (R Z4942 u76 76) u96 96),Z1136,Z1136⟩,⟨Z1982,(R Z5715 u96 96),Z1982,Z1982⟩,⟨Z2762,(R (R Z7030 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z244 u77 77),Z3832,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1401,(R (R Z5343 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5846 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2882,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4371 u26 26) u87 87) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,(R Z5531 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z6654,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3075 u64 64),Z7561,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1016,(R Z4516 u96 96),Z1016,Z1016⟩,⟨Z1849,(R (R (R Z5613 u26 26) u90 90) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3255,(R Z7679 u24 24),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1165,(R (R Z4978 u76 76) u87 87),Z1165,Z1165⟩,⟨Z2023,Z5752,Z2023,Z2023⟩,⟨Z2781,Z7087,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z304 8),Z3874,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1431,(R Z5379 u96 96),Z1431,Z1431⟩,⟨(R u43 Z2214 43),Z6014,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,Z7419,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4421 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1626,(R Z5553 u87 87),Z1626,Z1626⟩,⟨(R u113 Z2506 113),(R Z6719 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3105,Z7599,Z3105,Z3105⟩⟩,⟨⟨Z1033,(R (R Z4570 u96 96) u112 112),Z1033,Z1033⟩,⟨Z1875,(R (R Z5630 u26 26) u90 90),Z1875,Z1875⟩,⟨Z2653,Z6941,Z2653,Z2653⟩,⟨Z3375,(R (R Z7747 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1275 u26 26),(R Z5000 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2051,(R Z5784 u96 96),Z2051,Z2051⟩,⟨Z2808,(R Z7111 u24 24),Z2808,Z2808⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4076 u76 76),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1475,(R (R Z5434 u26 26) u90 90),Z1475,Z1475⟩,⟨(R (R u107 Z2241 107) u111 111),Z6334,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2986,(R (R Z7467 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4440 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1744,(R (R Z5578 u87 87) u112 112),Z1744,Z1744⟩,⟨Z2522,Z6790,Z2522,Z2522⟩,⟨(R u109 Z3150 109),(R (R Z7632 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1065,Z4616,Z1065,Z1065⟩,⟨(R u45 Z1892 45),(R (R (R Z5646 u26 26) u90 90) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,Z6967,Z2674,Z2674⟩,⟨Z3434,Z7782,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7825,(R u65 Z22 65)⟩,⟨Z1115,(R Z4704 u112 112),Z1115,Z1115⟩,⟨Z1964,Z5684,Z1964,Z1964⟩,⟨Z2734,(R (R Z7008 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3813,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1383,(R (R Z5047 u76 76) u112 112),Z1383,Z1383⟩,⟨Z2076,(R Z5828 u112 112),Z2076,Z2076⟩,⟨Z2852,Z7160,Z2852,Z2852⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4319 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1528,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1528,Z1528⟩,⟨(R u45 Z2306 45),Z6574,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),(R Z7508 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4470,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1792 43),(R (R Z5601 u26 26) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2558 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7663 u24 24),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R (R (R Z4953 u26 26) u76 76) u90 90),Z1142,Z1142⟩,⟨(R Z1991 u110 110),Z5722,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2769,(R (R Z7036 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z259 8),Z3849,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1408,(R (R (R Z5347 u26 26) u90 90) u112 112),Z1408,Z1408⟩,⟨Z2177,(R Z5855 u112 112),Z2177,Z2177⟩,⟨Z2889,(R (R Z7282 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R Z4380 u87 87),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨Z1577,(R (R Z5537 u87 87) u112 112),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6671 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3082,(R Z7568 u24 24),Z3082,Z3082⟩⟩,⟨⟨Z1020,Z4532,Z1020,Z1020⟩,⟨Z1857,(R (R Z5618 u26 26) u90 90),Z1857,Z1857⟩,⟨Z2628,Z6888,Z2628,Z2628⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R (R Z7686 u24 24) u64 64) u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z4982 u26 26) u76 76) u90 90),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2029,(R (R Z5763 u96 96) u112 112),Z2029,Z2029⟩,⟨Z2785,Z7092,Z2785,Z2785⟩⟩,⟨⟨(R Z326 u15 15),Z3881,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),Z5393,(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u43 Z2224 43),Z6082,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2958,(R Z7428 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4425 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5561 u87 87) u112 112),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z6728,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 Z3115 45),Z7608,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1037,(R Z4580 u96 96),Z1037,Z1037⟩,⟨Z1879,(R (R Z5634 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2661,(R Z6947 u24 24),Z2661,Z2661⟩,⟨Z3392,Z7754,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨Z1292,(R (R Z5014 u76 76) u96 96),Z1292,Z1292⟩,⟨Z2055,Z5789,Z2055,Z2055⟩,⟨Z2816,(R Z7115 u24 24),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z414 1),(R Z4092 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R (R (R Z5438 u26 26) u90 90) u112 112),Z1490,Z1490⟩,⟨(R u43 Z2245 43),(R (R Z6398 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2995 u90 90),(R (R Z7478 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z936,(R (R (R Z4449 u26 26) u90 90) u112 112),Z936,Z936⟩,⟨Z1755,(R Z5584 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6803,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3163,(R Z7643 u24 24),Z3163,Z3163⟩⟩,⟨⟨Z1078,Z4636,Z1078,Z1078⟩,⟨(R u109 Z1924 109),(R (R Z5650 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2679,(R Z6973 u24 24),Z2679,Z2679⟩,⟨Z3488,Z7787,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,(R (R Z7832 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1124,Z4716,Z1124,Z1124⟩,⟨Z1969,(R Z5699 u112 112),Z1969,Z1969⟩,⟨Z2748,(R (R Z7021 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1389,(R Z5054 u76 76),Z1389,Z1389⟩,⟨(R (R Z2097 u72 72) u112 112),Z5835,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7166 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4340,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1543 u14 14),(R (R (R Z5519 u26 26) u87 87) u90 90),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 Z2312 45),Z6594,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R (R Z7538 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z993,Z4482,Z993,Z993⟩,⟨(R u107 Z1818 107),(R (R Z5605 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3232 u64 64),(R Z7670 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R (R (R (R Z4966 u26 26) u76 76) u87 87) u90 90),Z1146,Z1146⟩,⟨Z1996,(R Z5733 u112 112),Z1996,Z1996⟩,⟨Z2773,Z7069,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z281 78),Z3860,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1412,(R (R Z5351 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2197,(R Z5864 u112 112),Z2197,Z2197⟩,⟨(R u49 Z2902 49),Z7398,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4400 u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1585,(R (R Z5544 u87 87) u96 96),Z1585,Z1585⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6687 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3094,(R Z7573 u24 24),Z3094,Z3094⟩⟩,⟨⟨Z1025,Z4544,Z1025,Z1025⟩,⟨Z1863,(R (R Z5622 u26 26) u90 90),Z1863,Z1863⟩,⟨Z2645,Z6897,Z2645,Z2645⟩,⟨Z3323,(R (R Z7704 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R (R Z4986 u26 26) u76 76) u90 90) u112 112),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z2041,(R Z5770 u96 96),Z2041,Z2041⟩,⟨Z2795,Z7101,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z354 8),Z3885,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R Z5410 u112 112),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u107 Z2229 107),(R Z6122 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2970 u26 26),(R (R (R Z7433 u24 24) u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R Z4429 u26 26) u90 90) u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5566 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6735,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 Z3125 45),Z7620,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z1041,(R Z4588 u96 96),Z1041,Z1041⟩,⟨Z1883,(R (R (R Z5638 u26 26) u90 90) u112 112),Z1883,Z1883⟩,⟨Z2665,Z6956,Z2665,Z2665⟩,⟨Z3397,(R (R Z7758 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z156,Z3765,Z156,Z156⟩,⟨(R Z1301 u90 90),(R Z5023 u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2059 8),Z5795,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2827,Z7129,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R (R Z5442 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R Z6466 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2999,Z7483,Z2999,Z2999⟩⟩,⟨⟨Z958,(R (R Z4453 u26 26) u90 90),Z958,Z958⟩,⟨Z1771,(R (R Z5589 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2530 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3179 u64 64),(R Z7648 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1093,Z4648,Z1093,Z1093⟩,⟨(R u109 Z1936 109),(R Z5658 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),(R Z6977 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3495,(R (R Z7793 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R (R Z7807 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1102,Z4690,Z1102,Z1102⟩,⟨Z1953,(R Z5669 u96 96),Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z6993,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z165,Z3793,Z165,Z165⟩,⟨Z1360,(R Z5032 u76 76),Z1360,Z1360⟩,⟨(R u8 Z2064 8),(R Z5807 u112 112),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2837 u87 87),Z7139,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z474,Z4284,Z474,Z474⟩,⟨(R Z1515 u77 77),(R Z5499 u112 112),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u107 Z2271 107),(R Z6486 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3011 43),(R (R Z7500 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z971,(R (R Z4458 u26 26) u90 90),Z971,Z971⟩,⟨Z1778,(R (R Z5594 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2551 113),(R Z6823 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3184 u64 64),(R Z7655 u24 24),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R (R Z7842 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1132,(R (R Z4938 u76 76) u87 87),Z1132,Z1132⟩,⟨Z1976,(R Z5709 u96 96),Z1976,Z1976⟩,⟨Z2755,Z7027,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R (R Z5340 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5843 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2873,(R (R Z7201 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z581,Z4368,Z581,Z581⟩,⟨(R u78 Z1555 78),(R (R Z5527 u87 87) u112 112),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2330 45),(R (R Z6626 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,Z7557,Z3054,Z3054⟩⟩,⟨⟨Z1004,Z4508,Z1004,Z1004⟩,⟨Z1833,(R (R (R Z5610 u26 26) u90 90) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3248,(R Z7675 u24 24),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1162,(R (R Z4972 u76 76) u87 87),Z1162,Z1162⟩,⟨Z2020,(R Z5746 u112 112),Z2020,Z2020⟩,⟨Z2778,Z7079,Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),Z3866,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1421,(R Z5373 u96 96),Z1421,Z1421⟩,⟨(R Z2206 u110 110),Z5872,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2934 113),Z7415,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4414 u87 87),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u79 Z1614 79),(R (R Z5549 u87 87) u96 96),(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u49 Z2495 49),Z6716,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3102,Z7589,Z3102,Z3102⟩⟩,⟨⟨Z1030,(R Z4560 u96 96),Z1030,Z1030⟩,⟨Z1870,(R (R (R Z5627 u26 26) u90 90) u112 112),Z1870,Z1870⟩,⟨Z2650,Z6937,Z2650,Z2650⟩,⟨Z3339,(R (R Z7731 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z4993 u76 76),Z1254,Z1254⟩,⟨(R Z2048 u111 111),(R (R Z5780 u96 96) u112 112),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2804,(R Z7108 u24 24),Z2804,Z2804⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R Z4070 u26 26) u76 76) u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1472,(R (R Z5431 u26 26) u90 90),Z1472,Z1472⟩,⟨(R u107 Z2238 107),Z6218,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,Z7457,Z2978,Z2978⟩⟩,⟨⟨Z921,(R (R Z4435 u26 26) u90 90),Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5573 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z6745,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 Z3143 109),Z7627,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1057,(R Z4604 u112 112),Z1057,Z1057⟩,⟨Z1888,(R (R (R Z5643 u26 26) u90 90) u112 112),Z1888,Z1888⟩,⟨Z2671,Z6963,Z2671,Z2671⟩,⟨Z3427,Z7770,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R (R Z7817 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1112,(R Z4700 u112 112),Z1112,Z1112⟩,⟨Z1960,Z5677,Z1960,Z1960⟩,⟨(R u113 Z2725 113),Z6997,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3800,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1375,(R Z5041 u76 76),Z1375,Z1375⟩,⟨(R u8 Z2068 8),Z5812,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2841,(R (R Z7157 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z503 78),(R Z4316 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1519,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1519,Z1519⟩,⟨(R u45 Z2300 45),Z6546,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3019 43),(R Z7504 u24 24),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4464 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1782,(R (R (R Z5598 u26 26) u90 90) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3202,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3604,(R (R Z7850 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1137,(R (R Z4947 u76 76) u112 112),Z1137,Z1137⟩,⟨Z1985,(R Z5716 u96 96),Z1985,Z1985⟩,⟨Z2763,Z7031,Z2763,Z2763⟩⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨Z1403,(R (R Z5344 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2155,Z5848,Z2155,Z2155⟩,⟨Z2885,(R (R Z7264 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1573,(R (R Z5532 u87 87) u96 96),Z1573,Z1573⟩,⟨(R u45 Z2335 45),Z6662,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3077 u64 64),(R (R Z7563 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1017,Z4518,Z1017,Z1017⟩,⟨Z1850,(R (R (R Z5614 u26 26) u90 90) u96 96),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z7681 u24 24) u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1166,(R (R (R Z4979 u26 26) u76 76) u90 90),Z1166,Z1166⟩,⟨Z2025,(R Z5753 u96 96),Z2025,Z2025⟩,⟨Z2782,Z7089,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z306 8),Z3875,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1432,(R Z5380 u96 96),Z1432,Z1432⟩,⟨(R u43 Z2221 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2947,(R (R Z7422 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4422 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5554 u87 87) u112 112),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2507 113),Z6724,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3108 45),Z7600,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1034,(R (R Z4572 u96 96) u112 112),Z1034,Z1034⟩,⟨Z1876,(R (R Z5631 u26 26) u90 90),Z1876,Z1876⟩,⟨Z2654,Z6942,Z2654,Z2654⟩,⟨Z3378,Z7748,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1276 u26 26),(R (R Z5002 u76 76) u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2052,(R Z5786 u96 96),Z2052,Z2052⟩,⟨Z2809,(R Z7112 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4080 u76 76),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1477,(R (R Z5435 u26 26) u90 90),Z1477,Z1477⟩,⟨Z2242,(R (R Z6345 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2989,(R (R Z7473 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z932,(R (R Z4444 u26 26) u90 90),Z932,Z932⟩,⟨Z1745,(R (R Z5579 u87 87) u112 112),Z1745,Z1745⟩,⟨(R u49 Z2523 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 Z3151 109),(R Z7637 u24 24),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1067,Z4620,Z1067,Z1067⟩,⟨(R u45 Z1898 45),(R (R Z5647 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2675,Z6968,Z2675,Z2675⟩,⟨Z3437,Z7783,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R (R Z7826 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1119 u24 24),(R Z4706 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1965,Z5685,Z1965,Z1965⟩,⟨Z2737,Z7011,Z2737,Z2737⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1385,(R (R Z5048 u76 76) u112 112),Z1385,Z1385⟩,⟨Z2078,(R Z5829 u112 112),Z2078,Z2078⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4320 u26 26) u90 90),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1534,(R (R (R (R Z5516 u26 26) u87 87) u90 90) u112 112),Z1534,Z1534⟩,⟨(R u45 Z2309 45),Z6578,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3035 107),(R Z7509 u24 24),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z989,Z4472,Z989,Z989⟩,⟨(R u43 Z1801 43),(R (R Z5602 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2574,Z6848,Z2574,Z2574⟩,⟨(R Z3209 u110 110),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1143,(R Z4954 u76 76),Z1143,Z1143⟩,⟨(R Z1993 u110 110),Z5723,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2770,(R Z7041 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z260 8),Z3854,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1409,(R (R Z5348 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2178,(R Z5856 u112 112),Z2178,Z2178⟩,⟨(R Z2890 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4382 u87 87) u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1579,(R Z5539 u87 87),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6674,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3087,(R Z7569 u24 24),Z3087,Z3087⟩⟩,⟨⟨Z1021,(R Z4534 u112 112),Z1021,Z1021⟩,⟨Z1858,(R (R Z5619 u26 26) u90 90),Z1858,Z1858⟩,⟨Z2633,(R Z6889 u24 24),Z2633,Z2633⟩,⟨(R Z3263 u111 111),(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z87,Z3680,Z87,Z87⟩,⟨(R Z1172 u24 24),(R (R (R Z4983 u26 26) u76 76) u90 90),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2032,(R Z5764 u96 96),Z2032,Z2032⟩,⟨Z2786,(R (R Z7094 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5398 u112 112),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u43 Z2225 43),Z6086,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,(R Z7429 u24 24),Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4426 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5563 u87 87),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 Z3117 45),(R (R Z7611 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1038,(R Z4581 u96 96),Z1038,Z1038⟩,⟨Z1880,(R (R Z5635 u26 26) u90 90),Z1880,Z1880⟩,⟨Z2662,Z6951,Z2662,Z2662⟩,⟨Z3393,Z7755,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1293,(R (R (R Z5016 u76 76) u96 96) u112 112),Z1293,Z1293⟩,⟨(R u8 Z2056 8),(R Z5791 u112 112),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2818,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z417 1),(R Z4100 u76 76),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1494,(R (R Z5439 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u43 Z2246 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2996 u90 90),Z7479,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z941,(R (R (R Z4450 u26 26) u90 90) u112 112),Z941,Z941⟩,⟨Z1756,(R Z5586 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3165,(R Z7644 u24 24),Z3165,Z3165⟩⟩,⟨⟨(R Z1089 u87 87),Z4638,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1925 109),(R (R Z5651 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2680,(R Z6974 u24 24),Z2680,Z2680⟩,⟨Z3489,Z7788,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7834,(R u65 Z27 65)⟩,⟨Z1125,Z4720,Z1125,Z1125⟩,⟨Z1970,(R Z5700 u112 112),Z1970,Z1970⟩,⟨Z2749,Z7022,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1390,(R Z5056 u76 76),Z1390,Z1390⟩,⟨(R (R Z2099 u72 72) u112 112),Z5837,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2867,Z7167,Z2867,Z2867⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4344,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (R Z5520 u26 26) u87 87) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),(R (R Z6597 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3044 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z997,Z4484,Z997,Z997⟩,⟨(R u107 Z1819 107),(R (R Z5606 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3234 u64 64),(R Z7671 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,(R (R Z4967 u76 76) u87 87),Z1147,Z1147⟩,⟨Z2006,Z5736,Z2006,Z2006⟩,⟨Z2774,(R Z7070 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z282 78),Z3861,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1413,(R Z5353 u96 96),Z1413,Z1413⟩,⟨Z2201,(R Z5866 u112 112),Z2201,Z2201⟩,⟨(R u113 Z2921 113),(R Z7399 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R Z4402 u87 87) u112 112),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1587,(R (R Z5545 u87 87) u96 96),Z1587,Z1587⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6698 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3098,(R Z7574 u24 24),Z3098,Z3098⟩⟩,⟨⟨Z1026,Z4548,Z1026,Z1026⟩,⟨Z1864,(R (R Z5623 u26 26) u90 90),Z1864,Z1864⟩,⟨Z2646,Z6898,Z2646,Z2646⟩,⟨Z3325,(R (R Z7711 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R (R Z4987 u26 26) u76 76) u90 90),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R Z2043 u111 111),(R Z5772 u96 96),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2796,Z7102,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z357 8),Z3886,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1466,(R Z5411 u112 112),Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z6130,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2971 u26 26),(R (R Z7443 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R Z4430 u26 26) u90 90) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5567 u87 87) u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6736 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 Z3134 109),(R (R Z7622 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1042,Z4589,Z1042,Z1042⟩,⟨Z1884,(R (R Z5639 u26 26) u90 90),Z1884,Z1884⟩,⟨Z2666,(R (R Z6958 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3399,(R (R Z7762 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3767,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1302 u90 90),(R (R Z5024 u76 76) u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2060,(R Z5797 u112 112),Z2060,Z2060⟩,⟨Z2830,Z7131,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z446 65),(R Z4116 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1505,Z5451,Z1505,Z1505⟩,⟨(R u43 Z2250 43),(R Z6470 u24 24),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3002 43),(R (R Z7485 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z959,(R (R Z4454 u26 26) u90 90),Z959,Z959⟩,⟨Z1772,(R (R Z5590 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z6819 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3180 u64 64),(R Z7649 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1094 u87 87),(R Z4676 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1939,Z5662,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z6978 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3496,(R (R Z7795 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R (R Z7811 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1103,Z4692,Z1103,Z1103⟩,⟨Z1955,(R Z5670 u96 96),Z1955,Z1955⟩,⟨(R u113 Z2718 113),Z6994,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z177,Z3794,Z177,Z177⟩,⟨Z1362,(R Z5033 u76 76),Z1362,Z1362⟩,⟨(R u8 Z2065 8),(R Z5808 u112 112),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2838 u87 87),(R (R Z7144 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4300,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1516 u77 77),(R (R (R Z5509 u26 26) u87 87) u90 90),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u107 Z2276 107),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3015 43),(R Z7501 u24 24),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z972,(R (R Z4459 u26 26) u90 90),Z972,Z972⟩,⟨Z1779,(R (R Z5595 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R Z6824 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3189,(R Z7656 u24 24),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,(R (R Z7845 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1133,(R (R (R Z4939 u26 26) u76 76) u90 90),Z1133,Z1133⟩,⟨Z1979,(R Z5710 u96 96),Z1979,Z1979⟩,⟨Z2756,Z7028,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,(R (R Z5341 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5844 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2876,(R Z7229 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4369 u26 26) u87 87) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u78 Z1565 78),(R Z5529 u87 87),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2331 45),Z6638,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,Z7558,Z3067,Z3067⟩⟩,⟨⟨Z1005,Z4510,Z1005,Z1005⟩,⟨Z1837,(R (R (R Z5611 u26 26) u90 90) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6878,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3250,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1163,(R (R (R Z4974 u76 76) u87 87) u112 112),Z1163,Z1163⟩,⟨Z2021,Z5750,Z2021,Z2021⟩,⟨Z2779,(R (R Z7081 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1423,(R Z5376 u96 96),Z1423,Z1423⟩,⟨(R u43 Z2212 43),(R Z5982 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),Z7417,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4416 u87 87),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u79 Z1617 79),(R (R Z5550 u87 87) u96 96),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u49 Z2496 49),Z6717,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3103 u128 128),Z7591,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1031,(R Z4562 u96 96),Z1031,Z1031⟩,⟨Z1873,(R (R Z5628 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2651,Z6938,Z2651,Z2651⟩,⟨Z3357,Z7735,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1266,(R (R Z4997 u76 76) u112 112),Z1266,Z1266⟩,⟨Z2049,(R (R Z5781 u96 96) u112 112),Z2049,Z2049⟩,⟨Z2805,(R Z7109 u24 24),Z2805,Z2805⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R (R Z4071 u26 26) u76 76) u90 90),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1473,(R (R Z5432 u26 26) u90 90),Z1473,Z1473⟩,⟨(R u107 Z2239 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2983,(R (R Z7460 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z922,(R (R Z4436 u26 26) u90 90),Z922,Z922⟩,⟨Z1731,(R Z5576 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2520 113),(R Z6781 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u109 Z3145 109),(R (R Z7629 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1063,Z4608,Z1063,Z1063⟩,⟨Z1889,(R (R (R Z5644 u26 26) u90 90) u112 112),Z1889,Z1889⟩,⟨Z2672,Z6965,Z2672,Z2672⟩,⟨Z3432,(R (R Z7775 u64 64) u128 128),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z7820,(R u65 Z20 65)⟩,⟨Z1113,(R Z4702 u112 112),Z1113,Z1113⟩,⟨Z1961,Z5680,Z1961,Z1961⟩,⟨(R u113 Z2726 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3810,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1381,(R (R Z5042 u76 76) u112 112),Z1381,Z1381⟩,⟨(R u8 Z2069 8),(R Z5818 u112 112),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2843,Z7158,Z2843,Z2843⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4317 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1521,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1521,Z1521⟩,⟨(R u45 Z2301 45),Z6554,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R Z7506 u24 24),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4466 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1784,(R (R Z5599 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7661 u24 24),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R (R Z7851 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1138,(R Z4949 u76 76),Z1138,Z1138⟩,⟨Z1988,Z5719,Z1988,Z1988⟩,⟨Z2764,(R (R Z7033 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z250 8),Z3847,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1404,(R (R Z5345 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2175,Z5852,Z2175,Z2175⟩,⟨(R Z2887 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4376 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1574,(R Z5533 u87 87),Z1574,Z1574⟩,⟨(R u45 Z2337 45),(R (R Z6669 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3078 u64 64),(R (R Z7565 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1018,Z4520,Z1018,Z1018⟩,⟨Z1853,(R (R (R Z5615 u26 26) u90 90) u96 96),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6886,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7682 u24 24),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R (R (R Z4980 u26 26) u76 76) u90 90),Z1167,Z1167⟩,⟨Z2026,(R (R Z5756 u96 96) u112 112),Z2026,Z2026⟩,⟨Z2783,Z7090,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z307 8),Z3878,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1433,(R Z5381 u96 96),Z1433,Z1433⟩,⟨(R u43 Z2222 43),Z6042,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2949,(R Z7424 u24 24),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4423 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5557 u87 87),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6726,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 Z3111 45),Z7601,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1035,(R Z4576 u96 96),Z1035,Z1035⟩,⟨Z1877,(R (R Z5632 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2659,Z6943,Z2659,Z2659⟩,⟨Z3380,Z7750,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1278 u26 26),(R Z5003 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2053 8),(R Z5787 u96 96),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2810,(R Z7113 u24 24),Z2810,Z2810⟩⟩,⟨⟨Z406,(R (R Z4084 u76 76) u96 96),Z406,Z406⟩,⟨Z1487,(R (R Z5436 u26 26) u90 90),Z1487,Z1487⟩,⟨(R u43 Z2243 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2993,Z7475,Z2993,Z2993⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4446 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1748,(R (R Z5580 u87 87) u112 112),Z1748,Z1748⟩,⟨(R u49 Z2524 49),Z6793,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3153,(R Z7639 u24 24),Z3153,Z3153⟩⟩,⟨⟨Z1076,Z4624,Z1076,Z1076⟩,⟨(R u45 Z1904 45),(R (R Z5648 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2676,(R (R Z6970 u64 64) u128 128),Z2676,Z2676⟩,⟨Z3439,Z7784,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R (R Z7829 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1121 u24 24),(R Z4708 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1966,(R Z5688 u112 112),Z1966,Z1966⟩,⟨Z2742,Z7012,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1387,(R (R Z5049 u76 76) u112 112),Z1387,Z1387⟩,⟨Z2081,(R Z5830 u112 112),Z2081,Z2081⟩,⟨(R (R Z2864 u24 24) u64 64),Z7163,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4324,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (R Z5517 u26 26) u87 87) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2310 45),Z6582,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z991,(R Z4476 u96 96),Z991,Z991⟩,⟨Z1807,(R (R (R Z5603 u26 26) u90 90) u112 112),Z1807,Z1807⟩,⟨(R u49 Z2576 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7667 u24 24),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1144,(R (R Z4961 u76 76) u112 112),Z1144,Z1144⟩,⟨(R Z1994 u110 110),(R Z5727 u112 112),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2771,Z7050,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z263 8),Z3858,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1410,(R (R Z5349 u26 26) u90 90),Z1410,Z1410⟩,⟨Z2195,Z5859,Z2195,Z2195⟩,⟨(R Z2891 u128 128),(R (R Z7289 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4384 u87 87) u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1581,(R Z5540 u87 87),Z1581,Z1581⟩,⟨(R Z2456 u64 64),(R (R Z6685 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3092,(R Z7570 u24 24),Z3092,Z3092⟩⟩,⟨⟨Z1022,(R Z4536 u112 112),Z1022,Z1022⟩,⟨Z1859,(R (R (R Z5620 u26 26) u90 90) u112 112),Z1859,Z1859⟩,⟨Z2639,Z6895,Z2639,Z2639⟩,⟨Z3317,Z7691,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨(R Z1173 u24 24),(R (R (R Z4984 u26 26) u76 76) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2035,(R Z5766 u96 96),Z2035,Z2035⟩,⟨Z2787,(R Z7095 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z5403 u112 112),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u107 Z2226 107),(R (R Z6098 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2963,(R Z7430 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4427 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z5564 u87 87),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z6733,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 Z3119 45),(R (R Z7617 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1039,(R Z4583 u96 96),Z1039,Z1039⟩,⟨Z1881,(R (R Z5636 u26 26) u90 90),Z1881,Z1881⟩,⟨Z2663,Z6953,Z2663,Z2663⟩,⟨Z3394,Z7756,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3763,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1296,(R (R Z5018 u76 76) u96 96),Z1296,Z1296⟩,⟨Z2057,Z5792,Z2057,Z2057⟩,⟨Z2819,Z7118,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4102 u76 76) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1499,(R (R Z5440 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u43 Z2247 43),(R Z6458 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2997 u90 90),Z7480,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z954,(R (R (R Z4451 u26 26) u90 90) u112 112),Z954,Z954⟩,⟨Z1768,(R (R Z5587 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R Z6806 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3176,(R Z7646 u24 24),Z3176,Z3176⟩⟩,⟨⟨(R Z1090 u87 87),Z4640,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z5652 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z6975 u24 24),Z2681,Z2681⟩,⟨Z3491,(R (R Z7790 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R (R Z7836 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1127,Z4724,Z1127,Z1127⟩,⟨Z1972,(R Z5701 u112 112),Z1972,Z1972⟩,⟨Z2750,Z7023,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1391,(R (R Z5314 u26 26) u90 90),Z1391,Z1391⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5838 u112 112),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2869,(R (R Z7169 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z558 107),Z4356,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5522 u87 87) u96 96),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),(R (R Z6598 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3045 107),(R (R Z7551 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z998,Z4492,Z998,Z998⟩,⟨(R u107 Z1827 107),(R (R Z5607 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z6871,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1159,(R (R (R Z4969 u76 76) u87 87) u96 96),Z1159,Z1159⟩,⟨Z2015,Z5742,Z2015,Z2015⟩,⟨Z2775,Z7074,Z2775,Z2775⟩⟩,⟨⟨(R u78 Z290 78),Z3862,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1418,(R Z5358 u112 112),Z1418,Z1418⟩,⟨(R Z2202 u110 110),(R Z5867 u112 112),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2924 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4404 u87 87) u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1590,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1590,Z1590⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6706 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3099 u128 128),(R Z7575 u24 24),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1027,Z4550,Z1027,Z1027⟩,⟨Z1866,(R (R Z5624 u26 26) u90 90),Z1866,Z1866⟩,⟨Z2647,(R (R Z6900 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3326,(R (R Z7717 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z4988 u26 26) u76 76) u90 90),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R Z2044 u111 111),(R Z5773 u96 96),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2797,Z7103,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z360 8),(R Z3918 u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1467,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2232 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2972 u26 26),(R (R Z7452 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z906,(R (R (R Z4431 u26 26) u90 90) u96 96),Z906,Z906⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5569 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),Z6742,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 Z3137 109),Z7623,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1044,Z4592,Z1044,Z1044⟩,⟨Z1885,(R (R Z5640 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2667,(R Z6959 u24 24),Z2667,Z2667⟩,⟨Z3413,(R (R Z7765 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3769,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1304 u90 90),(R Z5026 u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2061,(R Z5802 u112 112),Z2061,Z2061⟩,⟨Z2834,Z7134,Z2834,Z2834⟩⟩,⟨⟨(R Z455 u77 77),(R Z4120 u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1507,Z5473,Z1507,Z1507⟩,⟨(R u43 Z2251 43),(R Z6474 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3005 43),(R (R Z7487 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z960,(R (R Z4455 u26 26) u90 90),Z960,Z960⟩,⟨Z1773,(R (R Z5591 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2532 49),(R Z6820 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3181 u64 64),(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1095,Z4680,Z1095,Z1095⟩,⟨Z1943,(R Z5664 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z6979 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3498,(R (R Z7796 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R (R Z7814 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1104,(R Z4696 u112 112),Z1104,Z1104⟩,⟨Z1956,(R Z5671 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z6995,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z183,Z3795,Z183,Z183⟩,⟨Z1365,(R Z5035 u76 76),Z1365,Z1365⟩,⟨Z2066,(R Z5809 u112 112),Z2066,Z2066⟩,⟨(R Z2839 u87 87),Z7147,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4308,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1517 u77 77),(R (R (R Z5510 u26 26) u87 87) u90 90),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z6530 u64 64) u128 128),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u43 Z3016 43),(R Z7502 u24 24),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z982,(R (R Z4460 u26 26) u90 90),Z982,Z982⟩,⟨Z1780,(R (R Z5596 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2553 113),(R Z6825 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3191,(R Z7657 u24 24),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R (R Z7847 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1134,(R Z4940 u76 76),Z1134,Z1134⟩,⟨Z1981,(R (R Z5712 u96 96) u112 112),Z1981,Z1981⟩,⟨Z2757,Z7029,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,(R (R (R Z5342 u26 26) u90 90) u96 96),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5845 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,(R Z7234 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1567 u90 90) u96 96),(R Z5530 u87 87),(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨(R u45 Z2332 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3073 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1009,Z4512,Z1009,Z1009⟩,⟨Z1847,(R (R (R (R Z5612 u26 26) u90 90) u96 96) u112 112),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3252,(R Z7678 u24 24),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,(R (R Z4977 u76 76) u87 87),Z1164,Z1164⟩,⟨Z2022,Z5751,Z2022,Z2022⟩,⟨Z2780,(R Z7083 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z303 8),Z3873,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1430,(R (R Z5377 u96 96) u112 112),Z1430,Z1430⟩,⟨(R u43 Z2213 43),Z5994,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,Z7418,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4420 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5551 u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2505 49),Z6718,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3104 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1032,(R Z4568 u96 96),Z1032,Z1032⟩,⟨Z1874,(R (R Z5629 u26 26) u90 90),Z1874,Z1874⟩,⟨Z2652,Z6939,Z2652,Z2652⟩,⟨Z3372,(R (R Z7740 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1273,(R Z4999 u76 76),Z1273,Z1273⟩,⟨Z2050,(R (R Z5782 u96 96) u112 112),Z2050,Z2050⟩,⟨Z2807,(R Z7110 u24 24),Z2807,Z2807⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R Z4072 u26 26) u76 76) u90 90),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1474,(R (R (R Z5433 u26 26) u90 90) u96 96),Z1474,Z1474⟩,⟨(R u107 Z2240 107),(R Z6302 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2984,Z7464,Z2984,Z2984⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4438 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1742,(R (R Z5577 u87 87) u112 112),Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z6786,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 Z3147 109),(R (R Z7631 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1064,Z4612,Z1064,Z1064⟩,⟨Z1890,(R (R (R Z5645 u26 26) u90 90) u112 112),Z1890,Z1890⟩,⟨Z2673,Z6966,Z2673,Z2673⟩,⟨Z3433,(R (R Z7781 u64 64) u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R Z7822 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1114,(R Z4703 u112 112),Z1114,Z1114⟩,⟨Z1962,(R Z5682 u112 112),Z1962,Z1962⟩,⟨Z2731,Z7005,Z2731,Z2731⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3811,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1382,(R Z5044 u76 76),Z1382,Z1382⟩,⟨Z2070,Z5819,Z2070,Z2070⟩,⟨Z2846,Z7159,Z2846,Z2846⟩⟩,⟨⟨Z512,(R (R Z4318 u26 26) u90 90),Z512,Z512⟩,⟨Z1523,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1523,Z1523⟩,⟨(R u45 Z2303 45),(R (R Z6566 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3031 107),(R Z7507 u24 24),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z986,(R (R Z4468 u26 26) u90 90),Z986,Z986⟩,⟨(R u43 Z1789 43),(R (R Z5600 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z6842,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7662 u24 24),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R (R Z7852 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1140,(R Z4951 u76 76),Z1140,Z1140⟩,⟨(R Z1990 u110 110),Z5721,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2768,(R (R Z7035 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z251 8),Z3848,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1407,(R (R Z5346 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2176,(R Z5854 u112 112),Z2176,Z2176⟩,⟨(R Z2888 u128 128),Z7280,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4378 u87 87),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1576,(R Z5536 u87 87),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6670 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3080,(R (R Z7566 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z1019,Z4524,Z1019,Z1019⟩,⟨Z1856,(R (R (R Z5616 u26 26) u90 90) u96 96),Z1856,Z1856⟩,⟨Z2626,Z6887,Z2626,Z2626⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R (R Z7684 u24 24) u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1168,(R (R (R (R Z4981 u26 26) u76 76) u90 90) u96 96),Z1168,Z1168⟩,⟨Z2028,(R Z5761 u96 96),Z2028,Z2028⟩,⟨Z2784,Z7091,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z310 8),Z3880,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1448,(R Z5385 u112 112),Z1448,Z1448⟩,⟨(R u43 Z2223 43),(R Z6054 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2952,(R Z7425 u24 24),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4424 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5559 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6727,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 Z3113 45),(R (R Z7604 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1036,(R Z4578 u96 96),Z1036,Z1036⟩,⟨Z1878,(R (R (R Z5633 u26 26) u90 90) u112 112),Z1878,Z1878⟩,⟨Z2660,(R (R Z6945 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3388,(R (R Z7753 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),(R (R Z5007 u76 76) u112 112),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,(R Z5788 u96 96),Z2054,Z2054⟩,⟨Z2815,(R Z7114 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z408 1),(R Z4088 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1488,(R (R Z5437 u26 26) u90 90),Z1488,Z1488⟩,⟨(R u43 Z2244 43),(R Z6354 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2994 u90 90),Z7476,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4448 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,(R Z5582 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z6794 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3158,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1077,(R Z4632 u112 112),Z1077,Z1077⟩,⟨(R u109 Z1918 109),(R (R Z5649 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2677,(R Z6972 u24 24),Z2677,Z2677⟩,⟨Z3447,(R (R Z7786 u64 64) u128 128),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R (R Z7831 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1122,Z4712,Z1122,Z1122⟩,⟨Z1967,(R Z5693 u112 112),Z1967,Z1967⟩,⟨Z2746,(R (R Z7015 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z199 1),Z3818,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1388,(R (R Z5050 u76 76) u112 112),Z1388,Z1388⟩,⟨Z2087,(R Z5831 u112 112),Z2087,Z2087⟩,⟨(R (R Z2865 u24 24) u64 64),Z7164,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4326,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R (R Z5518 u26 26) u87 87) u90 90),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2311 45),Z6586,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),(R (R Z7530 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z992,Z4480,Z992,Z992⟩,⟨(R u107 Z1815 107),(R (R Z5604 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2578 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3211,(R Z7668 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,(R Z4963 u76 76),Z1145,Z1145⟩,⟨(R Z1995 u110 110),Z5730,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2772,Z7068,Z2772,Z2772⟩⟩,⟨⟨(R Z272 u14 14),Z3859,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1411,(R (R Z5350 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2196,(R Z5863 u112 112),Z2196,Z2196⟩,⟨(R Z2892 u128 128),(R (R Z7291 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4388 u87 87),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1583,(R Z5541 u87 87),Z1583,Z1583⟩,⟨(R Z2457 u16 16),(R (R Z6686 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3093,(R Z7572 u24 24),Z3093,Z3093⟩⟩,⟨⟨Z1023,Z4540,Z1023,Z1023⟩,⟨Z1862,(R (R Z5621 u26 26) u90 90),Z1862,Z1862⟩,⟨Z2640,Z6896,Z2640,Z2640⟩,⟨Z3322,(R (R Z7696 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1240,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1240,Z1240⟩,⟨Z2038,(R (R Z5769 u96 96) u112 112),Z2038,Z2038⟩,⟨Z2791,Z7097,Z2791,Z2791⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3884,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5409 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u107 Z2228 107),(R Z6121 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2968 u26 26),(R Z7431 u24 24),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z883,(R (R Z4428 u26 26) u90 90),Z883,Z883⟩,⟨Z1678,(R Z5565 u87 87),Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z6734,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 Z3121 45),Z7619,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1040,(R Z4584 u96 96),Z1040,Z1040⟩,⟨Z1882,(R (R Z5637 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2664,Z6954,Z2664,Z2664⟩,⟨Z3395,Z7757,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3764,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1299,(R (R Z5020 u76 76) u96 96),Z1299,Z1299⟩,⟨(R u8 Z2058 8),Z5794,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2821,(R (R Z7127 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4104 u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1501,(R (R Z5441 u26 26) u90 90),Z1501,Z1501⟩,⟨(R u43 Z2248 43),(R Z6462 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2998 u90 90),(R (R Z7482 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z957,(R (R (R Z4452 u26 26) u90 90) u112 112),Z957,Z957⟩,⟨Z1769,(R (R (R Z5588 u26 26) u90 90) u96 96),Z1769,Z1769⟩,⟨(R u49 Z2529 49),Z6815,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3177,(R Z7647 u24 24),Z3177,Z3177⟩⟩,⟨⟨(R Z1091 u87 87),Z4644,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),Z5654,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z6976 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3493,Z7791,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,(R (R Z7839 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1128,Z4728,Z1128,Z1128⟩,⟨Z1973,Z5706,Z1973,Z1973⟩,⟨Z2752,Z7024,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1392,Z1392⟩,⟨(R (R Z2101 u72 72) u112 112),Z5839,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2870,(R (R Z7172 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z573,Z4360,Z573,Z573⟩,⟨(R u78 Z1553 78),(R Z5523 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2325 109),(R (R Z6599 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3047,Z7554,Z3047,Z3047⟩⟩,⟨⟨Z999,(R Z4494 u112 112),Z999,Z999⟩,⟨(R u107 Z1828 107),(R (R (R Z5608 u26 26) u90 90) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3236 u64 64),(R Z7673 u24 24),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1160,(R (R Z4970 u76 76) u87 87),Z1160,Z1160⟩,⟨Z2017,(R Z5744 u112 112),Z2017,Z2017⟩,⟨Z2776,Z7076,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z291 78),Z3863,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1419,Z5360,Z1419,Z1419⟩,⟨(R Z2203 u110 110),(R Z5868 u112 112),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2928 113),(R Z7411 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4408 u87 87),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u79 Z1610 79),(R (R Z5547 u87 87) u96 96),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2490 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3100 u128 128),(R (R (R Z7577 u24 24) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1028,Z4552,Z1028,Z1028⟩,⟨Z1867,(R (R Z5625 u26 26) u90 90),Z1867,Z1867⟩,⟨Z2648,Z6933,Z2648,Z2648⟩,⟨Z3328,(R (R Z7722 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z4989 u26 26) u76 76) u90 90),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨(R Z2046 u111 111),(R (R Z5774 u96 96) u112 112),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2801,Z7104,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z366 8),(R Z4064 u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1468,(R Z5420 u87 87),Z1468,Z1468⟩,⟨(R u107 Z2233 107),(R Z6186 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2973,Z7455,Z2973,Z2973⟩⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4432 u26 26) u90 90) u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5570 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6743,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 Z3139 109),Z7624,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1051,Z4596,Z1051,Z1051⟩,⟨Z1886,(R (R Z5641 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2669,Z6961,Z2669,Z2669⟩,⟨Z3417,(R (R Z7767 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3773,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1305 u90 90),(R Z5027 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2062 8),Z5804,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2835 u87 87),Z7135,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z459,(R Z4274 u96 96),Z459,Z459⟩,⟨Z1510,(R Z5483 u112 112),Z1510,Z1510⟩,⟨(R u43 Z2252 43),(R Z6478 u24 24),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3007 43),(R (R Z7488 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z962,(R (R Z4456 u26 26) u90 90),Z962,Z962⟩,⟨Z1774,(R (R Z5592 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2549 113),(R Z6821 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3182 u64 64),(R Z7653 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1100,Z4684,Z1100,Z1100⟩,⟨Z1949,(R Z5666 u96 96),Z1949,Z1949⟩,⟨(R u113 Z2712 113),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3500,(R (R Z7802 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39384 ok39384)
