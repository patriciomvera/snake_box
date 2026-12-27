import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 855777391849898026) (lf 57349)) (node (lf 1466531) (lf 6862972500923845558288) (lf 1466531) (lf 1466531)) (node (lf 67624059232307) (lf 112162400469046) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023641) (lf 9003083039456151584776) (lf 2023641) (lf 2023641))) (node (node (lf 92918464454791) (lf 3359035) (lf 7231952437086679138354) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 783709906099617816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 140200551866551) (lf 1008919574282502222) (lf 140200551866551) (lf 140200551866551)) (node (lf 1040479) (lf 1098976173398310924) (lf 1040479) (lf 1040479))) (node (node (lf 7600842271574581174410) (lf 3285391) (lf 9003083069142965534782) (lf 7600842271574581174410)) (node (lf 25841409253391) (lf 7527109338470707314718) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 1099000915631702052) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9002758786880050085908) (lf 16040911047) (lf 16040911047))) (node (node (lf 1253401) (lf 12483584058) (lf 1253401) (lf 1253401)) (node (lf 7852040213) (lf 9371864816135868874792) (lf 7852040213) (lf 7852040213)) (node (lf 1712209) (lf 6567680476157833232392) (lf 1712209) (lf 1712209)) (node (lf 1958097) (lf 7231925407792333471780) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1204363) (lf 3293453) (lf 8560145027595900534826) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 7527136352371890192400) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102816351084699) (lf 8265096210403906191418) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 1062930883167813644) (lf 6510288969) (lf 6510288969))) (node (node (lf 7379454313395251101828) (lf 3375433) (lf 8781587025672157134898) (lf 7379454313395251101828)) (node (lf 129205167055019) (lf 8265006119719660945432) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362592317) (lf 116007603634184) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 1098982770468175884) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 1071961176664260750) (lf 8265042151815214858270) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262142083443769540) (lf 1098994318964588586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638012073) (lf 7010564470111323176980) (lf 15638012073) (lf 15638012073))) (node (node (lf 972878684850667656) (lf 13691805772) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802102669491) (lf 112161729380396) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858316945) (lf 7674584199774221926408) (lf 114912858316945) (lf 114912858316945)) (node (lf 134706416615636) (lf 8707709969688055742500) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 1062947375842476080) (lf 10000343173)) (node (lf 1384489) (lf 9371864802941729341456) (lf 1384489) (lf 1384489)) (node (lf 105565801365676) (lf 112163071557696) (lf 105565801365676) (lf 105565801365676)) (node (lf 761883) (lf 801731996492808204) (lf 761883) (lf 761883))) (node (node (lf 9887652990688889487364) (lf 3490133) (lf 9002866893062316474424) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 8265096191712208519192) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630403) (lf 122606552645644) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 828740400520232974) (lf 1876069) (lf 1876069))) (node (node (lf 82814444134824463330082835) (lf 878301993096364056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959873587) (lf 94569274638376) (lf 3959873587) (lf 3959873587)) (node (lf 44535388921925) (lf 1098994319501459506) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 9002893894868871446548) (lf 1941613) (lf 1941613))) (node (node (lf 14765211796) (lf 6198790635077291409424) (lf 14765211796) (lf 14765211796)) (node (lf 9076653868811560468630) (lf 7379562416274619760686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8265082710607389065360) (lf 855758700152225800) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 66528306077753) (lf 9002776811174164250662) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 1098981670956531760) (lf 10134610055)) (node (lf 57727112224777) (lf 7600770210677578252312) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216705583) (lf 113263120072776) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056395) (lf 1098971775351734284) (lf 2056395) (lf 2056395))) (node (node (lf 113809185431691) (lf 3162467) (lf 7674728343549600366652) (lf 113809185431691)) (node (lf 129753983303844) (lf 9371702681051725103134) (lf 129753983303844) (lf 129753983303844)) (node (lf 8412670172895966150788) (lf 116009482977316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 9002866869972572291086) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295408773) (lf 1144021519011135528) (lf 14295408773) (lf 14295408773)) (node (lf 7852204083) (lf 7379562412976084877352) (lf 7852204083) (lf 7852204083)) (node (lf 61028331806735) (lf 1099005867393450088) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584176538450182190) (lf 8560054952304818077732) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6509813785) (lf 7379409277394614468624) (lf 6509813785) (lf 6509813785)) (node (lf 66524279021593) (lf 11677925422) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704470204565) (lf 7674692286165279014920) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529118) (lf 8560118003799113007142) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 548871) (lf 3293443) (lf 1098971775351783466) (lf 548871)) (node (lf 88255274378863047984037892) (lf 95667175669776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665754) (lf 1008906380142968886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 846754799297871884) (lf 1728663) (lf 1728663))) (node (node (lf 110512261111943) (lf 3350935) (lf 9002839868166017318962) (lf 110512261111943)) (node (lf 32438747504683) (lf 7822239225953552613400) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015642808479) (lf 139651802185806) (lf 105015642808479) (lf 105015642808479)) (node (lf 2089183) (lf 936849882931986444) (lf 2089183) (lf 2089183))) (node (node (lf 9346855575561) (lf 3375481) (lf 9003083079038570184784) (lf 9346855575561)) (node (lf 61026049777679) (lf 102265185058846) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135164195684672269221896) (lf 1044957720237375526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 7010528441314304147476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3825410057) (lf 12886237248) (lf 3825410057) (lf 3825410057)) (node (lf 11363716799950965997588) (lf 123156577386536) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 53331750412361) (lf 9002650693891923230728) (lf 53331750412361) (lf 53331750412361)) (node (lf 1908945) (lf 9002812838871671652388) (lf 1908945) (lf 1908945)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 8707746001783609655338) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 105562780467216) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224227824150620029082) (lf 9371954898024021098554) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973286937) (lf 90163174998028) (lf 5973286937) (lf 5973286937))) (node (node (lf 1138699) (lf 3391821) (lf 9003074055346641010738) (lf 1138699)) (node (lf 8633913990596238000266) (lf 7600959361861928157208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 35738222010417) (lf 950352988990685192) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 1044949469739221004) (lf 1876163) (lf 1876163))) (node (node (lf 5435957257) (lf 3539327) (lf 5435957257) (lf 5435957257)) (node (lf 26941189365777) (lf 7600977379558972555294) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262142083443769480) (lf 122608297689136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 6936804515414115024916) (lf 7315742763) (lf 7315742763))) (node (node (lf 1302683) (lf 14228676692) (lf 1302683) (lf 1302683)) (node (lf 101717107859607) (lf 11543707692) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573265) (lf 747672308155727880) (lf 123709085573265) (lf 123709085573265)) (node (lf 134706416615636) (lf 9002866882067200196644) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 855785088431358000) (lf 13221666949)) (node (lf 57727112241189) (lf 1008885489422041104) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244511) (lf 9371873836529263165504) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 1044926379994693644) (lf 1007643) (lf 1007643))) (node (node (lf 9887797121270128132100) (lf 3473751) (lf 8781532985775163473976) (lf 9887797121270128132100)) (node (lf 33538393350157) (lf 9371954879332323426328) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681079912863791333380) (lf 14965669900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1062927584633159694) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 10939990040) (lf 12013723795) (lf 12013723795)) (node (lf 92487031319406406267060242) (lf 7527055300772736909352) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 59928551661581) (lf 1044957721445335096) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 9003074038853966594068) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14765490324) (lf 7379382255796850196496) (lf 14765490324) (lf 14765490324)) (node (lf 3825655833) (lf 105564793733166) (lf 3825655833) (lf 3825655833)) (node (lf 1728707) (lf 1098953083654111240) (lf 1728707) (lf 1728707)) (node (lf 113643491687329514818043960) (lf 882796790993518630) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 1044942872669356080) (lf 13356032135)) (node (lf 57728185999369) (lf 86871619387416) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216672799) (lf 9371954905720602493000) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 104457765781516) (lf 1810525) (lf 1810525))) (node (node (lf 96217938927759) (lf 3342691) (lf 8560226102284798001212) (lf 96217938927759)) (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 13490512007) (lf 950360687451242532) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 6272631656766815633428) (lf 15369543845) (lf 15369543845))) (node (node (lf 1677910023) (lf 13087637548) (lf 1677910023) (lf 1677910023)) (node (lf 3422855189) (lf 864783495485456424) (lf 3422855189) (lf 3422855189)) (node (lf 100949364644900102929465358) (lf 738665108095467528) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 828752495148138532) (lf 17114718439) (lf 17114718439))) (node (node (lf 4362280977) (lf 86871082516496) (lf 4362280977) (lf 4362280977)) (node (lf 106115288604825) (lf 7822257256844736544822) (lf 106115288604825) (lf 106115288604825)) (node (lf 9002984002601856041108) (lf 7231979435594699227144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816751) (lf 9002857875967457067046) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8560090984400371990570) (lf 1138821)) (node (lf 774711505958748292) (lf 100065222246416) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 138001528627387) (lf 139650191573046) (lf 138001528627387) (lf 138001528627387)) (node (lf 1630359) (lf 738671705165299724) (lf 1630359) (lf 1630359))) (node (node (lf 92919001325701) (lf 3506497) (lf 8560136024794692288562) (lf 92919001325701)) (node (lf 90068884532267570048622626) (lf 9371765728147973521432) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7084410014100092207262) (lf 14228062292) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101272273) (lf 1098979471933243404) (lf 15101272273) (lf 15101272273))) (node (node (lf 1140973577) (lf 3473785) (lf 1140973577) (lf 1140973577)) (node (lf 105015105904783) (lf 7600923336363444011038) (lf 105015105904783) (lf 105015105904783)) (node (lf 110514274869385) (lf 950360687853895722) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004648) (lf 801722100888240148) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 101715094446217) (lf 109964249989192) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307680295) (lf 95669054717996) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535388905489) (lf 6567707497755597504520) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 7674674287159932289060) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 9003056036550084984874) (lf 2483101701)) (node (lf 100617059360903) (lf 8265042144118633463824) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548349) (lf 7600959383852160712768) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 855774093314916364) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403045515) (lf 3440975) (lf 8560136028093227171896) (lf 10403045515)) (node (lf 33538393350187) (lf 109961363914776) (lf 33538393350187) (lf 33538393350187)) (node (lf 11806208975238779568176) (lf 950367282642059272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1071984262045827084) (lf 1892547) (lf 1892547))) (node (node (lf 9731948680) (lf 1008913528579162128) (lf 9731948680) (lf 9731948680)) (node (lf 35737416572945) (lf 116558836432926) (lf 35737416572945) (lf 35737416572945)) (node (lf 13893214411) (lf 950360688390766642) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 8707691946493453205524) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671579283) (lf 15033172035) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322675) (lf 7379517380278345973806) (lf 135802505322675) (lf 135802505322675)) (node (lf 114912724066449) (lf 9002758780282980319240) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 9002947946860493013028) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 1062950674377408560) (lf 1006706695)) (node (lf 31338833174537) (lf 1143993478646005776) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956087) (lf 123158187999296) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 93461709930508) (lf 1810635) (lf 1810635))) (node (node (lf 43432789811215) (lf 3318163) (lf 9002947957855609290808) (lf 43432789811215)) (node (lf 59927477723173) (lf 6420223629252828135454) (lf 59927477723173) (lf 59927477723173)) (node (lf 125907840344261) (lf 134154579509260) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 7231952417295469838350) (lf 7852564549) (lf 7852564549))) (node (node (lf 5704458261) (lf 954870333990141982) (lf 5704458261) (lf 5704458261)) (node (lf 837769598262853778) (lf 6863008542915004121128) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 130306960629957) (lf 1099000916973879352) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 7674593222366639472676) (lf 15906676941) (lf 15906676941))) (node (node (lf 105014031999119) (lf 83572547584016) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524279136281) (lf 109962840309806) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 7010591485112017682440) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833403) (lf 1098969576328527910) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40133852274697) (lf 3391797) (lf 1062963868517138480) (lf 40133852274697)) (node (lf 101716168335497) (lf 7527028270378879615000) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691405471) (lf 113263388508236) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 129749620228108) (lf 15101305045) (lf 15101305045))) (node (node (lf 113810124955787) (lf 3309929) (lf 8781713131959281877052) (lf 113810124955787)) (node (lf 61026184060971) (lf 95668115193886) (lf 61026184060971) (lf 61026184060971)) (node (lf 8486430125394151096454) (lf 1004417077119418404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 6936714443421567451156) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671562903) (lf 13087653934) (lf 10671562903) (lf 10671562903)) (node (lf 4094107669) (lf 8265042157312772997160) (lf 4094107669) (lf 4094107669)) (node (lf 131405532717255) (lf 846751500762972168) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114718383) (lf 936838887815643172) (lf 17114718383) (lf 17114718383))) (node (node (lf 1297071879068254224) (lf 7084306408210998558736) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 101717040758936) (lf 8265006136212335362102) (lf 101717040758936) (lf 101717040758936)) (node (lf 974937) (lf 7674728314962298044424) (lf 974937) (lf 974937)) (node (lf 9408965512754617893054) (lf 8781587019075087368230) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8560118005998136262698) (lf 1138823)) (node (lf 1026915284114751620) (lf 837748703581650960) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288981) (lf 828743699054886924) (lf 6510288981) (lf 6510288981))) (node (node (lf 110512261177481) (lf 3195205) (lf 9002866889763781591090) (lf 110512261177481)) (node (lf 96218878664843) (lf 102264782405656) (lf 96218878664843) (lf 96218878664843)) (node (lf 9371810785588483047582) (lf 1144037459111116896) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 827459) (lf 1062952873400696844) (lf 827459) (lf 827459))) (node (node (lf 44533509398543) (lf 3219847) (lf 44533509398543) (lf 44533509398543)) (node (lf 131404458746023) (lf 105563719991326) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502109321) (lf 950373881993625642) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 1062930883168043028) (lf 15638257865) (lf 15638257865))) (node (node (lf 828746454143238280) (lf 927853686511222860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407757334) (lf 7527172396562072010796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396644407632502259728) (lf 6125057697579801018376) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846315699) (lf 9002839860469435924516) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 846774590507466800) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 7600977371862391160848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115557187757) (lf 9371846814931498893376) (lf 106115557187757) (lf 106115557187757)) (node (lf 1008925627771322520) (lf 1062939679260966924) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 13624500363) (lf 3293521) (lf 7674701319752812838968) (lf 13624500363)) (node (lf 24741897609229) (lf 918817894920978456) (lf 24741897609229) (lf 24741897609229)) (node (lf 12953559225) (lf 1044957718224109576) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 6789149494732342476814) (lf 1925283) (lf 1925283))) (node (node (lf 114358941237384) (lf 13087408144) (lf 114358941237384) (lf 114358941237384)) (node (lf 11215908654132681342992) (lf 10604183582) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893197963) (lf 1044951123972915250) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 9002857866071852417044) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627467) (lf 1597560) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 8264979110216524578862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206729) (lf 8707628889501600137224) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 765703199339659302) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 882808885621522480) (lf 9597689991)) (node (lf 26940786647049) (lf 6862900447727854010392) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638576148527) (lf 8265060189303468556360) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 855777391849848844) (lf 1826971) (lf 1826971))) (node (node (lf 81604190059559036492267526) (lf 3473761) (lf 9003074058645175894072) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 7822176178857304195102) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670172896167502018) (lf 1062965520469164052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 9002839848374808018958) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295408787) (lf 13087522846) (lf 14295408787) (lf 14295408787)) (node (lf 8929061901273685835922) (lf 100066832859176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1062970472298815690) (lf 1044957721847988286) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1067481769849749676) (lf 6789167521225479897124) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 999903581552427150) (lf 6420178585559972954128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 3825541145) (lf 116559910174766) (lf 3825541145) (lf 3825541145)) (node (lf 102762974708232082422267924) (lf 8707691939896383438856) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846315707) (lf 8781451911086266007590) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 1099008059235991600) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200686117039) (lf 9371954907919625748556) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810645) (lf 936846584397053964) (lf 1810645) (lf 1810645))) (node (node (lf 113811198828687) (lf 3309933) (lf 8707746012778725933118) (lf 113811198828687)) (node (lf 34637904994319) (lf 8264961087021922041886) (lf 34637904994319) (lf 34637904994319)) (node (lf 40136939708425) (lf 1062972118612672548) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 8560027921910960783380) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159251) (lf 900827140340645946) (lf 12282159251) (lf 12282159251)) (node (lf 7852204053) (lf 7822338313941447966760) (lf 7852204053) (lf 7852204053)) (node (lf 8191291231262545068174) (lf 1098953083653816328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958125) (lf 1098968476816900132) (lf 1958125) (lf 1958125))) (node (node (lf 417827) (lf 9371702673355143708688) (lf 417827) (lf 417827)) (node (lf 34638710399027) (lf 8265042165009354391606) (lf 34638710399027) (lf 34638710399027)) (node (lf 103367511432038938879508502) (lf 8781587002582412951560) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1843393) (lf 9003083055948826001446) (lf 1843393) (lf 1843393)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 882798990016774186) (lf 90117)) (node (lf 1351717) (lf 7084333429808762830864) (lf 1351717) (lf 1351717)) (node (lf 34638576115755) (lf 8265069186607118663734) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 78068546912268) (lf 1777815) (lf 1777815))) (node (node (lf 110510650499207) (lf 3391803) (lf 7674674294856513683506) (lf 110510650499207)) (node (lf 1044936279962468488) (lf 95667712540696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 105015911243935) (lf 123159127523406) (lf 105015911243935) (lf 105015911243935)) (node (lf 778271) (lf 846777889042399244) (lf 778271) (lf 778271))) (node (node (lf 7600842271574581174406) (lf 3342703) (lf 9002947964452679057476) (lf 7600842271574581174406)) (node (lf 61026049810471) (lf 7822257243650597011486) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745221) (lf 950352991003951142) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 765693303735009300) (lf 16040911015) (lf 16040911015))) (node (node (lf 1677893641) (lf 13087752250) (lf 1677893641) (lf 1677893641)) (node (lf 11363716799950966112276) (lf 8265069178910537269288) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 44535523156041) (lf 6936615357632695353352) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941737) (lf 7674647265562168016932) (lf 1941737) (lf 1941737)))) (node (node (node (lf 1335435) (lf 3326221) (lf 8707718980185845383210) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7600923328666862616592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138001260109995) (lf 116560715481146) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120967257) (lf 1098959680723648524) (lf 8120967257) (lf 8120967257))) (node (node (lf 7379454317793297612932) (lf 3408201) (lf 9002947954557074407474) (lf 7379454317793297612932)) (node (lf 6862972516324592599178) (lf 864774699392434200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738356228145) (lf 950349690455752712) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 1044942872669356044) (lf 1892581) (lf 1892581))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 1071961176664227982) (lf 900806794946347038) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7969930299079227113608) (lf 122607492284464) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 7674647256766074994708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 972878684850651272) (lf 13825761358) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015777091751) (lf 113261241024556) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 8560027915313891016712) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443654372) (lf 8781496945983028166692) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 1071954575231434800) (lf 11074084997)) (node (lf 26940786663461) (lf 927820696129224720) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 9371864829330008408128) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 828753594659684364) (lf 1007699) (lf 1007699))) (node (node (lf 9887797105876965343236) (lf 3539285) (lf 7674728341350577111096) (lf 9887797105876965343236)) (node (lf 33538393350181) (lf 116558433779736) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 116009885581324) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 846754799298150414) (lf 7315726437) (lf 7315726437))) (node (node (lf 10134659219) (lf 918841536568459288) (lf 10134659219) (lf 10134659219)) (node (lf 7717969971) (lf 6715398561528040243240) (lf 7717969971) (lf 7717969971)) (node (lf 59928820162629) (lf 1098976173398679602) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564993069) (lf 8560226080294565445652) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 120958896783508) (lf 6715299469142098378768) (lf 120958896783508) (lf 120958896783508)) (node (lf 1515577) (lf 7527136368864564609070) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 936823494652854280) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 801731996492890150) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 1044939574134423600) (lf 11208351879)) (node (lf 31339370061833) (lf 7822131139562495524888) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216705567) (lf 8265096218100487585864) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 97859890708492) (lf 1663131) (lf 1663131))) (node (node (lf 87420906365063) (lf 3195235) (lf 8560172059089269456956) (lf 87420906365063)) (node (lf 129754989961386) (lf 94568603549726) (lf 129754989961386) (lf 129754989961386)) (node (lf 5302198343) (lf 122606552743972) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 9002893891570336563214) (lf 15906676901) (lf 15906676901))) (node (node (lf 954846693886673028) (lf 918828887084204067) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094058533) (lf 7527136365566029725736) (lf 4094058533) (lf 4094058533)) (node (lf 61028197523471) (lf 1099008065611399276) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718443) (lf 8707628904894762926116) (lf 17114718443) (lf 17114718443))) (node (node (lf 4362330129) (lf 7526983229984559317008) (lf 4362330129) (lf 4362330129)) (node (lf 106115288719529) (lf 1144009971320422446) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002018649834406084) (lf 8560136001704948105224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902398014) (lf 8781478932684030279718) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 6789203553321033809962) (lf 548875)) (node (lf 95119098552453) (lf 6863008529720864587792) (lf 95119098552453) (lf 95119098552453)) (node (lf 94905178124558541550600218) (lf 123157516910646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 855761998686830604) (lf 1827015) (lf 1827015))) (node (node (lf 84122371432581) (lf 3375425) (lf 7010609522600271380530) (lf 84122371432581)) (node (lf 25841543503883) (lf 8264961083723387158552) (lf 25841543503883) (lf 25841543503883)) (node (lf 140200551833775) (lf 1008922872817385556) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826975) (lf 1044936275599491084) (lf 1826975) (lf 1826975))) (node (node (lf 1140973581) (lf 3408249) (lf 9003083092232709718120) (lf 1140973581)) (node (lf 105015105904807) (lf 9371783745845017919518) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485877768) (lf 116009885630506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 7674611227969055965204) (lf 1908841) (lf 1908841))) (node (node (lf 84628054252196339615170568) (lf 13087801408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1499191) (lf 9371954888128416448552) (lf 1499191) (lf 1499191)) (node (lf 44535523123217) (lf 6051198663690790535176) (lf 44535523123217) (lf 44535523123217)) (node (lf 130857723298000) (lf 6936804524210208047140) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 1089541) (lf 3391763) (lf 8560226092389193351210) (lf 1089541)) (node (lf 100616656707719) (lf 9371810759746200797200) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224227824150619963546) (lf 12483231802) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 801730896981164044) (lf 8120901657) (lf 8120901657))) (node (node (lf 1006739467) (lf 3457357) (lf 7010609525898806263864) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 7822320290746845429784) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 4362575929) (lf 116007603929096) (lf 4362575929) (lf 4362575929)) (node (lf 1876131) (lf 1062963868517138444) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398537) (lf 878285499884830736) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622121) (lf 8265060166213724373022) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443753096) (lf 116012436029488) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 7010591491709087449108) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269907) (lf 123158389522528) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 139649520484396) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448465) (lf 6789149491433807593480) (lf 14027448465) (lf 14027448465)) (node (lf 16443539668) (lf 9002893903664964468772) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 882806686598234160) (lf 13221798021)) (node (lf 31339370061863) (lf 123154966773776) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956091) (lf 8265096213702441074752) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 1062940778772611084) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9887797121270329483268) (lf 3490135) (lf 9002893914660080746552) (lf 9887797121270329483268)) (node (lf 59927477755949) (lf 10201530392) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681115941660810297348) (lf 116010422517772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1098956382188994574) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013756563) (lf 13087473688) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 8264925063722461151272) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344237589254090412032012) (lf 1062965522885083192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639370194458083372) (lf 6272640672762163413028) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1302559) (lf 7526956208386795044880) (lf 1302559) (lf 1302559)) (node (lf 8120639543) (lf 9371810776238875213870) (lf 8120639543) (lf 8120639543)) (node (lf 1990867) (lf 6936777487219280986120) (lf 1990867) (lf 1990867)) (node (lf 13872496543862660726840) (lf 936839987327270950) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 1062957271447273520) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 9371657641756916432920) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823216607263) (lf 13422755912) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321749) (lf 107756703318028) (lf 6510321749) (lf 6510321749))) (node (node (lf 113810124972175) (lf 3178857) (lf 8707800054874742849596) (lf 113810124972175)) (node (lf 26941189349415) (lf 7527055295275178770462) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503843527) (lf 1004403882979688484) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 738671705970737172) (lf 1892455) (lf 1892455))) (node (node (lf 3691192343) (lf 878307492130979886) (lf 3691192343) (lf 3691192343)) (node (lf 7852154917) (lf 105564391079976) (lf 7852154917) (lf 7852154917)) (node (lf 100949364644900102929432590) (lf 765686706262343688) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 846766893926055972) (lf 16040911055) (lf 16040911055))) (node (node (lf 6509764625) (lf 9371657637358869921808) (lf 6509764625) (lf 6509764625)) (node (lf 864792845495894168) (lf 8264979114614571089974) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002017000365523092) (lf 7674701293364533772296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816703) (lf 8560172046994641551398) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8707664936990316838954) (lf 1204357)) (node (lf 1026915284316102818) (lf 9371765723749927010320) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 103916399648939) (lf 105565599039546) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023575) (lf 765693303332175884) (lf 2023575) (lf 2023575))) (node (node (lf 110511187370117) (lf 3522881) (lf 8707709977384637136946) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 7527109335172172431384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9371810785588751548590) (lf 1144030862041350228) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1013431976714764496) (lf 882808885621522444) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 26939175854089) (lf 3506553) (lf 26939175854089) (lf 26939175854089)) (node (lf 131404458746027) (lf 7822284265248361283614) (lf 131404458746027) (lf 131404458746027)) (node (lf 128106595147913) (lf 950362886877184042) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 828743699055116308) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 119307280490633) (lf 13423108168) (lf 119307280490633) (lf 119307280490633)) (node (lf 93694038668630720082395158) (lf 100067101294636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395921) (lf 7674512142180183867400) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846332147) (lf 8560118002699601379364) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 9003074050948594499626) (lf 4630585349)) (node (lf 127005875364007) (lf 900799098364952592) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575931) (lf 7822320312737077985344) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 882795691481792524) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476787339) (lf 3457359) (lf 8707709980683172020280) (lf 11476787339)) (node (lf 26941055131661) (lf 9371846792941266337816) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115691421881) (lf 950373879711924232) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892515) (lf 1099005860212703244) (lf 1892515) (lf 1892515))) (node (node (lf 114358941237384) (lf 107212048367632) (lf 114358941237384) (lf 114358941237384)) (node (lf 91880723694654925561987088) (lf 1008893186003435550) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15772262603) (lf 1004403883919212594) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671579275) (lf 15033983072) (lf 10671579275) (lf 10671579275)) (node (lf 105015642742935) (lf 819750797746552878) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206733) (lf 765686706665242632) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 8781695104366632828964) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 1071957873766367280) (lf 2617319431)) (node (lf 57728185999399) (lf 139647641436176) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356146207) (lf 12885884992) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056413) (lf 801734195516096524) (lf 2056413) (lf 2056413))) (node (node (lf 43433863553039) (lf 3375457) (lf 8781695115361749106744) (lf 43433863553039)) (node (lf 59926403915789) (lf 6862945487022662680606) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377215173) (lf 950352989795991572) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 7674674275065304383502) (lf 7852564517) (lf 7852564517))) (node (node (lf 10182981044251920580612) (lf 1008913529518686238) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1089973376620322978) (lf 7084369471799921393704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8707854109071898132676) (lf 1062965523153518652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 8560036937906308562980) (lf 15906676909) (lf 15906676909))) (node (node (lf 999886538786652302) (lf 9371630615761105649680) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362543145) (lf 8265060175009817395246) (lf 4362543145) (lf 4362543145)) (node (lf 102762974726248130400632900) (lf 7231952413996934955016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816755) (lf 6789203551122010554406) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40134926016521) (lf 3506485) (lf 1098992666072973360) (lf 40134926016521)) (node (lf 128105521160359) (lf 7822176175558769311768) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691372719) (lf 116561923440716) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 134148203610124) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938911367) (lf 3342697) (lf 9003074060844199149628) (lf 96217938911367)) (node (lf 34637904994343) (lf 9371729702649489375262) (lf 34637904994343) (lf 34637904994343)) (node (lf 1646665) (lf 1044951123033391140) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 7010501419716539875348) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268893319) (lf 12215148598) (lf 10268893319) (lf 10268893319)) (node (lf 7852236857) (lf 109962437656616) (lf 7852236857) (lf 7852236857)) (node (lf 113813078204559) (lf 855758700151930888) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1044925280483147812) (lf 16040714415) (lf 16040714415))) (node (node (lf 303139) (lf 7527028265980833103888) (lf 303139) (lf 303139)) (node (lf 864792845495894168) (lf 864791192066850870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729111) (lf 9002893888271801679880) (lf 729111) (lf 729111)) (node (lf 2089185) (lf 9002947947960004640806) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 8707691958588081111082) (lf 1204359)) (node (lf 1368103) (lf 102264245534736) (lf 1368103) (lf 1368103)) (node (lf 138001394393259) (lf 8265060181606887161914) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 846758097832804364) (lf 5973385289) (lf 5973385289))) (node (node (lf 110512261243017) (lf 3227973) (lf 8560172053591711318066) (lf 110512261243017)) (node (lf 129204361732267) (lf 7379562404179991855128) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371806279240076607646) (lf 139653010145376) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 876647) (lf 1098981670956531724) (lf 876647) (lf 876647))) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (node (lf 131403384938639) (lf 9371810767442782191646) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 1044951123436044330) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 1098959680723877908) (lf 15638257833) (lf 15638257833))) (node (node (lf 972861642219094152) (lf 954875284275494988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015777091763) (lf 7822320301741961707564) (lf 105015777091763) (lf 105015777091763)) (node (lf 12396644407632368042000) (lf 738665108900970504) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224480056519836713138) (lf 7231970443788607258660) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 855781789896425520) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 8265060158517142978576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559227) (lf 7600977398250670227520) (lf 12953559227) (lf 12953559227)) (node (lf 778333) (lf 1098968476816801804) (lf 778333) (lf 778333))) (node (node (lf 909820593553129611) (lf 3375445) (lf 8560145035292481929272) (lf 909820593553129611)) (node (lf 59926403964965) (lf 112160387203096) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115624304824) (lf 1098994316682887176) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 9002758783581515202574) (lf 1990851) (lf 1990851))) (node (node (lf 13959831688) (lf 1144021517400522768) (lf 13959831688) (lf 13959831688)) (node (lf 11215908654132681310224) (lf 1144001175227400222) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15772246155) (lf 1044957721042681906) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 8707718968091217477652) (lf 16846250155) (lf 16846250155))) (node (node (lf 12684845205) (lf 17046986878) (lf 12684845205) (lf 12684845205)) (node (lf 9076653869361651925142) (lf 837765196256067630) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085524113) (lf 9002776794681489833992) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 6567806593440074252326) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 936852081955274800) (lf 10134560903)) (node (lf 57727649128485) (lf 7084261376612771282968) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576148511) (lf 918844283200045128) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 882798990016725004) (lf 1728715) (lf 1728715))) (node (node (lf 81605370723237347941498886) (lf 3490145) (lf 9003083065844430651448) (lf 81605370723237347941498886)) (node (lf 130304812884139) (lf 8264898036627138740254) (lf 130304812884139) (lf 130304812884139)) (node (lf 7822338331541218279556) (lf 1004393987374891044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 8707709957593427836942) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268876933) (lf 878297596123529256) (lf 10268876933) (lf 10268876933)) (node (lf 4094107699) (lf 9371765736944066543656) (lf 4094107699) (lf 4094107699)) (node (lf 1062970472097464516) (lf 1098994320709419076) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 6936741473815424745508) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 6715326490739862650896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120639529) (lf 1008901982096457774) (lf 8120639529) (lf 8120639529)) (node (lf 119311307415701) (lf 8781478916191355863048) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846250171) (lf 7010591501604692099110) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79791760605869320014209030) (lf 3424567) (lf 1099009158747635760) (lf 79791760605869320014209030)) (node (lf 128105521160329) (lf 9371702677753190219800) (lf 128105521160329) (lf 128105521160329)) (node (lf 140200686117023) (lf 13691191372) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810637) (lf 1044932977064558604) (lf 1810637) (lf 1810637))) (node (node (lf 6420178585566483398790) (lf 3342701) (lf 9002893917958615629886) (lf 6420178585566483398790)) (node (lf 61027123601455) (lf 100066161770526) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729796874311) (lf 1071972720797663268) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 8707601874500905631764) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671546503) (lf 954870335869190202) (lf 10671546503) (lf 10671546503)) (node (lf 4093943829) (lf 8265060171711282511912) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092566125297806) (lf 5460875831733246869512) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960209) (lf 6789203550022498926628) (lf 16040960209) (lf 16040960209))) (node (node (lf 1351843) (lf 7527046280379342618640) (lf 1351843) (lf 1351843)) (node (lf 34638710399019) (lf 900819989085880374) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777875) (lf 9002947931467330224136) (lf 1777875) (lf 1777875)) (node (lf 17047486656) (lf 801734195516145706) (lf 17047486656) (lf 17047486656)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 1044928579018031146) (lf 155653)) (node (lf 3020234789) (lf 8264925050528321617936) (lf 3020234789) (lf 3020234789)) (node (lf 94902964506261946789871642) (lf 113261912113206) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728711) (lf 801718802353078284) (lf 1728711) (lf 1728711))) (node (node (lf 92919001325703) (lf 3506491) (lf 8560118010396182773810) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 7084369463003828371480) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 140200551866543) (lf 9371954909019137376334) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843423) (lf 855785088431357964) (lf 1843423) (lf 1843423))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 8781695128555888640080) (lf 7600842271574514024582)) (node (lf 61027123585067) (lf 8264979101420431556638) (lf 61027123585067) (lf 61027123585067)) (node (lf 57729259970569) (lf 122606686961702) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 6567806583544469602324) (lf 16577781927) (lf 16577781927))) (node (node (lf 3825410069) (lf 1008911880586788928) (lf 3825410069) (lf 3825410069)) (node (lf 11363716797751540088852) (lf 8265096200508301541416) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 53331750412365) (lf 7674485120582419595272) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709713) (lf 8707664933691781955620) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1597579) (lf 3162383) (lf 9002866885365735079978) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 8265006115321614434320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7010609527555859234970) (lf 1008908579166224442) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288921) (lf 747687700647411724) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379454317793767399558) (lf 3424585) (lf 8781695112063214223410) (lf 7379454317793767399558)) (node (lf 8633913991695816810658) (lf 105563317338136) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 4362592313) (lf 1004392885984198664) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 1062957271447273484) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398541) (lf 3473791) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189365801) (lf 109961766567966) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560226109437932765320) (lf 116010825220144) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 8707664924895688933396) (lf 1925227) (lf 1925227))) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 116559775957036) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027448521) (lf 8707601867903835865096) (lf 14027448521) (lf 14027448521)) (node (lf 16443654356) (lf 9002857874867945439268) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 1098976173398310960) (lf 13221568645)) (node (lf 31338833174565) (lf 113259361976336) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244535) (lf 8265069192104676802624) (lf 35738356244535) (lf 35738356244535)) (node (lf 679963) (lf 846767993437601804) (lf 679963) (lf 679963))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 8560172056890246201400) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1008889887468552216) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 122606955347980) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 855761998687109134) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 6862972514117985091624) (lf 3959840787) (lf 3959840787)) (node (lf 44535388872717) (lf 1099000916571226162) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639370194860933164) (lf 8781587009179482718228) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14765490330) (lf 6862873421732043227152) (lf 14765490330) (lf 14765490330)) (node (lf 4362543159) (lf 7600923345159537033262) (lf 4362543159) (lf 4362543159)) (node (lf 696403) (lf 1044909887320358920) (lf 696403) (lf 696403)) (node (lf 13872496543863466164280) (lf 828753594659766310) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 1062953972912341040) (lf 13355835527)) (node (lf 57728186064937) (lf 8264852997332330070040) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638307647519) (lf 116561655005256) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 101158828245004) (lf 2056347) (lf 2056347))) (node (node (lf 96216999387271) (lf 3228003) (lf 8707746011679214305340) (lf 96216999387271)) (node (lf 1062952877763674276) (lf 6715398556030482104350) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893181639) (lf 950357388916310052) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 9003056021156922195982) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 918828892922937388) (lf 1237015) (lf 1237015)) (node (lf 4094058517) (lf 7822284270745919422504) (lf 4094058517) (lf 4094058517)) (node (lf 100949364644900102929465414) (lf 639585914816921608) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 9002776810074652622884) (lf 16040943823) (lf 16040943823))) (node (node (lf 6509813777) (lf 8264852992934283558928) (lf 6509813777) (lf 6509813777)) (node (lf 106115288719513) (lf 139649654702126) (lf 106115288719513) (lf 106115288719513)) (node (lf 8117540287063797563540) (lf 8707709954294892953608) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093884496544365527102) (lf 9002839861568947552294) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7010564482205951082538) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 8264961079325340647440) (lf 125905692598437) (lf 125905692598437)) (node (lf 105016045559987) (lf 9371954895824997842998) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826967) (lf 936826793187459084) (lf 1826967) (lf 1826967))) (node (node (lf 92918464454789) (lf 3408193) (lf 7231970451485188653106) (lf 92918464454789)) (node (lf 58827026571307) (lf 819738703118647320) (lf 58827026571307) (lf 58827026571307)) (node (lf 140200551833759) (lf 123159530176596) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 1062950674377408524) (lf 1843297) (lf 1843297))) (node (node (lf 26939175854093) (lf 3424633) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218744414351) (lf 7379562407478526738462) (lf 96218744414351) (lf 96218744414351)) (node (lf 99135754527527676485861384) (lf 122606955397162) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 8707628896098669903892) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 84122774184073) (lf 918844288233209928) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772796967) (lf 11275272232) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412305) (lf 6272559592575707807752) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 7010591500505180471332) (lf 1990771) (lf 1990771)))) (node (node (node (lf 872488965) (lf 3277077) (lf 9002947950159027896362) (lf 872488965)) (node (lf 127005875314855) (lf 7527172381168909221904) (lf 127005875314855) (lf 127005875314855)) (node (lf 9224218816401005428890) (lf 139650460008506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272277) (lf 828752495148040204) (lf 15101272277) (lf 15101272277))) (node (node (lf 2885787659) (lf 3359055) (lf 7231970454783723536440) (lf 2885787659)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 4362575921) (lf 122604673695752) (lf 4362575921) (lf 4362575921)) (node (lf 1925351) (lf 1098992666072973324) (lf 1925351) (lf 1925351))) (node (node (lf 5436219409) (lf 878288798419763216) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622097) (lf 112160789856286) (lf 35737416622097) (lf 35737416622097)) (node (lf 1663051) (lf 127558314950704) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7231952420594004721684) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 15033172003) (lf 1269899) (lf 1269899)) (node (lf 105015642841255) (lf 6863008546213539004462) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556937) (lf 7674593206973476683784) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 8560226089090658467876) (lf 2023543) (lf 2023543)))) (node (node (node (lf 882795696851320965) (lf 3211559) (lf 936849882931986480) (lf 882795696851320965)) (node (lf 26940786663433) (lf 9371954874934276915216) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356211759) (lf 116561118134336) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827037) (lf 1071947978161569804) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3359067) (lf 8560226100085774745656) (lf 1171471)) (node (lf 59926672416781) (lf 1143997876692516888) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 116010825220108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 8781451897892126474254) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 1144021517937393688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 95668786282536) (lf 133602945163411) (lf 133602945163411)) (node (lf 130305886871749) (lf 1062972119954849848) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 747687701318516772) (lf 15906726093) (lf 15906726093))) (node (node (lf 4228112399) (lf 8264825971336519286800) (lf 4228112399) (lf 4228112399)) (node (lf 66524816023607) (lf 7822320302841473335342) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728659) (lf 7674647250169005228040) (lf 1728659) (lf 1728659)) (node (lf 13872496542763149099064) (lf 1044926379994775590) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1122313) (lf 3277107) (lf 1098986069003108400) (lf 1122313)) (node (lf 92919941079177) (lf 6715371531134182948888) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691405495) (lf 1144024264971583560) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 114354578391052) (lf 6510321741) (lf 6510321741))) (node (node (lf 113811198713999) (lf 3211625) (lf 8707908141265799938108) (lf 113811198713999)) (node (lf 34637904994347) (lf 8264925058224903012382) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893165191) (lf 1004407181514620964) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 6567779561946705330196) (lf 7449944167) (lf 7449944167))) (node (node (lf 3691241495) (lf 900815593925050414) (lf 3691241495) (lf 3691241495)) (node (lf 7852154901) (lf 9371810772940340330536) (lf 7852154901) (lf 7852154901)) (node (lf 100949364644899552838074382) (lf 74770012012552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 855774093315014692) (lf 16040911023) (lf 16040911023))) (node (node (lf 6510092313) (lf 6346436645261274316816) (lf 6510092313) (lf 6510092313)) (node (lf 105565532897448) (lf 102266795671606) (lf 105565532897448) (lf 105565532897448)) (node (lf 778329) (lf 8560145008904202862600) (lf 778329) (lf 778329)) (node (lf 17114783935) (lf 8781532975879558823974) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 9002812842170206535722) (lf 1335429)) (node (lf 8412490009117514285188) (lf 7084387473004291375120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399648923) (lf 9371810782835944980538) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002143725928598) (lf 81367081844748) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 92919001391241) (lf 3547567) (lf 9002857882564526833714) (lf 92919001391241)) (node (lf 90068884532266470469812234) (lf 8264979098121896673304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9371810785588751548574) (lf 139652204838996) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 843877) (lf 936852081955274764) (lf 843877) (lf 843877))) (node (node (lf 44531361898505) (lf 3539321) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971407) (lf 8265006123018195828766) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 950363986388828202) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757367775272) (lf 846758097833033748) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 119309428007061) (lf 13423370312) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 102266124582956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 8707529810309797806088) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 8707691955289546227748) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 3522841) (lf 9003083058147849257002) (lf 1409392645)) (node (lf 127005875298439) (lf 109960827043856) (lf 127005875298439) (lf 127005875298439)) (node (lf 4094124077) (lf 8265042170506912530496) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 936838887815544844) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624270987) (lf 3490127) (lf 9002857885863061717048) (lf 13624270987)) (node (lf 59926672416811) (lf 7600977376260437671960) (lf 59926672416811) (lf 59926672416811)) (node (lf 12953575613) (lf 1004417075240370184) (lf 12953575613) (lf 12953575613)) (node (lf 1990891) (lf 1099008059235991564) (lf 1990891) (lf 1990891))) (node (node (lf 114358941237384) (lf 10939924496) (lf 114358941237384) (lf 114358941237384)) (node (lf 11215908654132681343016) (lf 123155906297886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13758980235) (lf 950367285460631602) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 7674692292762348781588) (lf 16846282987) (lf 16846282987))) (node (node (lf 12550660251) (lf 1144037463741677664) (lf 12550660251) (lf 12550660251)) (node (lf 135802505322663) (lf 100067235512366) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556881) (lf 6789167505832317108232) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783987) (lf 9003074047650059616292) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 1098979471933243440) (lf 4764803079)) (node (lf 57727112241161) (lf 6198817661073102192664) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956079) (lf 1144019866925072448) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810587) (lf 828755793682972684) (lf 1810587) (lf 1810587))) (node (node (lf 25840603750411) (lf 3408225) (lf 9003056044246666379320) (lf 25840603750411)) (node (lf 59927477723149) (lf 7084306415907579953182) (lf 59927477723149) (lf 59927477723149)) (node (lf 117111478853765) (lf 116008409235476) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8560117990604973473806) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268876947) (lf 107212987891742) (lf 10268876947) (lf 10268876947)) (node (lf 1089971177395601554) (lf 7822239234749645635624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990906280989769924) (lf 1062972120223285308) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906480301) (lf 765702099828031524) (lf 15906480301) (lf 15906480301))) (node (node (lf 999903581552459926) (lf 6198817656675055681552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543129) (lf 112161863598126) (lf 4362543129) (lf 4362543129)) (node (lf 102762089264516544363790356) (lf 7674674271766769500168) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816747) (lf 6936777503711955402790) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 1062977062656868400) (lf 40134926082057)) (node (lf 101716168319113) (lf 8264898033328603856920) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691372703) (lf 1008918474770874444) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 828760191729549324) (lf 1843421) (lf 1843421))) (node (node (lf 113810124955783) (lf 3178861) (lf 7674728344649111994430) (lf 113810124955783)) (node (lf 26941189316623) (lf 6863008537417445982238) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453701) (lf 1044957720103157796) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 7231862348601457147924) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282175639) (lf 13087719478) (lf 12282175639) (lf 12282175639)) (node (lf 3825508373) (lf 9371846801737359360040) (lf 3825508373) (lf 3825508373)) (node (lf 131405532684431) (lf 936823494652559368) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 1062939679261065252) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 319523) (lf 8264898028930557345808) (lf 319523) (lf 319523)) (node (lf 105565532782744) (lf 105565330604086) (lf 105565532782744) (lf 105565532782744)) (node (lf 974919) (lf 8560226073697495678984) (lf 974919) (lf 974919)) (node (lf 2089153) (lf 9003056034351061729318) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 9002839863767970807850) (lf 1335431)) (node (lf 30239724216359) (lf 9371783738148436525072) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 882786895388639244) (lf 8120901717) (lf 8120901717))) (node (node (lf 6198790635083801870468) (lf 3293509) (lf 9002893911361545863218) (lf 6198790635083801870468)) (node (lf 102815948431499) (lf 7527136356769936703512) (lf 102815948431499) (lf 102815948431499)) (node (lf 1581121) (lf 17046683768) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1044939574134423564) (lf 942187) (lf 942187))) (node (node (lf 26939175837705) (lf 3359103) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 7527172388865490616350) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311039013001) (lf 1062965521945559082) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 6789203541226405904404) (lf 15638241481) (lf 15638241481))) (node (node (lf 972878684850667668) (lf 1008918479804039244) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107957927) (lf 109962706092076) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 6567779555349635563528) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 7674692301558441803812) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 936846584397054000) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 918813496874467344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12685107373) (lf 8265060184905422045248) (lf 12685107373) (lf 12685107373)) (node (lf 761931) (lf 765703198936973324) (lf 761931) (lf 761931))) (node (node (lf 42332338626571) (lf 3391829) (lf 8707718987882426777656) (lf 42332338626571)) (node (lf 33538124898317) (lf 9371864807339775852568) (lf 33538124898317) (lf 33538124898317)) (node (lf 565315) (lf 116008409006092) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 6789167509130851991566) (lf 1990819) (lf 1990819))) (node (node (lf 1204243) (lf 878288798956634136) (lf 1204243) (lf 1204243)) (node (lf 11215908654132547092496) (lf 139648580960286) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8634004080183119200394) (lf 1062965522482430002) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 9002866873271107174420) (lf 15772246187) (lf 15772246187))) (node (node (lf 14832607381) (lf 17047249022) (lf 14832607381) (lf 14832607381)) (node (lf 9076626847213796245654) (lf 102266258800686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027399313) (lf 828737101985349640) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 6789167522324991524902) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 1044938474622779440) (lf 11208302727)) (node (lf 31338833158153) (lf 7379409281792660979736) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216705591) (lf 112163608428616) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 1044928579017981964) (lf 2056403) (lf 2056403))) (node (node (lf 87420906365067) (lf 3514795) (lf 8707718990081450033212) (lf 87420906365067)) (node (lf 130304812884133) (lf 756691606870229022) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412634141899923931268) (lf 950352990869733412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 9002857862773317533710) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295441557) (lf 900827139132686376) (lf 14295441557) (lf 14295441557)) (node (lf 3825623077) (lf 7084387486198430908456) (lf 3825623077) (lf 3825623077)) (node (lf 1062970472298815684) (lf 1098994321514725456) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438324303) (lf 7010528450110397169700) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080579601) (lf 6862900443329807499280) (lf 2080579601) (lf 2080579601)) (node (lf 8120639513) (lf 123156980039726) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771093) (lf 9002839845076273135624) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144052310303654074) (lf 7231952430489609371686) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 79791760605869320014209028) (lf 3506487) (lf 6936804531906789441586) (lf 79791760605869320014209028)) (node (lf 828755251310133384) (lf 94568200896536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 105015911309487) (lf 139651667968076) (lf 105015911309487) (lf 105015911309487)) (node (lf 794719) (lf 1062947375842476044) (lf 794719) (lf 794719))) (node (node (lf 7600770206283894702214) (lf 3162479) (lf 8560226103384309628990) (lf 7600770206283894702214)) (node (lf 61026184060943) (lf 9371765731446508404766) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 1071979317867429924) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 9002749779680795328532) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282224791) (lf 1008913531397734458) (lf 12282224791) (lf 12282224791)) (node (lf 7852236837) (lf 918826691014000680) (lf 7852236837) (lf 7852236837)) (node (lf 8781650092566125265038) (lf 6051171642093026263048) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958121) (lf 6936777502612443775012) (lf 1958121) (lf 1958121))) (node (node (lf 1368227) (lf 94567664025616) (lf 1368227) (lf 1368227)) (node (lf 33539064487979) (lf 109963377180726) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827033) (lf 9003056017858387312648) (lf 1827033) (lf 1827033)) (node (lf 3162371) (lf 828755793683021866) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 1062942977795948586) (lf 90119)) (node (lf 6778331173) (lf 783705508053106704) (lf 6778331173) (lf 6778331173)) (node (lf 94905178124558541550665770) (lf 116560447045686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023635) (lf 828740400519954444) (lf 2023635) (lf 2023635))) (node (node (lf 110511187370119) (lf 3195197) (lf 8707691962986127622194) (lf 110511187370119)) (node (lf 1400875) (lf 7527091320773662916632) (lf 1400875) (lf 1400875)) (node (lf 140200551866527) (lf 13825409102) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827023) (lf 882806686598234124) (lf 1827023) (lf 1827023))) (node (node (lf 1187857) (lf 3252619) (lf 9003056057440805912656) (lf 1187857)) (node (lf 61026049810447) (lf 837756400163045406) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874249) (lf 1004403883113906214) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 6789167512429386874900) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 11363716799950563344404) (lf 116559507521576) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 44535523155985) (lf 8559928836122088685576) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941713) (lf 8781451909986754379812) (lf 1941713) (lf 1941713)))) (node (node (node (lf 1597587) (lf 3211535) (lf 8560172049193664806954) (lf 1597587)) (node (lf 100617059377319) (lf 864770301345923088) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224227824150620029098) (lf 123157785346106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 765702099425329164) (lf 8120901705) (lf 8120901705))) (node (node (lf 7379454317793767399556) (lf 3457353) (lf 9003056040948131495986) (lf 7379454317793767399556)) (node (lf 8633859947400709554314) (lf 7527172385566955733016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362592305) (lf 1004393985495842824) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 1098986069003108364) (lf 1990885) (lf 1990885))) (node (node (lf 3288473609) (lf 3506559) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 9371846796239801221150) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262138234951729288) (lf 122607894986800) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 9002812830075578630164) (lf 7449976939) (lf 7449976939))) (node (node (lf 3959676955) (lf 14228414548) (lf 3959676955) (lf 3959676955)) (node (lf 135802505339063) (lf 123156845821996) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206735) (lf 9002749773083725561864) (lf 15101206735) (lf 15101206735)) (node (lf 134706416615636) (lf 8707718976887310499876) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 846777889042399280) (lf 11074183301)) (node (lf 22542605918217) (lf 116557896908816) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244527) (lf 113262583201856) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007691) (lf 882796790993436684) (lf 1007691) (lf 1007691))) (node (node (lf 9887797121270329483274) (lf 3424599) (lf 8707746009480191049784) (lf 9887797121270329483274)) (node (lf 59926672416805) (lf 123155503644696) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412161093) (lf 14160363532) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 936826793187737614) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 107212585238552) (lf 12013707411) (lf 12013707411)) (node (lf 7718002739) (lf 7084333443002902364200) (lf 7718002739) (lf 7718002739)) (node (lf 59928820162573) (lf 936849883133509688) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 9002947938064399990804) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 120958896783508) (lf 7084234350616960499728) (lf 120958896783508) (lf 120958896783508)) (node (lf 3825655849) (lf 8265006131814288850990) (lf 3825655849) (lf 3825655849)) (node (lf 1745107) (lf 1062924286098276360) (lf 1745107) (lf 1745107)) (node (lf 13872496543863466033208) (lf 846767993437683750) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11208417415) (lf 3260721) (lf 1098982770468175920) (lf 11208417415)) (node (lf 57727649128457) (lf 711652312061558808) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216672815) (lf 123158724870216) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956932425629850) (lf 103358119936012) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 113809185431687) (lf 3309923) (lf 9002893916859104002108) (lf 113809185431687)) (node (lf 129754989961380) (lf 6862972508620426952734) (lf 129754989961380) (lf 129754989961380)) (node (lf 15503794375) (lf 1004400584444756004) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 9003083042754686468110) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080579607) (lf 11544059948) (lf 2080579607) (lf 2080579607)) (node (lf 7852236851) (lf 8265006128515753967656) (lf 7852236851) (lf 7852236851)) (node (lf 100948774286038799349235726) (lf 666607512983797768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 801730896981262372) (lf 16040943791) (lf 16040943791))) (node (node (lf 6510092319) (lf 711647914015047696) (lf 6510092319) (lf 6510092319)) (node (lf 101717107875993) (lf 7084387493895012302902) (lf 101717107875993) (lf 101717107875993)) (node (lf 9003002018649834406036) (lf 9002857859474782650376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884494345342271550) (lf 8707709970787567370278) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7674647268860702900266) (lf 1106053)) (node (lf 125905424130181) (lf 819734305072136208) (lf 125905424130181) (lf 125905424130181)) (node (lf 105016045559979) (lf 12214796342) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023623) (lf 1062927584632881164) (lf 2023623) (lf 2023623))) (node (node (lf 110510650499205) (lf 3440961) (lf 7674692309255023198258) (lf 110510650499205)) (node (lf 90067113590792198824411146) (lf 100065759117336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551768223) (lf 9371954912317672259668) (lf 140200551768223) (lf 140200551768223)) (node (lf 12986944728738600517712) (lf 1071957873766367244) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898509) (lf 3449251) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384971431) (lf 7527136360068471586846) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147973) (lf 950357389318963242) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 9002776801278559600660) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 101715094462613) (lf 927851487487967304) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638441930791) (lf 7527055302971760164908) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 666607514862911496) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 7231952429390097743908) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 8707908131370195288106) (lf 1409359877)) (node (lf 127004935774343) (lf 7600959357463881646096) (lf 127004935774343) (lf 127004935774343)) (node (lf 9224227823600260169882) (lf 7527172407557188288576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 846766893925957644) (lf 14564368585) (lf 14564368585))) (node (node (lf 2885804043) (lf 3408207) (lf 7674692312553558081592) (lf 2885804043)) (node (lf 26941055131685) (lf 900803496411463704) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362543153) (lf 1004403881100640264) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1062977062656868364) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059465) (lf 918841536031588368) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416605713) (lf 113260301500446) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302231115) (lf 134154579509296) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 7674674278363839266836) (lf 16846266603) (lf 16846266603))) (node (node (lf 1532059) (lf 15033720928) (lf 1532059) (lf 1532059)) (node (lf 105015642841239) (lf 7084369475098456277038) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027432137) (lf 8560036922513145774088) (lf 14027432137) (lf 14027432137)) (node (lf 8523817079) (lf 8781587017975575740452) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1105927) (lf 3227943) (lf 1044936275599491120) (lf 1105927)) (node (lf 57727649128487) (lf 9664659472) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356211743) (lf 1008911877701107776) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 1098969576328445964) (lf 1810643) (lf 1810643))) (node (node (lf 25840603766799) (lf 3391835) (lf 8781587028970692018232) (lf 25840603766799)) (node (lf 33538124849165) (lf 139648178307096) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111747322053) (lf 122607894986764) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 9002812826777043746830) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 133603213598867) (lf 9371729708147047514152) (lf 133603213598867) (lf 133603213598867)) (node (lf 130306155323589) (lf 1098994319904112696) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 6789149506826970382372) (lf 15906726061) (lf 15906726061))) (node (node (lf 86441664369572064459407374) (lf 684626316250775568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279136297) (lf 900815591039369262) (lf 66524279136297) (lf 66524279136297)) (node (lf 1744981) (lf 9002812823478508863496) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1062940778772693030) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666230281) (lf 3375413) (lf 1044949469739221040) (lf 22541666230281)) (node (lf 128104447402149) (lf 7084306412609045069848) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691405487) (lf 139651399532616) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820749) (lf 127550328537100) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938911371) (lf 3228009) (lf 9003056046445689634876) (lf 96217938911371)) (node (lf 26941189349391) (lf 783713204634501150) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503777927) (lf 950373881590972452) (lf 15503777927) (lf 15503777927)) (node (lf 7986815079) (lf 6789140490831622602772) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268893331) (lf 11678277678) (lf 10268893331) (lf 10268893331)) (node (lf 4094107685) (lf 7822320299542938452008) (lf 4094107685) (lf 4094107685)) (node (lf 131405666967695) (lf 828737101985054728) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 882795691481890852) (lf 17114718415) (lf 17114718415))) (node (node (lf 6510092305) (lf 6420223621556246741008) (lf 6510092305) (lf 6510092305)) (node (lf 105565532897432) (lf 9371783759039157452854) (lf 105565532897432) (lf 105565532897432)) (node (lf 729159) (lf 9002866866674037407752) (lf 729159) (lf 729159)) (node (lf 17114718399) (lf 8560226090190170095654) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 7231952432688632627242) (lf 1597573)) (node (lf 1026913085091496068) (lf 8264979093723850162192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 138001394393267) (lf 8265042167208377647162) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 801722100888010764) (lf 1777753) (lf 1777753))) (node (node (lf 110511187435657) (lf 3178821) (lf 8707718984583891894322) (lf 110511187435657)) (node (lf 102816082665643) (lf 837753101628162072) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371810785588751483038) (lf 15033368672) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 876645) (lf 1044938474622779404) (lf 876645) (lf 876645))) (node (node (lf 3288473615) (lf 3187075) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 864777997927317534) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 950367284923760682) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757233557544) (lf 936830091722620948) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 119309428007049) (lf 1144024267454660680) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104730989123407855638) (lf 105564659515436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396576851988690042896) (lf 9002677715489687502856) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880243) (lf 8781478931584518651940) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 828760191729549360) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 9371846788543219826704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1423172670715281452) (lf 109964048269376) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564270233) (lf 1044925280483049484) (lf 14564270233) (lf 14564270233))) (node (node (lf 11476885643) (lf 3211601) (lf 7231979461982978293816) (lf 11476885643)) (node (lf 33538124898341) (lf 8265060162915189489688) (lf 33538124898341) (lf 33538124898341)) (node (lf 12953575609) (lf 1044951121154342920) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 6789140487533087719438) (lf 1925315) (lf 1925315))) (node (node (lf 13959831694) (lf 9664225296) (lf 13959831694) (lf 13959831694)) (node (lf 11215841098488869093392) (lf 9371954882630858309662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15772278987) (lf 950373882530496562) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 8707709960891962720276) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550627475) (lf 1335416) (lf 12550627475) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 7084387489496965791790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027432081) (lf 7674611221371986198536) (lf 14027432081) (lf 14027432081)) (node (lf 16577880247) (lf 9003083054849314373668) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 855787287454646320) (lf 2617368583)) (node (lf 31339370061861) (lf 6420178589958019465240) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823350956063) (lf 139650862661696) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 846770192460890124) (lf 2056415) (lf 2056415))) (node (node (lf 43433863667727) (lf 3440993) (lf 8781713129760258621496) (lf 43433863667727)) (node (lf 103915460059301) (lf 7527028273677414498334) (lf 103915460059301) (lf 103915460059301)) (node (lf 117111747289221) (lf 950367283447365652) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 8707691943194918322190) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 10940039198) (lf 117108257235091) (lf 117108257235091)) (node (lf 1089973376418857106) (lf 819747499211669544) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1062963875027697860) (lf 1098994320172548156) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307497500845) (lf 6567806592340562624548) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 999903581552459918) (lf 6346391609265000529936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8120705081) (lf 113261375242286) (lf 8120705081) (lf 8120705081)) (node (lf 102762974726248130400632852) (lf 8560117987306438590472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816699) (lf 8560090982201348735014) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 1099005860212703280) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 756688308335345688) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691307167) (lf 123158993305676) (lf 106115691307167) (lf 106115691307167)) (node (lf 14832804045) (lf 846774590507466764) (lf 14832804045) (lf 14832804045))) (node (node (lf 113811198697607) (lf 3244397) (lf 8560172060188781084734) (lf 113811198697607)) (node (lf 61026184060967) (lf 7084369466302363254814) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 1062965521542905892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 7674584206371291693076) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546515) (lf 1144021519950659638) (lf 10671546515) (lf 10671546515)) (node (lf 7852204069) (lf 7600977385056530694184) (lf 7852204069) (lf 7852204069)) (node (lf 8781650092566125297862) (lf 1062924286097981448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 1071946878650023972) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 352291) (lf 92368640737296) (lf 352291) (lf 352291)) (node (lf 1531963) (lf 9371810780636921724982) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 8707800026287440527368) (lf 974871) (lf 974871)) (node (lf 17114603713) (lf 9003074048749571244070) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 8707709972986590625834) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 7379562399781945344016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911211163) (lf 113262180548666) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 936830091722391564) (lf 5973385241) (lf 5973385241))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 8560226096787239862322) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 7600923333064909127704) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356260913) (lf 116009886015530) (lf 35738356260913) (lf 35738356260913)) (node (lf 876611) (lf 1062953972912341004) (lf 876611) (lf 876611))) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071952929991475342) (lf 7600959365160463040542) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128107132035209) (lf 1071972721200316458) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 6936777493816350752788) (lf 15638241449) (lf 15638241449))) (node (node (lf 7969822186296669536392) (lf 13691543628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957911) (lf 918828890037256236) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448525) (lf 6789140484234552836104) (lf 14027448525) (lf 14027448525)) (node (lf 8121131093) (lf 8560136017098110894116) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 1044932977064558640) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 112159850332176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559213) (lf 918839885153534016) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 91262686642188) (lf 1007709) (lf 1007709))) (node (node (lf 42334217707533) (lf 3473749) (lf 8781505964177399201848) (lf 42334217707533)) (node (lf 59927477723179) (lf 113259898847256) (lf 59927477723179) (lf 59927477723179)) (node (lf 1614019) (lf 116009482878988) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8560054940210190172174) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3422724115) (lf 878294296514854936) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 7527046293573482151976) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 1062972119552196658) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 7674728321559367811092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12617728148) (lf 5829855753602429288464) (lf 12617728148) (lf 12617728148)) (node (lf 9076653869361651826838) (lf 9371783754641110941742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206673) (lf 846751500763267080) (lf 15101206673) (lf 15101206673)) (node (lf 1144050111280365750) (lf 8707628905994274553894) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 1062952873400696880) (lf 13355786375)) (node (lf 57728185999397) (lf 7526983234382605828120) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638576082975) (lf 8265069196502723313736) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 1062942977795899404) (lf 1728667) (lf 1728667))) (node (node (lf 96216999387275) (lf 3539297) (lf 9002866895261339729980) (lf 96216999387275)) (node (lf 103365704237220) (lf 92369580261406) (lf 103365704237220) (lf 103365704237220)) (node (lf 8412670170696942895236) (lf 1004396186398179364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 8560145012202737745934) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235077) (lf 13087604776) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623061) (lf 9371783751342576058408) (lf 3825623061) (lf 3825623061)) (node (lf 1695823) (lf 1099005866588143720) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 7674611236765148987428) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 4362330137) (lf 7084261372214724771856) (lf 4362330137) (lf 4362330137)) (node (lf 66524816023577) (lf 9371954891426951331886) (lf 66524816023577) (lf 66524816023577)) (node (lf 134705007206549) (lf 7231970428395444469768) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089087) (lf 7674674288259443916838) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432583) (lf 3522871) (lf 7010591508201761865778) (lf 84122371432583)) (node (lf 1044936279962468516) (lf 6715398552731947221016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 105015911309471) (lf 116562057658446) (lf 105015911309471) (lf 105015911309471)) (node (lf 778319) (lf 1071954575231434764) (lf 778319) (lf 778319))) (node (node (lf 7600842263877932630150) (lf 3211631) (lf 9003074061943710777406) (lf 7600842263877932630150)) (node (lf 34637770743847) (lf 7084387480700872769566) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729796874309) (lf 1098994318561935396) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 7674593213570546450452) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282159239) (lf 102265521111098) (lf 12282159239) (lf 12282159239)) (node (lf 7852236821) (lf 112161460944936) (lf 7852236821) (lf 7852236821)) (node (lf 8781650092016033906830) (lf 639585917098639368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040927441) (lf 7010564478907416199204) (lf 16040927441) (lf 16040927441))) (node (node (lf 1400995) (lf 6715398548333900709904) (lf 1400995) (lf 1400995)) (node (lf 33539064487963) (lf 8265060179407863906358) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777863) (lf 9003074032256896827400) (lf 1777863) (lf 1777863)) (node (lf 3187075) (lf 846770192460939306) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p31635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37541cd8dea8e6345cc6c982411b8607ec156896b1b6e1cc46ea826b04ee46ec6d6914f1bea0e2c8e586f3221e215c42c885b0f1a1e543ff8803100a37ec430884d11ca1b1411180090d421ca46fb82dd1bc2472625683348e6347248b98d9303f6473488787951bf60dcc8e7472f8e5e1cc433351cd92d636dc8e391cb10ae1ffc43091c9239a473e21e8de0a39b0ab41208dc309520cd28e5d1b71b85471e6db91c71b8547264b58db7055a45cc6c981471b8607ec8c283511bf60e2c8dd8dd506e6378416e8d751bee02b4394829510ae21643ff880310c2213402791c7a29e0bb41d68dea809f37540a381fb06ae1e6435d8351008e09046e1804f075a46cc6f5404f871632cc65a8dad043e013c02b80291b0a02d405891c5837a199a8ddd1bb1b6d25ae8b98d93028e370c0fd82d71bc225ac8c283511bf60dcc6ea83e3073637ac24f8c1292d70b5c6f0820d055a051c02382411b8607ec20e842308420a5c14e829f1bd6127c4b586bb0f2a00a46fd804f06e6375413582771b5a37d417986f304460cd48dcc84b122e21824b5cdc31bc237ac24f81fb221e177c6fd83731baa09ac1f18dad05e62f222efc1fb221e37ac0a38047196632d44b591b90986199c2ef87a8a3731afc01482350d7e00a43de817f077d25ae0fd910f028e011c6e18cb3196a09ac1f1839f07420f9c6d6816305e617744b586150d7e13bc0145173a2e636dc8e182d7041a46e28e1c1fb23861a9435386e71bf60dfc6f0841306ae008415451c383f60864008801323860d5c35a82a8a387053c20984211bc20dfc6fd91670cf2071a8d2cd750022370c0fd82c9059a37846fb8413234945ce6e1917322ef0acc6ba5173a2ee0e2c8e191c51bf60de46ea82771bea0a1c135914f1b5a09048e386e30dd245cc6fb8df10a9235d28e3c6f303f60864009802b00960d546ba8df10d6a45e429f85490eb237da8e2c1fb0dce1e5410c801306a9470e14382ad041a470c6ea826b04ee453c6fa91c51bee1ca436182912257215c3ff88f52255471616e91b99bc20dfc8e05177850e09046e19177238646e46ea51c3841a0de48e0cdfb237f1e543d15177a37a37541b883791bc245dc6fd51bd850e46ee1208dc3237309ac13b8dad229e37d43798221109a200c42c91b79aea46d605682b3051d45de1208dc303f61b9c3ca82190026005c015804b230a35d46f8840d015a0acc6f582ed051e215c42c87ff1006218442691771b5a09ac6ea91b389460cd28bbc2210dd61bd48bb86bf1bf215243968df6a36321348d7c91910b121b60fd80110431201e403886ca35b06bc21451ab83f608628d4c4bf00961ba426e51a7897e012c37484dea34b1ccc15451a383f61b7410951a1922e215a8cfc6310341467600c82a68abb180c1df45578aba19442ab519b897e1384014867b233314d42ac5197803613a40b186370a5146563a480c9232723e48c8c8d11041463e317918d8cf2179a8c4d18910ad462e40f8907113546263ff9176a30f052c0df51858f2a0d5a8c1c1fb042146060fd804b0dd208528bfc907108525964b2835f06d237546d082190426370c13b826b12c637d28bec73d01720aa28bdc4131bc12e3e373879506ae004c10c4b3f81661c2c4b282190d4a1b8c15383150f15258e5c78dad0e16093c59f86f305d2258c4b280130056083c6ba89fb22f236dc18a878b0e661d628bcc0ad22ee1ffc425885704420a3c1c5834107ee0d446e65177903603225c7cdad12ca2e3c8bad14f05ea0bdc6c28df901661ce415351738d821b8c6fb8729052245c63a38857122e23d28b7c35106a6004c353821893f735d46c28135021a27ea8b6c6710c5a1a4a8b5c1f700ae0c041114837923e20da8b4c6630aa9040e2fc8839121e231a080c1010032040a8b3c7950f4d45966d08de106f6364a8b1c201035606bc1ab516180a61bcc11149d7839a275a8afc5fd0bf645760d6915b8172199a8acc5fd0bf602c48abc0b50ccd455605987330555454e381872d0eed4546486890f111d244648888a7920a229a8a7cdad1b860bac6db45bb8d0a18cc2dd8692a29b038c8a34da78d0a171c31686149b47093c1218da29b17362c6cb83691b4d362e1b6836b1b15452e0b181c0a2931a142ce85310af1451e0d481d28a2f1a1c89a450f8a2e143c30a5145840210741ab86b50549450e39d82a6a2831f6c3ec86be8a5706cc01445258a5617fc292513f897e178437284e0a27b07ec3748218a27706ac0d68028a27318dc0d0513791aa1c5e48d88bc8e2b1c5c34a8714916b06cc05d454b8a5e152a407c80f116944d6272857ca2671f5c3cc8356a26336a46de82531b8944be39c82aaa25b1eec24b41a385460a9c0d7873b0e7a199a0ccc1a30c06066245bc419016e0aa2213c899123222da212c4270cca1092895c7290e8944a618d823ea24f06d40ea5125878a1114891c341072d44860b581510315447e1a084330705447631583d10f8d446e0ae91178336067404a83ec962f2c5c88b8b3303c6292288bc1e703de279a58bcb17189e0794513463b8c762c5c62781e1154518ee88b8b3303be2b122f6c5c50bda18ec2eb511983520752546ca8d07aa0f245f94a8d95460f14546511783da079c53351158cda19f42c986250d1d444e35c86a52223011c10c510f828e0d52886c1f30411) (ReplayFast.packedGroup 6 0x46141a88dfb07160dcc6ea826b04ee0e6c6d68df5084337ac37982f311d20cd214ac917109508466e181fb03ea07dc0fc8dad1b6e3734108826b1baa0a5410682d71bc20dc41b984a91b2637ec0a391850f2a0a7414f8297083a108c21085de852b07d46d6821104d637540fc8dcd03ee36dc0fd91c31b26011c0a382190d4e1b9c1ab8dfb08260dcc6f0421183ee36dc0fd821103e21b8c16c8212842307e46e681f71b6e07ec15691a5042107c6004843703e237ea002cdc303f6001414a82ad10ce084a365c2cd1ae90a5600281fb052a1b8c109821705ba011c6f08d9306fe0d946fd91bf1b990a5600280091bf610dc0f88db7069237dc365869f1be235d4056854922e20a5234fc1fb00961ba410b469d8d9615243a44437801237ec6fb8dc303f6460410982111be21a8c36e800f008e37d46ba85571b2615244fd836d06f2258c3c58dcd1baa0e748944349801237ec6fb8dc303f61c9439387291bf236dc0f89181042237c400882a71aea155c18a854913f507c66fb8dc303f60b5c6f08d7506e60d9c1bf8dd51b9a364c0238147042e1a9c36e86e9221e0d5c6fa8df10aae0e741cd82970a9236b40f88dea801337dc6e181fb0dce084c10b8013002e00ac02580471aea37c42ab8d930a92002439287270e5237e46db82d71bc20dc41b28dd51b9a1e548c283550d7e107414b839d0dee37ac6d68df503e3093c1798b48801337dc3668549097a1b9c3a388f711f22014405889b104213342e780c9015a36dc16b8de106ca459c6e640059b86090421b8dcd107a00146ea835b06be0d848a287311bc2364c6fd8db7055a082c16e91cb1aea37dc42b88590e521ffc401886111ea213438083350e8e0f1434a86c3044237d41378dac800b20f421b8dcd048209ac13b8dad1bea1bcc002834904161d0c16b82d91bc237dc1b283670d86364c6fd869d03e2002425e869f044637c4425913f0ffe14fc47a87468d3b1a741a1822110961ffc47a874483e3370c13b8df51bc209ac6d686f3048207c4110884b0ffe21aa0f8cdc304ee37d46fb86c31bc209ac6d686f304820e2c1c88deb10d61ffc42588e10d421c9c6fc81f10446015c6c241f1862207c2435c86123911d0e00282771bea09ac6d686f3107a10dc6e682411b6e46ec8e5834310b2200c4268223001221ac6fb86c30e8521ae1358dad04ee37d43798241107a0d246db91cb10b2200c42682230012001c000885b100a239442b87ff103610dc6e691bb0686082c00282dd1bc235d41b283671b2637ec4358df1227e14fc064486b8d8e1a8439587791bf1031609080c48693001413b8df504d636b4379883d086e37341208dc303f625ac00880130056012c10780471aea37c46c984bd0d8e0d941b68de11bf60d246db91bd236a45e41a1885b0a7e15244028df711ca1a843928758869304fc6f886c7097a1bcc4b2873305521d64207853f1bd60e44110884b109a1ffc401889710d613341a485cf0f1a1e9a4b2cdf11aea37dc2ab854912c925ae00282771bea09ac6d686f3107a10dc6e681fb04321b0437186e90dce37dc6f88dfb097a1e3c3a188071b6d23a6432822110a32014427480783f608643748df10dc637dc6e18d750aae152459f89fa8e8725ac394885f0d42203447440059b8600148bb8db6800b0ab413b8df504d636b4379883d086e37341208dc303f645cc0028df90e86086435286c10dc61ba437382a91bee37c46fd82cb0e4e12f43c78de10d42103c4718deb10060e4442682208e8745cc15682771bea09ac6d686f3107a10dc6e682411b8607ec10780471aea364c16682c906da04fc6fb8de11bf61ccc154840f1bd60e443d182210f1a21444038348800b45cc156826b1b5a20f421b8dcd048207ec39c82a7062a0c4c6c28deb00ae0e4410f884b109a1ffc401889711d6200443588e3000a0864015804b008e35d46f88d93015612f409f800c800b09dc6fa826b1b5a1bcc21b8dcd04821b0437186e90dce37dc6f88dfb097a1e3c38886a106921e7c3a18005099945ce1568dc303f6004410c88679aea1b8c1668df6907b10dc6e68dc303f60ba441e82ad0e62375413591751b591cc60fd835f06c2364c3988dfa907b10dc6e681fb094636dc8a7826b04de37546fa835b06be0d846f08d931bf6011c373821905ba35d46fb80ad0d861ca414a88570ffe23d43a387018a7e152489f8df089470ba46e181fb094637ac8a28dd504d636b417b82f51bf2361439c80b30556103c6f083671bf61c040f8cd751bc209046e184b7095a370c3f783ef093206040e58121067a07c44338901107945160fd835b06be0d846f08d931bf60b5c398c0470dce0862380c6e7094637ac6e18cb3196a103c6f0835b06ca37546c9826b04ee0e941d38dad05ee0bd46fc8d850aeb1eac2ee85e10c2a149426080650aea1c0427844a385d2370c0fd82fb05e60be46fc8dad1b0a1ce413580b31baa0a9c1ad82d71bc110de6e181fb22e6364c02381470e62444c10c86a70dc6443c1ab8df7094645ec21b82e9238e0a9c8a280b31bd60be46c2517b856a0b2c443d17b1b6d10de120833510c2218c3ff880310ae221c4b58db7082610dc6f0496b8e520a42251d1731b2607ec023873104321a9c887838b0dce37ec0a383571b8625ac6f08413081a36dc6f591bd094637524b5c373093e)) (q (ReplayFast.packedGroup 6 0x2384471800b015e37e418d8d8490d700146d081f310d50a3e0028da1055e0ba410081f3221e258c6c98df900760c6c1048d85107e02bc48b8857051d23ee0028da10d5e1c0c37e8df91bea1b244b1449f87ee018c47d8d850f2a127c6fd42139b86219c1cf88ef05d200146d0830b082637ac6f082c3042523be1fb839d040200146d088ef11f608dc11f82730e0637d46fc86c912c636dc209841d1bc237ac16182fb0425258e10080051b4207cc15782f10e560a4442d89071086082401d910f1b2523ee1ce88f78402006c1aa48ef87ee0e7410086af0f2a08fc6fd80631b0a127c6db84131009127e0028da10da607cc17782af015e0a3c42d8907108621aa005c72b0dda002a1cfc867073a08040028da106a60d443ca81471bf60e046c94213873e127c42082130669219e6e182011b5a219c17482f5229e0bdc1798d851bf237ac0598739083a0aaa433cdc3000a36840f98867122e20fc44d883510d721ac104439f800a36840f9843105860df46fd8795073e37dc367820922ca00fc6f886e50bc21e9a1cfc2010f2a0e7c0028da103e632cc65a86df11d208248b286d50d92443c6f88df5074212fc02485e10a1e137a474c0051b4221ae01b8d7490cf36b46e1886710d52396055810d0181219e42b884b040200146d081f30716219c1cd821f0d2a1a6c37a8deb0002001c02b8df91b0a226c1048293108236dc48c8739062a02cc43182ab0826378424f8334913700146d08887858a35d2435cdad1b8608040028da110d60d441aa87951bf6221c0028da107ee07cc44d8db708260df46f0489b90ae212c148828f0d36001c111486b90ae370c10080051b42051c6c9889b10d600146d088e5110f0b0c157888691cb0fdc0028da103e60a44472489b800a36840a38857109636b46e181f30d36088c003889b07ee238c472cdb708264592471c1f3055e0a3a44dc0051b42051c6c9820110d70d4c3ca83811bf5219e0028da103e60e2c1ce8dad048608821cfc39f02920d5241ec6d9237d20d60028da10d821b4c8e048219be220462f087aa9017202c6f8480d80d208f2405c0051b420da41b58d931bf6201e024913e900b07f40028da11bc245941b1837d1b9a37ec1ce8795221d002e149800b0d4106e648388ee836f06e40db8028900704846ba4219843203023ffc91910391ff648f89088e97216c428916a8e931ff40064745861a018c15386ad047d1d0e425891710c20cca398c80100191c060e880fa8d9707d4174822104460e4402b8deb0622361219dd1b90675133625e86d10ba213322a8c1fb222115362a8854d0ccd177e4088834842f07ec36e8216886f00d421b45758dc613860fd8216886f048406043fd80ca18521fdc4bf09c10d26034861480131ca40fb80ad0a9200221a3c0630475086640e82139232218a108c1af037d07c6373804f83f6084a004d171052500160fd8211000a0fdc0278219055a07c410b8013068e37ec004918505b20b746e68db707fa37821a3c04f03f607c410b80471b2635d4015801304320ab434f8df1042200141fb836d06fe37346f0835105ae0b748e38db71bee0d24056854923120a4a0f8cd7504320ab402786e303e236dc6fb83490d821a7c6f88039015a15248ca4219809e370c0fd82130dc637dc3658436809f084400283f703f6013c10c8dd50e6237341a38dfb06f2177a1a3c1fb171d08660278211000a0fdc0fd83470dce08640098047230a364c6e683651bc20fec6db84031bd612cc22043fb83f6084400283f70dce086400991851b9a011c6c98d75009600446e182a90e6637dc1668964868f09dc6fa804f042200140fd8dfb068e37342ba8de107f60dfc6db87011b250d1e13b8df50d8a09ac6d686f3009e0904108800503f60d1c1a0836d1b26011c10c86e30dd237dc6f884bd0e0236dc8a7872904421a84426891911c51c068898047042200141fb81fb055245cc4034575809e084400283f70aea128a2efcd93008e051c10c86a706ad15d60278211000a0fdc1f18440894707ec8b7404f842200140fd82ad094636dc2ba8dcd009e37541358277229e37d41fd8de105ba35d46fb80ad0e521b0c895829287f70fdc1fd8deb07360d4c1a88795028e37ec1bf8d92809f15d46e68211000a0fdc0fd804f1bee0b746f0837106e6364c6fd8421828e4612027c3c30aea37342518db7055a084400283f703f61ca42108de11aea02b42ef8dfb06f2364c0a38351238e0a4c42b88590ffe200c430884d009d177e2ba8dcd041a46fa2bac4a31b6e0ab4108800506820ff46f082dd1aea37dc05687290bbe37541b08dfb06be364c10882ad094600141a08db707fa37846ba80ad05ba37dc39484031bd6082c1068dc303f632cc65a87010e8609bc6fa86c30e8e23d43ff885705260bbc1788d851bf2018c381912907660ed42ba47439b6e1ca41208dad229e0a4c42b88590ffe200c47a884d04421a543a345df9b6e090413582771b5a453c6fa86f3044246c414944a384160ab41208211000a0b6416b8df71bc235d42108dcd06ca451425183670682364c6ea8dfb04d609dc3808dad1bea1bcc11086c310aa1d2c254c80d11f510861088005086609041fb8dc303f612a40a38d9306fe0dc46fd8dd50f2a09ac13b83531b5a37d41c5839b084112a61088005086609041fb8dc303f6) (ReplayFast.packedGroup 6 0x5740ba8631033946ee3298655085120ce3458832a36f033409851b5812e44e28d8c7171215469689d81c0a33b022c03f8028a32b0f5c258518f87ae46363cf87c6a313171c8c748839236220a8bdc5c5098e174a3fec7fd072d21de48f887690b719e442d51798f8e1ff63fe8876a2ef221c48448c5923e23142fc51758f6a1ee435f51738b8e4632449c895112545c631a86850cea16fc349516d924a22ce48288b2a2471ec41e59122a2d71a2c243912688fb450423e514f88da453621d84baa28b06a44eb48578b96199a23ec47d085210ac1a588569bf3010403f913b038937de07780289be316ac2be4db78d1611c48934b498b8e2d226d6c6730b6a1a4a6c2c39710f7243c43d4831921e20c2402c805123935d63b78576996b1a2423d911899671f543e986be967f172c3e9879a94831a243eb84870fe1179e2e385e691b719ec2d085310aa9178e2e385e2814f237446d40a5814a003c05349fb8ec61da435f49ed87920e5a4ebc68b08ea05f40ea48f583520712474c17b229922f60d980dd03a521fe44a887e9043208445e48a38e660a9a44dc8d3110f247c48e486b8d021ecc22887e290b705740e148598d021ecc23487e290af0a8435f484f82b60554014484b89ca14a2421c341070520ee48d88a2906711fc0be91269043246c490481d82e20672408c8dd107520363e3880b91b623744894805923e222a401c171224d1b3e342916c841300fc10446cb8c5e19e42f246998cee133c2f2454d80f2143e425891710250d1638387050c290ce60fe870710190cce0fe83ed0756185438389fa85231ad435c814b06ad02be0028da11b86221c057420791ba20ca057c0af1006370a057cdc3015e37ac25383451b8602bc6f582e9001637340028da103e6143c6c282071b5a0c6c1868df91b6e1cac14888591232218c19c42078722090c1998865120e081c2a6450f9b8602bc6f582e9001637340028da103e6143c6d683910486015c19991b9043d143e28786991baa370c057800b1b9a00146d081f3196a1b2c483884306d20dac6c98dfb100237c436a803f0412096c3678df490031b9440846cf84e61b641f687ab0f460eac3be916d0f261fc43fd46cb9b860ba443283388d33002c6e6800506ba3682287c00b1b9a00146d0836306ba378425c8dd4868b370c0578deb001637340028da107f2378434c82571baa12e40578deb001637342018db7068a0c346e180051b4235d41628d85021a00dc174850f0672218c48c881d11c9143e0028da1015e0d146f5800b1b9a100c6db830d026a370c6ba82c51b0a043434c824104ae375412d8df50dfa1b2c187844908960fb46fb86fd1aea32cc65a83a90756143c6f885570a92278c3678a408a1f1b6c28787228d9f1fc433281da8d9736146f5800b1b9a100c6db81ff07f237841fb8cb50e660b6c45b82a9003208f41d481db13ad1a666e180af1bd6002c6e684031b6e0d141868d851aea04340028da1006e0b1409a83f91bc207cc34c82090d9e1b241ae8df71bea375416d827313d91a666e180af1bd6002c6e684031b6e0d141868d851aea04340028da1058a0ba4420891910c60cda1a2c0af1bd6002c6e684031b6e370c17480051b4207cc6d6839104860d146c283151bf21bd4110884b122e20fc6ba80051b42090c0058dcd03e60b1401b820906d20dac36086d51b2620846fd43459b8600146d08dad0486002c6e680af1bd60e4417481f300ae087c425884d122e246441f880111360d146ba80370156082434c800c840f1a540f9884f040e088220bc6af0f450c6635a87a2815f02bc12080051b42370c12b82431baa36b41d1880509660fb2057c00b1b9a00146d081f3082e36b41858319062e370c6db8df91b0a0abc057885b120e210c1b4836b1b2637ec43586c10daa20822a6c1f31086213c1048001043d105e20b8db705d200146d081f30a9a370c4748d75015a0484060881f1036241c48b884310ae082434b82928a9b105c6db80051b420abc6e14417801637340028da10626370c6fc86f50d96212c48b88f5107e221c6fc800b1b9a00146d081f306c60d746f08dd5081e12cc20b8df70d9e1c9c3a382090a7e00fc405441785b61102005d14f001637540028da1082e45ac6db4417a28a2cfc6f58dc305da0fdc20b84151b8600146d082af0016375412b81f306ea0ddc6c98dfb11d21534104883f122e215c8db516f8dbe1d622a6c0051b4232cc65a854c967f002c6ea80051b42103459f513f816e199a2a6c6d50d9e37c46fb80490a9a44fa8b5c413167d45963818739233a08fa8a7c00b1baa00146d0837506ee364c6fd842184021082057c72b060e02bc1495145801637540028b3f1b4144ae0308614a223051c1a8c20106a12e3e057830105252d2633885e6967f0dbc6f049fb80d208ea4b5c16312cb19e40e2469b8d361d1a4b1d1a1107d23ee100879906a92276468889c91df041c06048e384021a9c1aa48e18d4e219e35a8758906b1b7c3d1449f8db21e8a1cfc4e900510a3e05680c8842712f42e884ca8017370c0028da10016090c6d68241073a080412d8df50dfa08f40338069003632cc65a83550d4e1e5c30a83f10c6e1c8a005cdc3040200146d081f310ce0e741cf83f711de0ba41098db7055e127c47d823d04e620d46fa828f0f1a21ac41f891710ae))) (q (q (ReplayFast.packedGroup 6 0x47ac8e652b189ca169429452af81360f9c0ba913889ab13540b086ca923b247446952ad8dfa08fa955c5b702694aa6008809ea54f02cc014474581661d12952c4f911894a8e3e884610fc54a861af8408a53f130c333529d89ee1f2294dc4c50aa94a662ff8576a52f1ebc3e35295844e09fa396c72d0d7d4a4e350889d09914a463eb8428a51f462c264528d8cf6199a945c89f10914a2637084dc836706cc07881d2a50f13c430a528581a24872941c5d323621f0a940c63524ff19cc93ec5b30d2549ee3c987a2a4f30f2c3e352778fae1fc293ac4e50aed49ce0ba81a0a4e305cc0cd526f81360662936c097033149ae2db8558a4d31804309819aa4cf198c2ac526589c6447a90ac66b0c32163c2639214a4c719ec46d853124c3137c3708558a4bf03bc0798028912b018c44a51cb8e1a472a92ec67b2425496e04a8198a4b305c445e88e9109d495e1a5879aa4ab1c842de8525050a0124929c6e907f549460b89146a49f193c0e1524d8c26068246cc8b311b1492e0b881a0a40305cc900524980ba09fa923c48d03a949168e085d6a48705ac1e4818aa45348a449252418ee21fc291fc0f5228d48f633a81c4a4771c5c2eb523982fa1eec24683baa46f08b43de8708a46b1eec24687f0a467016404f46258c4a05448cd52318bee1f1a917c0450aad48b632387e0a4571afc29b87650aed48a64598568a44f21648bb911ca44b010404f47498e9220fa454c8a90ba5488e3e892218f5e1f8a8e4c3d12391487e29a8554a43b138c2b3521b808a136a2ddc6750b7505e60bf8178a26f44dc2e952198cf646928cdc66b0f3e466a90bc56b22da1f9290ac5d50e2e2354347521383520702908c1770051483e0e981b5092548363019146a4171b9426e51dfa362174a3d5c5310aed1e963d586a70f49477633a8692a3b31b24886519b8d1e44dc2eb51978352459633c81c08c9705dc0a644018802192a8b0c7170ba944f600686a0a253089c1915121809644f288fc52f0ac9446e02484dc9be3089c1db4da3814635d602080450bc92e3e0bf891f80be185248dc0470bd105e60bc8028923301248cd49178c624772487c631223524360079196834707fc0d149078c6e4762004c2c1001124161e2911e8c3f187c890490386fe477a480c5a51ae923f63438df084131b54104474583fe1d12479c1f5171d239e0ff916491bb09346d148d184aa458210fc1f5043d22560fe9128844707d4111422183ea0882149c1f70525132625e84c8899712f426545d98b8a17622b3c67f0acd175e2e285d68ba717142e9468f8cfa1a3a3f1c6810fc5073e34181ce8fcb1a043f247e18d021f822b6c67f0ad915ae33f856a8acb19fc2b245698cfe15a243ac89510e920ae46e882a902b241c40a473192321cc244cc9191131210648c88409157241445548c7921e231a467c90f1219232648d88c88283246c0a04871923621c2325c91f0c95220648f88809113222448148cd911223ca44fc889113d22e646888b890532344414481791a2205a416c90110591d2648b87489197245c47e4825922e2092350c8e70d41192e466864a9193233c32545f9919217e2463c8c70bf120ae46585f8828320ac0a052098de608960fa8224a40f107415286b5054648160108356a40706a48e9c17103a91f9e34087e6a23b1ec488e4dad8d0a36b28e8c63723a546162d291d08d97171c36544cd807a13321a3c1fd068d23a634588e8a28f1a2c8a3515583fe45528a1c201230944ce0ff9142a25f08048994dcd83fe44ba26cc4bf09b1137e25f84de8f37172c3cd48b783fe22da0a6c5cd029908560fd8214847b07f411e423f83fa08fa151c1ff05451a4e3428692847707f411d423983fa08e211bc1fd046d17ae2e385ea8bcb171c2f245e98b8e17a229ec4c30a79136e25f84da89bb12fc26e45798d0e15e2278c4c109e10aae0ff82aa854b07fc15242a983fe0aa2153c1ff054d15ee343857a8aef1a1c2bb457d8d0e15f22bfc6870afd1fc634487f09b4300146d0400b801637321abc20106ad0d66100835886ab08041aa435384020d4a887c201221d076634581d883a71a2c0e941d58d1607522d6c6330b592cfe3da8b3ea2fb07fc8be52018052213c0b7819aa3ff19d434286330b721a4a8fec0450aa947ee0a781c083b71a2c0ed51198d1644628fcc653038547de0a791f58cf607028f9c041014647c600d8162a3df14c42ac51ed81d206d424181d78d16075a8f5d1770f8d47a6344817d091a44628f3c7890275479633c81610381478e309819ca3c31a1c2728614a3bf0de41c08f8aa3bb06740d08157233922f634588bc9153131429145ad8d0a16b241dc4e30a96142441d88a8a3b7037407180288b5b19cc2d68692a3b316f404b819b23af184429445538ce616742a95151a2a212c28eac8930961229648788a4a3a705c404b819aa3a31dcc40451cf8f96242448ec91f0d0224743f151cd8fa21a0422e87b30fc5472e1e791c98f621f2a89ac8ad1141202634580f9226917562e285d4801b00344688808a38f0664898c19b02ea0fb26bac4e51ae9230646e88c0915b247c45648a383fe228a34cc5c70d31142e386862700e6138c2c5850a9007121c3448802a24f1a2c89342699f9a09a489851c3843a0e628e0d1b10f8d0ee62988666876f0edc30983b8a37b) (ReplayFast.packedGroup 6 0x230c2ef83c303c21c5c8f5818b00da242c57d91190c06184431287cd0b021c2c283852917f947ae0b2816b22322bea52cca8b07d20f8c1e193030fea47aa4e2ca5903ca2712962cf0106a14afe35a87a69a8702646a151878f5e4b52545c3e900aa0f8c8c38a8aa56f0d941cb5187a30e11ec971518787864adc23892e2952305b443fd1cd10fe4afa545c05515160fa41f18ac303c207ac5988a4703523c040eb80e901ba06fc21f843b174a0a8c1a88a90842308446484f01836205dc0ea421195164c0402a8a8b07d20f8c5658c0f02a24b140d48c2b06824c1425981d503ae05dc1a88f2103d6116452780e917c101563fc8c970ff2323478093070ff22a2c1f483e3048201549859307151609041f183e90ff23c0402a82108f9316f409d42118422309a02ac7a502a213f41e183f70f924c2459a8c0b00aa461c1a853098f3e12cc79e8c0b08b62cd2780c7f907c6302c78087b1260e05441f487f909fa2a2c1e19308a61710ec61353098f3e309c922866907093c0698381510f3e1fe454583e307ee0d043d28f2706a60d440a486af0d6a006c01081b103aa11dc78d823f05563c0478782eb17b9192e0d8864aa60f0fa43fc8ac690fb116c43e5305835206fa43ec16d1056069c43e8811039d4c0e5459301835e10ec0df52ff8352070a97ec2c505a63c6297dca8f06822a6297cc71300f24bde40b88f0a5cb018c11f52438362199a2b4c52f0ad148460bd9210a24703a40eb4aab8c3a189c55549b188ee03a40ec49ad85ce455416f484381f2075a415c16d25c91d260d5853d0ccd11e60d58350870b06bc21d81c2828310fc17340d583c22a3a02ac5c502da1a0c3d892f7135a2b1c4d88c270f3e0d040d3845b2246426443c887d08f221c438b8141040e20444158bdd10860e142ec9243039e0354104803300aa1d2297bc66b02da1e7c2eb88bb10ee078454c92e588b6448a960c1eb13d14a96408818b039e01b48db43838bae4b0c1c1500d9ce60ae48044a919846301c5ec8341152136168bf881e95171fd45454a9188b20a248064a8b95220fa41f183c3151636126a1c7210b7a1492545ca8b0d1a1e941f18a9122220fa40a783c3256e187494e8d4317da30b454c816b0f3e1a0492284f90cde4b0460c4d439a864a763d887af1821350e8f5879f0c3a49143e3863f1212242c43b88870e2e17642628d4303524a746088b3d068205ac22d8396a53b1f8c8e6846315f52a2e1f18a9107d2053c1e192a509fa2a2c3d892b7253a309a952c3e307d2053c54883c30f9206a427e92b725ca326c3cf87d125494b9633592e4a5d32c2454c92e783c2309a968c1e116791f2697487c90f624b423e4c7c925ce308a968d2e925a24adc9738b34a5d34adc60592e78cd64b9a968c16d08b64ba431f92f712461f8c96852f790f6448a96dd2db25f24bdc7ff82cf1ca14be615782c50586395a97bc2b70572399a96dd2db1ed638a415e8f54a5b74b6c71382c91eb54b6e15982b11c5d489e15782c51cc147c600791f097d3011c564c6e723552b065648b3703ba293254ac0110042058a545cbef0f5e2fa23e4d2db15822fac54a8c21160a30a43cf8a8b244d13f63118ac089f3171427c88bb11861c5c46285df1216062c27e87c897d32fac5f4929d8f3e4b52417c04907f517b6076813889f317142f685d909f2062c41785df118a245494e44f989f2141446289090f914bd643d892323992b0630e862b15811bee33785d68df31bec37c8614a5e719ac2eb4843886a210a57cc6e70f4d2a2e31f924483ef07dc1578208923b24743474a0d95162be40ee8a0c942f2c1454a81dd142d4b56335924496672ccc96a52f1828e058a977c61d25db1e7c3379244a5d7131c2ea52dd8c3a4b72974d2e7191a4b8e56192df83c22cc2548c3e9035e10ec0e286750cd21fd40a783e3078612dc8dd910f028e1abc0b1800f0082011c54892df25c64b9e30e92e5a5ca1ec496e52e58c3a30443cf87af24894b8e6468a47158604c409d81e10f122cc414080e9047d4b7e64883e9035e10ec0e2814702c6010433d814f25be293c63d813b242a16f463552df8cea325a548c3e907c619d433487f5029e0f0c54892df03d6325a96fc3e915952a4696f8ac70c462a4496e8ac2a5c31f1c405c80b0d1d2a463d787b115214b7e31581eb25b6323496ec79f24894b6e3d787b118194b6656392d783ca29a2599cb3314ce07945624b3383d6077459952d5939e279c0f08a48a5a71e5c88752d1992a19ac64d5133885244cc21252cf80220a9a966c1af259710ec0e252c9992e4b1e56592c583c22ce284ec67b038921fe43f89289b0b36145654d438b8a18749528c11159e30b43d8816b223a0d0492289091226350c84e866b0cde23141038c9b18fa490c2d684f918dd4a9630e87af248a1f1c335866f1212242c48988870e2e081c3f185d9110e1a042e291eb254a4734921816b2582231427c8c18a54b110c3408bed1816300423185ad15f62ff40ea8165254a062a961c8c110e54b0661385ad18394afe22e9122a57b1e7c60352bb8f3e2b0a8fcc66523f14ae68bb91cca3d72a3c5658acf15321ec430e879f23d536166078c9d1856473422e816b06821ecc6c252b79586301c64a8c91184605ac3d891cd08ba0d046c2cd8512454ad68d78862a567199432981c0a3d7)) (q (ReplayFast.packedGroup 6 0x4f463d785dea79f16c42aa4d999e3a3ccc1ae8efc91bb16f49e242479b32091c46e8f5304b236ba9e6c4bf098218dc29353cb8406285c16882b6a7934f1c80d82c71ff94f1e15782bb20a14ef60a88f3293331eec9de498f933216142c7898e933326642c4898c9b3718c46cd53c5897e130404b86370a454f0e7328e8d056a39529e0c5bd0139091e6cc8dc51ee6091c7e653bf8cf217929dec1750c294eee0f08946a77310341ab53b781c214e42bc53618c321a3a203c6710bc91016203864908094ae6059873926c1472631592b923914ed62c88c348edb07944e347678eda1d9c35f53b3808e071a560cac113a707940f089d2943b287422d8a1292df25bc4b886bea763314458c81e115494ebe0f08a6ea75b2eac3af8ba2a757034c59748d18e7e1afa0fac1f511a1329602e809c84c3329413053a983fe0aa435b8028a74f349c1668d4ca74b0e8c24c53a387464ad637e82389a5b1a2434287fa99eb1b7413c8043042932e615992b4973315245cc4ca5994a32e412c8cf4994b096c6524cad88e612ea130cce3195a098469653a18dfa08f29cfc05d00b20c7a589cb13098e2c329c4c9eb08922872683d389163534162318be699b7336c6938ce3048a341266dd39f19b6095c683539f8496090c67540098d9a00229cec05d047930563458d09182a11ac2308afe982b1a243458b1b08be3052652c26719494e1603182369a134e14684539b88d63052653cca71a0a32b41238ce2994f329c121824d1949329e653825919b52f165e280d114054e6639387469a131a243458d09177e115c5734d098d121a2c224844b15e532be1ca8d09195e349c122825d273134261ca824119c633ac125826319b634246524caf8482090c12b82591a0e3424657539984820e546828d0919594e5e02e823aa72b017411b4d0980ba1bf411d440188024e5466d825b1a114e56127824319e910066718d2d049234121ffc3ff08014e4e22b845108962bd25b6c46316d94e462258ae0a71f11a422e8afea71b1a243458bb715d2118c5e5538b80a64dca9c4c45b18294e1e381823a871f0e3c11053858d121a2c22a8453088e2c2a112c05304494e0e2838712a7030164082537f8e560a4a9bec6ed0e254dee2f0882ea6f3015c1849372a6ef161448e4ad1968a2d3c2318ad0a6eb115c5af53738dea088a9b8c0b31b994dbe3898a75919a215252ac9c115b629540f589d4938329d40f081e5138129d653a81dd13e94db63818346a6d7048495a4d4980c604121cac3951a92349c12d8ceaa2030dc41ba8fa4872b0e54696825f19c50e5612b826519e90c161ca906720120c1483d45f79f32435412d9054872b0e5488082f120490e5617682fb20690e4e1ca85f707254da612d82611b794d9e059830d054d030e01c84c92316030a52cc6ed14b14ad605692b494b31b2452c9365806e44329b1c51523514ad639582f1066e4ad4149469b80ae1a6a9b0c315054d1a6e37982f5066e46e411146958d2a1a6a9afc89f10314d7605682eb05254d6e23b9122a6b318d46d647e58ebe1f929abc4e30b12159a9aad3511e5e3e441b49082a6a70dd41af8f66a6a34d4479183751f054d461ae835f1ded4d3e9a7837506be3e129a7cf9506d2421a9a6c05b031a38728ecc76b09d615da28dc51b0db6011426f4f35855a3c5c79a8f4305ba3bdc70f803704b647620a2c6210b121a3a058c145016200a29a5c5ab0f154d260be847503b117be49289271166029c2b285ef0d1d4d1e318808b02be066a9a2c15d22c94ce67338f6b05a6417a989c0450db6146c26e4a6d87b60f2c1ee8a6c9b531ebc9894d9b82ba17926cccd9b04b6093c1338d989b37366c13082491b51366e99c8d9a9f3f3de41678e729eb73d6c7cf8e97058a41727adcf5b1cde0b0c71b4f5b859e0b247b94e1d8082028a50bca171c3a395c15d8e2e9c3b0b047ad4a179d323e8415c901e856f0adc15e82cf1ec50ade72f82b71c7100ee01d803f006e38724e2ca17138a07ac0f089dc9eb70b4c7ad534380aa0fc299dc2b31ce9230e187933a90eb230c43a8388a68338ec7da82cd1ef14cfe8be8739116e199a99ec80b0f954cee39c82a4a67309547a64879834e20ac22d887894ff0f2c1ee8a7e9e3b3c7499c8f8906f23bb299cc37706ea3c9a78ed0891e3a0e047bd5337a66e38ac1578e62a66f0ae41598f66a66b394c7fd82c51ead4cce371804e90f321e44418404912b1c0c44a53318cda1a3a997c6ab0d7a1e8a996c6a90d761e8a995c47b23b54ca6336858f0d1d4c9e07a80f100514c9602385eaa647011c02585e48f7308fc3dc87030fe14c8633c85e2a63f19e41c2531d835e071298dc795106937de7809197223206a40eb816102f637da98cc7a30dca179298bc6530caa10aa98ac5bd23514c4e3e391770fc14c461a2823ea61f14e4014530d8afa15ec308866303b51a66317869889f713ec46241c98cf205840e4530b8cf223d28edcf0123b54c2689d8964a3b7476c295cf0103b2075c0bd852aa60f037c0728028a60b06b40d59303811a020401441bf837e19540e452e381321f228f5c6a706a52a2e2d580eb026d29663898625919a21220e1c67b0385177e3e8891c842306d40eb405584222a2c3cf8a5902a201541f487f909fa19ac2eb8717121612dc1f1911d09fa1e7c33581510bae) (ReplayFast.packedGroup 6 0x4c0633c86669e570e1456383851e56302a93cc1dd14953cae3fa880b037e18ac218843b174e326c61383dd0f5e1f440d38463244224844918883119e102420587c705120db45ee84b908e63caa88ec77301da15ea88ac3dd27f91f3698c91728cfb08ac014456381660c8a1c2c67d070a29a43d886230cda0f443e693fd222a4474347856311a544762c78b248f9b0f443d893fd222a1f3488e879d23122cc23e6c9090ac7221c3fa87cc870b19f431181e1070a158c998858f1561158e1e587b111a6235c43b88cf1056232454c931f15850e1631194750b7a49e4a30890910ee20ac3fa8a99159e0e143288562a4f31e748c492ba90b31ec43119278906f163c2c989c88f9b2c248e68b3c8ac711a40b687b1106e221c9c788590fce19243ad81cf24ea158c55f467d8f9a29a43e6867d0c4619b429f8afb07ba2c942c786cb0d1e234c46b8887119e1fd488a8b31167a2c2433c87af25461f1c3e58af10f3a1c2c38685eb15be46a4924c3e32529445698f8b308f9b19f4311866d03c21f3433c83851562163c34788d3110e2a643fa947b159d20369248284901710fc0df47cd95622b0c365c6230cda519233ec67d14d219f457d93010b8e135431791890d9612fc26987f5101a16f41ee879d0c4619b43d18b3d0f9a1ebc59787c70b0a202a406d30123121fd43ce83dd0c4627a459e91150f5e2032980c7f516620f749fe87af167919f6a3c85bd01aa078433e85c709aa18bc8c486cb263e12fc26987f50c4619b454c87a3159e118c3e887cd0f5e24742c28abe8f9b1edc35e93b68cfb4c04a3e8acf0a831ebc311866d0cfa2a6456192bb034e118c3e8946d123a248438b85410f9951f63ef9476a8f7118ca36547983c251d2a3bc7f5159d51d60f289d08a8315042e9547388c22472a38c74f0d7d1576300855ca493492404f546fa4421f44584546da44207843e88a9893b7118c91149c393b607844e154198b4a5062a35c7d128d3164c48e5467a4b24742a32c79f226d518e0759146a55f4abc898482f8dc220baa30c7b124f1517e02e80a0a26f163c26391370d1d517633c9392a76f13948f093b702f1516e37387a28a1b1c34286545982ba06faa2bd1a90bd550461e59410a8ab18c4a0254538f3e175aa28c0830a51513e1f1914ea89b08ac14149c1848e2702a25c15d285251266ba819aa72706bc21e81c497df113c2248bee95fb4e4c57e8b0aa88f003c00880fa909718cc2d1884aa88b05640b08028a8871c6c38f8cb2a8831dc42458322a87f1ec43d78bf6a87b2c646238a2917ea304c068887ca8771e7c6265439963250de55281dd145150d60d681c4a867406c3e09032a8630aa435291aaa85f13042e486148e9300842e68748a3bf18748ef542d8f121e1c83a542b9662079c64654299b3618c49059404a403180c90051178c02184c3dd911690eb21d437d50c79d0e430c86285470f06431aa13ce730ba23852801d003059a0acc8145003a0d60b0480154258d4a1ab4391414d82de05328f1c60123c544c631b8097226249b22f6c5ab0bd9508e3d791c0a843388470882c71c294f9610081fd0779257e0ba895f034142ae09b878106413c5682c90610ba23c5282bd0ab095612942579056a1574f9482484ad21554f9625384a1208d4f3604b93e527992bf62248afca83f12143b89276a83b18dc0cd819d01360fb28c6d18d2837079c0f789e8a31b2cd40f18a4a919318748c648a99242220c20447cd8b8a19bc464407d8c3a1e7c97687c7029e242c0cd87170c2222a203dc07b000201f23e2c7c50be21f32a0cc77324e9505e4849415910e4fcaa09c7e722da15a28efd1df0f9950463d8917910554d1e6cd9405268e482aa07c175012a50361f381a0a817255c4ac8028a81305cc043819aa80f05740e051c18c4e19bc263879f238150160ae9172a24f120c8935403984e21fc60552bf8d4a4afaa00c7bb0f6a0d529ffc6330b461a4a9fec62b02a24bb29fdca6903c627429fcc5ff0d254fde0be848922314e3e3408887118a190c910538d8b521a4c2ff86030af2198c0e952eb8cde4baa57ec44508962bf29b4d36903c6079c4e6536994ca07bc4df469b849e1a6a8c3c623230d21e61a08878a337188c8cd445188a24e3a60acc1527194d76159935ca6c3097c9b4510186f24402935c67b24d5187e1e4861ea48f19ac9b04c1585d23052555c62b1555487e33d921e920305f492342098d1224020f9c1f30411239e18788e6a7eb05c46db44078c5a101a9f9c7d108964882987c57d0af613b498751c1a382174a2b2c58909c615929f8c1b503a54f5625f86bb0d5219e49ea53ef8a5e4d5a891c1a922454fb60d4935aa7d710fc171495f8c020ef246dc95f087e236c0df53e9a3ce0a0a4afc95f11b6496a4afc4bf1b364f944dc86a90d761ea49f1895f0d52005c8d593e787b617da9f2c6b10d52237439153e38f3e26a246dc14f097e366c46d89a8a7c312fc261867b0b6e155246dc8db0cd626463fc89b291b7264425f89b90f3e175c38b88d50ff226cc9b08581278a265490a81451342236c4d249918c32187430d89ab23fe26429efc787026d4f763c3813aa7b71aec35487a89b3719e46cd4553897e130c2a946718c5a19c42f153d9897e1aec354862d0ce24f529ebc4bf0d761aa431893d58f46178a9e9c7dd0ccd)))) (q (q (q (ReplayFast.packedGroup 6 0x356c86581911be6141c88185ab20da129c25690fb10ea439c3f58203037606f422092ed0262199c39e80b30a7908ae9e980e1226203849e9853f045652ba88bc3d7222e302aa57d4ad191a0f5c88b8c0b296a4906633866f098e52bc5c451178f624704633422ba22e0f5c6cd86790c6250149a39429268a46a43ce841702ca05d40b98d75034a19940d7819904560fb409880cd039e20e446787c50e160a0411f8317248144c68988721120d52d61f3925aa96744ec9a254b181c21feaa57c70d23bd52b63cf8c8ca95719e4318944aa7fb233c4645283921223228e7c61d250510263d781a708c61f448e792211242248c44188cf0f860dcc1b08408a7a703849e993fd039652949fd94ab27fa526495d54aba7fa16ec5588627294a1fcc56794990f5e2b0c33784c70ba61c5c48583d70f8d52a639e853c8a97161c2a554a78b0e159a942c5910a5e4a12a52d3fd1549528e33a9392a94318b45a445a38c6613942d18522873f13041cf53fd83be4ff2a4fc4c71845122e3dd848b0fe152763b9878aa883089ca2053fd87ba072c9fe549b8b721c843c553fda8721fcc62b94990f5e4ff462654998b7e1b3a8add15b03452fae3d883cd0f8d08ae2248bea80d701ac01440e781c23142035c1790456020407384ed00d5525e45988bea7a703849e94beb889e2faaa4ac60327a9524e352875305560b829eed1630381105e3518416a7af42d41bd8f98a7a72b1c0ef8c50a5db4f7417040e18ff2038295bc6b10d761efca1751a58d761adc26193d29e83130c29c884e8ffb187492240e1a34a32343cf87a50cde18749eb80e10fea326c3d792b70ffa053c92286fb079622ec6058887229e12ec613844324451ff63d791a50f4a32349eb80e10ffa3d0295bc7af0f3e18741e183e5096e23249768c0b121205b42348877256e437a3fec6370f5e1e7c30e8199013606745c4816502ea0f6c60588c925da42d423487fc9e8332343cf87a50a7e522c63384c72382439c1b88f40a92305d41df47fd86ca1ff2a47c05901f54f5e8d287a5087e10ec25a93d7191a2e9c52580bf0f3e1fd46138c9b08c63a82a46c3bf076e1edc1ab53d7896a12e48d287a5087603846468c2727ae1fd464d53d78f3e18743e88463218248841ed892117121c5c92d814f0df51f2604b87c8a34b14fc070815d0c62523426a94091b3618c4a0286e502ba19e49eb87a30d7a4692a46c15d1b3650a4a2c804509720662929c04b24a5522e26d8049037d52263cf8a46a39f1ebc3e88463239d521e02384e0a2ab0c448aa5485808e4a92a41c6a50d4e1f72a40c14706ad51fe1628e98a8fb08dc11c8067068951ee28a8d7509b951de3158167031551d605c82aaa71f45f433352cd8e660aa26cac1fb03fe0b7a5aacb5508c6116c6064b55985211a45f543859b2a0e12539d279158d17b62f6938e87c329cc1f083d116a908c611883c0951319d49664a7394e60f3c54453e58c02180c1dd467d8c0618041de93e50cf91e4e3c987dc86331a9418c40e183961fe4070546f8cea51b621f931ca8cb03442b354578f261f74352927a943b2874231846914154d3e02c809ca6331ec43d78b5a9b2b06140c48d949bb34d3c7988efb06ba3c921d8c3b1075e1852631c5fd0ccd25963ca945a8bdb1b7c37085ea870b3cc40c18dd8864b18743138c6281c30e141928b3514d203844b287b10bd94a8e29785850ebe17bc3f3496582d62c2443f931881c303843fa8b3d0f5e17b62f681af08762592070d2c126321ebc07085eda22a2cc2070d31915f6188c33680e10d1e234c44388ad0f5e255c4ac8b0928de1f4495184430fc22bc43ad9457027617b409885bd165e03349f78b24a8af51441918137044e08c42de8e1ca8a3016406f944481c316042c7858512ae25645928b2f027604dc04180e0a6331fd459e45418e660a92192c385064a4c642a0843b029e07840d787b107964bbc4b28ac28a830e142a09318a807161499852558132495298ccac7070a0c9498c81af08760f443d8814f25de500a98cd31906494a9637191aa8f9701541414325864a07845478385064a07842a0814f28ee1ebc21d914f07860f8c97794750c4619b44a5894914f22b0c0b09309254a1a3c46b88cf0f961c2c3868ab10b7a18bc2749450a54b16042c78585254915060f08540a54b2ac455f80e7010604e22a0c7f51292252c54c86230cda2b3ca3a87af0a82118c3e8891d0b02161409d8137157e0164070c0e128892f7e0768136864b2b1c3fa838517be06bc21d8c9b0f5e0c9495283c327fa500e4b28c8c864b302c3d7846d289e453c1e18bdd17124ff42358c8d0cf205849c98ba723060c941028f6ca76f06bc4b250ab8d4613825efc7f517be49e2795c6e709c12f7e7958c2702ce18ac0a781a721564a941e193b719361f445ef9220a76f118c64d52a5995a302a855c1a70862302c64d847308c61f449108921124e220c408840b039e0a1c06690aa9e57309c5dc814f034e059c3158c9b17ba0f743d792a31246249c41888110316073c03680cd01ae04e42d58c8297bf248c493883125492ee65ef846308d62ee25efcc2908be2f7a1c2c385166a3cac1c293b72631462633c918928ad1e8636f87a0a76f2b1c1e887b127fa4c7c646538fa31213742f5531982da0e2c3fa940319353cae1c28f2b1669) (ReplayFast.packedGroup 6 0x9f2931c88308152f062c78bc0a4831b841fd523b87ba0f6c53751318b7644c28e7d15b016e0a9a898c5b5213a198c930444f889e490210fc3372372087a5f7c88910a92436224937491fb179490585e6918303845bd48758d3e0b9a3e2c047230516862d092628d071e7c91d462d8f6221d441544fb826204ec06685810acd13d630e879f2821134622b8bee826709349c540e7808e3caa03ec0e70c5a2a9403e94cd18a101f6073807d17ea1ec40b69405189a18742e286830cd604cc61b943b2966518427a8b4909f624221cfc0ed0ee623f2099c0e700fa2fd43d89405189a18743168aa5287652cc898814f25a901f607394050c5a2a940998635281e2dac6269359188219bc2df87f318ae1ebc03e8c37098e1c34a1d91ce80fb19bc0ba8097236a0f0c03e41338c5a039c552940518a23134335861d026630dca1d86cb188216dc33d94d116d649f448980a7118205142988c468267313433581750c3a26244c580970c6e16f48da819b078650ec0a7815b02aa175c8cd91870e2e315c48586890f8a1c2c29485252562243430284e7073e311c89d85850266310405a867b09a2534aa02c62d01ce2a94a02868d299b4d64a5ec0e11881501631680e7154a31443188989131619e493894052206512c620879d186e30e40ba866d0b1e0f0ca668bf48f87053c0cc44f58c3a17143e191cf1212244c46280a709ea1a3aa52c75505cd142627185830a11470e0b68465238536b637086df0bc518b607381e118a21fcc07381e118a252946d6862d189a16b461b862b02ce1a0c62b87af297a053ca1d83dd09f1529607381e118a20604a528c409797117c5e554d78b7a14a2a6ac1e11539534e6598666a99706bca65529b88da12ea460c0a711821a3c2e985812535534604a813aa4fb0f6c93e54cf8e6622daa66c7b11691532e21d909ca3fb19ec33191fd22755326331926aa98f198c0e254c58276530e02c8136a9831d049e182c1059a3ff2895c065225552fe09b813b01be016401454bd8b7619d4a4c85b523ea198c93585550ea2137c022813aa397189c8e554bb8b6e04eaa5cc4ed2291527e60c949f183952de5238a35098e28fa930d2610aa950ae193832f14114f4e2da86ce97af2f5c0688a08a4cb1aa4014524188a62eb2555c5b7155547de2db8136a31b14c42d08558955747d4982813a922b160c93240e7922a039c0e583d7155649040f3918d193626bc4d98c7724e21ebc22b942b295a18744648909110e4fcc91091f7184d49f638687c4a4832aac0f381df158d2aae93e867324822aac0e581df27f549f655580e7248b078c51f52418c6a49f2555c3d7122a526492085ad26b22aac0ef8acf15864aec3d784571192242444393f324422a648fbc63f035e47dc922524181ce077c8b88aba922b077c0f380e703960f5c3f9918d135e26cc63b8ac70cf649c43d294ad191a18749208c0b0f62113c0b68beb1212242c48a887710e2224c8928c27035e4e4c84e91f5174e10c40a784b107120b14913840f1d4149060f387f3039646344d789b301ce31dc0ef8ac724e252b43d283d7093a49049e994b58866309a938d3450c6205746cd81ad0356135c014919d24e152be2db8556a87f18143334083899e18bc1cf80830a45508e3f790daa7a719ec2db93d30dca50fc6828531284550fe2db90b5037e50f60c8813aa84716dc33d8d05026e14d49c0813aa80f45443e253d38b6e19ec33086651a0a4272920c7bb090249dc3bc876f093a507c92081cb24d604ec09b853500fe0412970c6730b3a4fe43d552858cee501a918c6350d2534162208c498eaa15625a4c62325c11b963b8848a87331e7c3e2422b8be648c2073c1e7073103869e980e70c6a08ac0ae853f1b3619d43498b490dca51ec0cd817507320384a0381af039616fc2d3943c84570e6411580e1189930e66cd942902ba01140cc439987ae341422b87af18924f4c07386350cea1a4c3c485b90b7e08ac070853f1872366ca14815d1692512c8d480450f3a05940cc83ed0502078c10d92850c4e1f1c484887707322842942c1e3146934169e980e70c6a19d434985bf0fe6078c5294c49a7a6039c31a86750d2616e42df822b0a7e05d4a258c3983c6291a234c4691a0908ae0709423045630e4a1f93d301ce18d433a86932966312261cd3d301ce05d431a8c3907860684036819d029e508c337861d0b9e19d4349858101c216e42d3943b0bae22fc4538c37098e14242718c46987330e43d793d32846039c31a86750d260384624c61d0b9e16e4a1d87c712161c5ca5784c7186d30e6a11822b27a6039c31a86750d26038461c85bf145530e63cf822b01c2508c9e980e70c6a19d434985b90b4e30e462484c7250a525ca57542387ae4f4c07386350cea1a4c2df822b27a6039c31a86750d2616e40f18a53284628d2a59c3cb17e952c629794a684571fcc073c22b03c6039aa57c61d0cde174a941c43d038d49063fd8781222f1eec2409276845708ac52544d98dc21362881c63702ba1354a048d9b097e52ca43ac877250514f61ed8b66845752c4073822b0f924f4a115d3d3045605743d294ad07ae14f443a9117248212041f390c1094e415243ad3d304560574646453d8a7e4f4c115815b02ba136c19287a5295a053c1eb868901c2323433785d70e2e242c3e28c67098e)) (q (ReplayFast.packedGroup 6 0x11ae33d94c70ab5117e235845f08c22b82235cad308d62d7a289c6150a260682ac6c20103fa0edaa81c6c72a05562e0da87d7090e10aa986c6f50e560c0c9864a75844629d438841db891e03e43f886610cca15fc30881daa5bb0f5c3d792dcab13026c89c558780c60c3411b523f82e648faac2c79f07ba1ff2ac1d17d0e6644fc154558186ba42a2abfc433161155f62e58356922344940d78b088a172444285557b8a6a213aabcc17103a555de8ce9410aaeb123c901557387ae0f145075571aad6078c8c5cb390f3e2cc257ac93315cb078c4aa444f889e462c57a844715c9462e222844d15cd03268c580c8aadf04440858d6c93331a244cc556d82e6247a227c449089d3d561608f54aad75224527543ba876314a5d7cd7f0236380a5d6c79f17b1100e5db8ae908b62eba17fc40305fe0e445d65569a7ae451c24853d782ea05c424853498f5e2322794c0eb2691240e794890327ad559e1be8f7aaacb0d9ca94507da0fa0d841bb8f7ca0fb3e2c1b5907caac7051c887846d06ad55863b29274a8fb06bc20d915a866751f41d48332a7e3104c1ab522982e24fc23f0c75f01a648a43f0555f87ca453a454c341115247322f7c75f0a5e17bc3f2555b8bea15b2a85d55b2a155576034823aaab702c40ea55598c6a4772aabc47f240555560be9118a76b05cc04391388ea31d4435f48fd9aea23f2949c4bd2525483e3eb844091e70a9c23782a88e971d2c4795095861a1bf41a348d18b92172c32d865d11a13e2636d84de9e3f180c1d48f1e9e4f1d542ab4f1f867208f403386149ddb483c24c4a17a76a28921bdc019002202821b2c191037d0d8e1b2837b142e0df41b18f2686cb3bb41b28fa506da3df21b2c36506fe3e22776ceed1de20d9c77e4a1786f63c7c1b58f3886f70e041bd836921290ade50b82b705aa0afc713530d8446001c14945b1891e1dd407c930c810716c426a8699099e487c0ac8083288947ee21f88f4908711dc4215131a5d6525c2b345b58b6a44c484e81bf0cc601242aa5131a7a644c2457c8af0e2e47eaaa9c12f102306c40e945a98b5220429a3c631220649c49a3555182ba465a98fc15d263d553e25983eeaa9b0e6c1a853699442278c0f38a3a8edb4da452d876d1541552e2738526aa93006c01080feaa8b0044aa2551388de544aaa3c15b1015551605994f4aa871ebc977554183f607f41f4827ca67b188c99e4261a8fa08e437e8260aa7f02cc155553d850a09fca9dc05d047d4d7e363850500f64d7c2644023804a008c00c9308aa7315d41719182816306840ce8059008202c2932c1fb24ca1382a9bc043042d54d605982a2a89318c40af9448aa671e541a951fba3f64baaa98c67b0a62167c624552fa99619e42e3868b035223a447a93ed23ea511421f80dd0a6a22d4a8a8666a2ab54bc173915505bd54be023857509c20b8c35280b306220aaaa79c059013e004407f42d185a253caa96c0730b2200122b1c2a50ac60aa21c7c24b071d54ae39d82a8aa5354a47c4909506de4222a94d5291f4a0d7485a552986b60d8c7cc54e1833206840ad86090c1a05cca7055278d1606a494f552582b606fa1efc62b07be1f1aa91c3e52379548633a92caaa3f480c97f84b3103954762bb857b09da03eaa8dc25b26c93bd602b82f5044538ce02e826d014500ee01d8ef51c2200f47194ef5806a00e477a547f9ed23e4c1278f4e9ddf3bbc1b68f98a67306a40eb42d185a24ce4161947ea6730b4473882cf26710b4616882d3058e399aa79d51b29e638a416a9338a9e70b2ca79551b9eea38e41648fa0aa330d149435517893a0f5c54655158e760a92a89c439097554462e385cb0f51543e24e807caa1b1ec41e791c2a59706a4965538d8f761fc2408c0eb271a194432a85790c22074a324c6d70e4519161f291b48207040c3f18923124e231c4088645039d040e32486430206073a8b6c7e722da15b2a85c17103b151d61d19474817b12f4426885311321cc440b84c9017a01e2a84c0130022104c16b82a90d6a0d5aa83c1af12d5541601686c30a92540e28284c8a8eb0c5c1358236a8130d441a9801b0d5e08fa794cf291e660df477753438e7a0a9a96ac3cb25a92bf69a183ee89a3134457e52f38c324bca2e9c6190ba5495e3db9256864b188c19252eb8c364baa684c637281130566848c148c531cf4a3a44f98c5213e2984c1c926114b5630e92d49077160c41d55018a661cfaa7fc7550ab553f63c487830aad53ee3aa94f98b5e1562a7bc48524ed53d6171857505bd53ce1668e2ea9e3009c00b8162a9df1b742a84ec7881a0efa706ce0d023a3b1aa76d21f288950fe34385310b3e50fc3d554538c46514a542c3dd07962a12a73c71d29cd53ae30183c097cf117c5f354e98f3a5154a1d54e78e321afaa72c5b71a094a7e2e4929ea9c716245d154e1a276199aa6fc79f28c1514e3359452a50706bc94145d38cd6174aa6ec2330639536e2d7878a8bcb1c8429043b98d0e0ee226bc4d70bc9536606b8a44a9a71c4c26494cd913223b23abc67b0eae0b9c374855a90af1a1c8ec86bf2282215a1cfc4e5073d52ce3658c6ea9270b843c58315292550469838130a4c7498c490540f8cc60702951c66d254513ee29784faa80b05740cc537591b21a3a4fdcb3f13f54936300924ca6b31e7494b52b1844e) (ReplayFast.packedGroup 6 0x79c4aa4ebf813a148a203c40717d219c272cc67b097e130ca7f45e5897e130431985b90bc9366630c91369b07252c0388994974b2e9478e836106d63bba5f2c4bf098619ec9e742b7a7960ada5c8cb911eda3d741598e30974305c45d04bbdaa522ef4ab3907c977b54a41b9907c976b06ec8e24ba1804a007c5d04bad8fa226f25d5c17d004a007c9fb80ff228d229e0f489308a13229c2844ba983be25625d3c68b036a4a7a5d2cf1d1b320d7c1b48f98974709e4a9b4ba1a406451c23b80fe973b16049e2898e972b197432b86149727023c09d4b9197220b1415c9000972339a41578e5896831d4ca38403d8d8a141401e4ae3a27218dc8eb4a8385ae104ca184a7d84ea3caa4fec72926b927b60f58a46918b1874a6f48a19b7e189e08b8d828b8b1fe42e245f99cca38b41578e548acf138c263852f0a1244d42b345c58b8a11dc2388bbc8b8b17e42e2951f08ea11dc23d844317c22eb4313922317c9189e3118923119e51845da45f988ee189a2e2c47717b90be627185c5098e23142fc88a111660be2313ca8308f611dc5f2847708e227b42218627177927b623a8477176925a68f584e092cf06a484e4915a2660a9c35a8354914b010c051464384fa4ab4142462d88ba189e3d9862c8b43119c951452d924a22cc48a4245848a413a286c5a11726143453e862715c614b45d381ed228a2e5a296cba91d7e13cc2d08b930c4e2b8c4198b9502fa143453e81a9228a4fdc8f486752232451c5cb8b911756110c06681e90f5e4fcc4fe892528c622cc5d193ad09c624548b685bf174214b436791f524c2010409d46278a1a189c53e45a18a1a29f42d08ae30c4f07840ef8ba70ff22e5a2d0c5a1174e2ea43d88ebf0c4e143453e816b12d2259c4528b9703d227f40d485a9174619fc27189ed121221dc44388c5224a17143218b95174a21ac8f28bab090e476a4f6cba90c4e537ca4c8ba4914b16845d38ba90a1a29f40b587f7175621fca908b948b43143453e896912ce07b40f58b97035227f42d08bab265647945d281512bb916860d4935b1722143453e87b308ce16845ca862da39a248c43d816b068227b22d0c1a926b62e44a65847104222e8407592a317451436a258ba70b4218643168ae302e222945c9850d172e4fd45ca8cb51756473449188cf29be2ea2286c50d13fa512c0f78ba6914b512c5d3850d13fa22940f78b96914b18b48a28ae28c5b512c5d3850d2b91168628689fd28962e9cae59551174914368108b970c5a2e4c2869523174914368108b970c5a2e4c1f2944b174e57645ce86210b422e842c784c7242a491c0a78ba911ae066492d88a500da14345a045a18b9e40845cb862d17260f94aec8b9d28962e9c5d4957b0332053c0ad919b0b42538aabdc5cf2bb225a44b3957a8c5b2ea4aec8b9d2b8a2b8c8108b9728962e9c4b489670c5a2e94ac892712a4a12e461c462d87961b2c3168ba129962e52aecd5d9029e40845cb8637012e576c5c9944b174e259c8818ba52bbb2ea496ac79f0f624b52aedc3e524e5576604b95c515c640845cb896703320f0c1f28ba91726440c0df8ba5087618b45ca55c582e240845cb95c5196a2eaaae2d021172e4fd45ca817113622e44230944b174e25a44b3914728ce518c0668b9d17464d5c5d45021a8962e9c4b48967204257145d595d915c605c48f695932aae518c5c88ba117262e8c3d99594abb3512c0f38ba6ab8b4084a258ba710065712a25d28117421fe45cb8ba90c6a1a343f9867523fe03845d58ebf15c61ebc1eb91c102e2512c5d25021893a45c45d3844112ce25a40f38ae324b206fa76fc171224d3afe8ff8b9c89f7123c89142f98a1201b427d42ed85da0bbc17c902085db3b7c1768ebeabaf4c8c5644ed59fc23b541809018aa330d24a8c52438b9a490a7e9cfe51e9e0dac7e955d58ca61cfaae9c17303415746ae8904d1fbe090c7c855d1aba23dc41258f50aba3091412b8fcaab9f33d40024d9f9b7a36ac1218d9eab9b21dc89243bb8d5e1ef41ab83baab97079457155c983ca27f23dac7b506a5540e01995028ec71d8c39f55c79fc2096c7e2483b898e20eaae2c1e715c5570e0208162ab83012426d55bf88ee37daadec195031e1852addc5a524e956e63578722ab6f10341a9470f8d8e13fc26494cd0e1d5476a8e8100ab6b15e43bb54918dda1c4c4758295060607d2926d24d292156ce31885e2a6df095437985050d9a084e9b781f4807b00f410955b18cee4c92ad7c6f314e956b60c883f4a7bb52049ee55ab808a4a22ad4c545023e28b2ad3c3190eb15696a429188a85350a426d528b8daa132c94581f2a44b48940e0532580964c92ad1c9010cca48d2ad0d2110c2955ee03f808b0cf616dc90c957b24c113ee27184faab3f025409852178ebe485aaadc6472ab54d5e31185892b3e4d5c45688b311a62494347863f2441567e31187af0c8e18f448e559d8b0a4fbc46c9330ab371c5c2e9551f8cf20574318951ea94f451c345801f004a4adc9fb80fea92f14bca4b94a6a45b06a434585c92a4e10448d251318a5e44c22b2c1450ebe234c4568887245a15922c5c58b243956660218198aaa705c445e95532339565e1668de4ab2b115495145ef8cda16142f751fb8cf647ea900d2010341564e33d81a924b20702ac8d271220650a2ac7c67b2725))) (q (q (ReplayFast.packedGroup 6 0x4ea435286b50e660d641ff835703524464adf92030c1201543d48667174a19ec025804305061aec39085c109061dd43df86b1070a060c0c385ee89072e942e084830d620e142f785430a8e0de47434483890655aa3dfd0a31e8e0d7c86846bb8e1602cca9a80f92a5645f40d4868b22321824333867b2572184c3f89203228a033439087bf0d75060e0c18f328f7f31f46008c1d239231ea3bacddd1b2e0d7c6e746bb954e2a1c55a8ab9156e2a4c55e845d26ad1ac641b89cd0b222ab22f7c5690a8e152479f45699c32388c1b08e1689070cd4ae743ff8d1606a488c86750c12199a1acc43f064a02cc15484b51e0254d407c809f03fe12e435a86a5228a56fc1ac92bf009e2e92049c6370126066a19ac127023639b2192c4b526710be618a9370847b05f4a4641db866a46e411041978eea076a04fc197013e15a421d8017004e541c0df409f85f226cc2b4931f13720be404f88db00aa4f3419293e307ca0f0c1ff8b9d047a235c46787c70f621ebc3fa8976813f0be404f8483127113f6070899c890707944d943ffa99615a217cca890ad1065e4c5809f137201f40f18938813f027c4c1819713660be44ac93d9036a005c013867522950be64ac868b02e20be41ff84fd0c6a120a27ec19713650ffe4ac880305f325640cb809f12fa1fcc33a86b102e21a2c31a942f0d761efc34981a902e21a2c31a942f004a007c0ea81d309120e9c07f812f2495065e4ac868b013e0ffc27e93f5032e25e431b81a905f1065e04f84fd27ea17bc27981710d1626e44d284bf0f9e06a48a28d9b196a236c17c897b0cd6065a3e7cba109f917be27e8565174113f604f898308e220cc00b86bb004e1aa42f793db06aa2bf4a7884bb087213f22f7d4951b6d15a604f898287ff027c4ac898307fe262a241c833256d0ffe1ff84bf1b36360a1ffc5691372188c34689a50d6e1aec35886a909062e9c3e788d90f5e262c4d4866b07fe25bc22a891d0bde16349f0893891b315a44de44838ad226f44dc89a50f5e120c4c5959507fe25c2241c67b13410ffe241912324060ffa2f2c75f08aa1f9a2b4c1b5097e130424387d7174e19a48b581d70c06184c0668a410eb61e043be85210bca26e43118569131e4dd22b5c8d9148115a64d2898f0ad215ac271898c91b3184c8b5467f8cfe253a44dc5850cda17c42fa868f11b2447a3d3c46f229919fe0f6893c8bcb1f5c34484c30b9206bc946409f813e26e223dc7af08f515960b889b088f7188c3e89472832f007c358823f002e1aa41f481970e461384123895d12c2256c98c856485f30be423d91d285f3275c4a8409f813e1fe417c44fda3562e9217cc9b305f213f40f0894a85f313f404f89a50bca1e9c17c83e511b61fd449d42f9932224e431184bf1b364f8446e89750cfe1ec40b689a113520be44ca47a78bca027c3fc87a70fea26d23d3c1e509f9179604f84fd0bca24e40f289908bcb027c3fc84bf1b3613f49f088dd064a26cc5ce89db113608f227ec959013e26942f287a70fea45140d4868b07ee17248d28bad0cd219e433d84fd137a1ebc4ba89b3134211749bb48dfa0a60bac7f145ef936626842f789bc8fef09dca4347a7813e06a434583f70b9219d43fb91a48bcb0fdc01386bb013e45141ac868b097e005c3548d9b240605c45d0847b11b64adc02a84b3032a13843d3836287ff07b446f423da662491c4cd409f925e027c4c589a5047a0ffc2f28bab1259237e0f7892a8bcb237431181ed03ce250c49e940323d2234ca0a894c87ff027c2f283fe914f229c4a245e5847a027c4c591ff11ba24c40f18bab12a508f604f898b047a0ffc31b91ff11ba24c478e8025003e1a2c0b89203228e251c95b43ff936616ec2f2423d925e027c4c589a515ca08f40f6894087e718bc990423d888a0f343d8862307ee009c35d83590cfe12fc358801f03da07bc4958d430b7a250c11e83f3127e14bc33685852806420c99e8fdf1a8e234c46f824f07fe4752572c09f1316009400f863711ba24b40d481712406074ca538947891e03fa2f2c4bf002e130400f86330bca16e475f492f931624bc4d5809f1eba26ac46e893383de24ca497c98b013e2bd44a385bb0fe624cc4978ae495eb262c04f85bb20411f8e2f887e292a305c495b492f8c6a24ba04fc98b013e25443f9867507ee1adc35d87dd2a4e2ea457a86750d760fdc35b87dd2a4e1a3400b8027004a007c4d080e128152ea633a86bb07ee1adc3ee95270b6655645d4894aa04307a449949518fe616fc34283f70b9219d4aac91a5035225444a381df12a9254603e895892874f844a1492f82e2529a04fc995136624bc4d286212806234c45693ef019a262c04f89511dde49447aec1ed128d2546310940311a622b49f780cd12a249446c1c1ed12952546310940311a622b49f780cd03da079c49e86cb097e366c928807d12a1027e4d9892f134a14fc4c585c10c42500c46988ad27de221c297858909c6005c00f89391372519406993f312b225c44de9575013e360c057492f9366262c7ae902103de24ba810c9b31eba4084012801f01fe262c1fb81ed03de24b499c892b03524f5c0e95021931626cc7ae902103da07bc4969575125540861fb86b70cf61aec3ee9527125b079c0f7892ca00303a49284f5da7c22682793c5b71e4d3c760f189529ddf) (ReplayFast.packedGroup 6 0x18438048b98dc60b742a848b1a5321a4a44fcc050b1a284244ec6230c323242444c013014119160ba864490bf015c37982f514e921768ce819a8f9b18c43e64743808e085a396c5cd2af916762ce91ee8d77006435d46f7862254d2378c30d2a69088617b82208ddf145490d46c5821a0bf419b424b85ee092a34ac69504b6096465b46959946099c67944cd849e153a1c7c2f3071d0e3637686c504ca1f04388424b84960e34110c6f504410a4e39581870dda217c4448760830f0bc49bf40c585e21cac149885d232203120b4c16919ba061c5d1816919ba061c0218d0b0cb6172c2e385cd0c9e346c2668d17198616646908695151209d466985750ba234742ad854916f2093c1b68d031a1e0e741aa46958d2a05a466e85991a42346c68887c11a16099466184cd1a2e196c32786e31a3a156c166854916fa08345cf469582d233744eb81870b323484688804309c209b437783611a1d16662e585c715f113362e3816919ba469c0c3851524a6275c32d864f0ab20b74890418782d233744eb81871a2232a468585990dba290413b859b1a42468c34f94870056330c15682dd1a2e334c08e8d1d0a92133444f8823019516660b48cdd13ae32a46858d1b04ce330c2cc82ad05ba347436186f11a2e1414a828549113a23e447886950e251bc60b48cdd0cb6171c327925329f2469a2cccd1b02d2337465486050bf6448468b85270a0a1bc44be94851a42166466946f19a2e330c685865b0c9e34742ad82cd17311666654816919ba061c68891211a2e141468582670b8e174401e8b6f1736225c02a826b052a30cc681832703e9067ea668712830f330c0cf816919ba17ec2e38605030e494c8d385af0a51061e6858ca9023a067c68d816919ba0f0c2cc8cd3030e098c68b89450a9234741bc897d1a41067e654816919ba0f0c2cc8cd3030e17ec304819f1a16098c378826f1986275c0b48cdd0cb6193c8d1869f05ba345c2ad8d1d0a9229c2378c3c313ae1bbc1af8d0e8ddf172c2e686070c120d5c76383548b930a5409945c382660bdc12687428b3709dc10b45998b8e173430485fb008e06840b1456d84e232922a7c6f31de90dbe36482490de61c4a17dc65f249d05a61b78d1102d22a2454141699a1632a4018872d055a0dbc6888259137a20fc4248841052a2334431854f1a3204ac0b48d1f02660cdc68182e905f634544978d1b0d922a4a0b4cca90a9e3464095803104b226f442088631092233442388b9102e1cb41568c9f0b8615b468d850702d20cf40f6807a8adb32a42a78d19025600c412c89bd108e205c2e386f70ada17240fe80151a06014c03c84f30a023e2468b454f995216642a7859a8b3332a412c872d04060b842cc87851a35166e3c48d1a8b331cb4156820319860b843bd8a591a3d153e39682030a9e0b82003c007018115b6396820305c104ce17b813282d304ac12c80310d92141c4e687130e2a166403c807b0b361bb437886ef0c5614bc0b488c7116215b22a7c5c709e6141468b854f09b12a4e3769382937b1cb415689bd22192a262e385cd150f0644ae1472d9a1614341628cc28b93172c2e486d70e592a0e32f864f038129f624387fa939b0144089807886df172c1b7837506ee0d746898cd31a42343c4e694811a2a25f468e8cc305a610f421d84a5172d290636c951093af197c32781c4939b172c2e693b8937b1b0436995111a41165e2fd8c62884f132421385968ac319dc2ac40db8ac24de4429882901b526d6280854513e61c8451642b185623a6215fc2ad056a154470942bd857a26d472882bf1ccd26d616a82c11ffd0af67389007057a417a4d8d4c127860acc80d49a5a98241424cec99d058a0b341598f62933b266c71c82af1cbd266e15a82c71c4d263e16282cd19ed26361bb95809307141c52c497d8dbe54424bdc5c7260125e630d917a92ef19ec93049758ca215da4b0c5012b5115ce34386050ae6199a07dc0b301f5150e74485431d19240e481896122023bc41bb8f3892e325c483e95288a87150c7434971aaca2ef24b0c90322020dbc1b98efc92bb44b4248495ba84e39aa2fcc5f912b63da41598f5892b70b1415c8ffc92a306d4948494f97ae033ca6c494d8b8a480a265c5050995251e3098f1e8807113c201494580664d7a19ac12906691d8e3ea8762807f00fc9454943858a546a041cbe5010525063368d98927f5424541493d873656da49dc5372ac124c60218e32925f09cc9d1492d8f22127a495c04314f9237616d94ce91b302e4a54483781724d0a2a9c553013d1f661968329172d1f3e18683470d5a4d9a3dfc3d724751dd6331928488d3115c23446bb8d5a08fa358c7d924ad17be78182b91c29135e33d867907f50c6e18d936c890709341258d9e84d319dc26b425f84be09a47b8824f1f5909a6124824320dd097e7f78fcb04b63d42129cf95059a38b2128c25104a609a413282631b5d094e1288dab1f8a099c7f0425184a2094c126824f1bad094e1288dbd04aa413a128c24b04a609446e2424584be0914a3f824b04a63dca12fc4832b8e095c12f8fcc89073d3c7a682651ea5091612182490489075634586670c1207521ffc73322dd0e160ff8011004a02cc2954359809e460c352801105510c9621f917d03fe1a2c25a8f01064a54d405980f901e603a4a9582a9013e)) (q (ReplayFast.packedGroup 6 0x11142f84bef8e56014c37a830304462fbc3b04f29a5120b9a323c0111e51162e323858a9e670e4c4844a0596962814196832b13e92fae3c08134879b0f348a88bea9e5314d49304a7b80e201cc53d48a98fa222a278fcd0b261d29de24e8a7693370b344cd44cb8d8e132a4a3c609128d06d63eb81b487ff0b6c1ff4f1d80c651d24a1c6c9128524ee2d2893a817b00b405e45138c6e144a081c68102053c4e12a94909e1f10f4a3e48a988ba22a2555d3e115553c2632292ae9e0f1b7cad34f0582a25612226c7bd08993bf63ca87cc9403077c59e444d8c1e1edc9154445888a113450045e5a242101a296c75f0a5a1792778c64b10b93a7e2db91988a6f1d9414f85368a5f14bc74f485d82e222f442e4d698982130c6b449058a2202821dcc905036e0ee276ad0c11f1a0dac83f4ec7881a444275fc78502753ae604f85ab1a153a7e2c1921c9d0f22b4a5847e58ebe14b43f2489b8ebe226caca414d82ae053248dd1211235134e26985e88acf186c2c185669a9b3c9c2d68d4c989319cc6244e57813e4c1a719c4e30b0644c25a5c331065a2d2a718c71525ee01ea713c4550ebe1794aad87e4941703ac9144805896220142f249ff91020ef2321c08d0c8522d60b9807f0341204609888b5011a4c0c9088810920b03dca5c48818c2a0d14aae439390ee22041c9459d8ce616720cbc48f032e3c0404f8cd2832f123c0cb80f90c260762437c2db0a8106d624381b5085d1c3e00d816f250d17ce376870e8be3282c22389fe87270e4c175840487070d04482838310de17cc2f895cc81eb06cc07a80289c4745dc94b4c498b66312270bc29503e914de29b873e9b6f16ac88e4daf8b2202ba6d5c04305bd16863d985a09b53198433184289b4b16dc6d4813b03221d542db8f2723a236926d4c75502e216dc79391b51b4b369409d81370a360be43c54da5a34e0b826cfc7d11929366623092228ea31d343a84d83812209f21bfcf270d3e52921b8c37106fe4a5a6b4c57f013d35368d394a4876b079452343b387660ed4a8c423d906608f26a3c3ab075254626a1c6ab265e231a4a8c63512a10ee633983b886c7091412880430ae90c0610081fb06c504e65cf930302710bbe76a82ef1d7a3ef434d8ffc85df0bbc76083011f8934fe789905506da40da177c2eb05de3ae253bc7bf07aa0f4c53b4d278f7e2a32692cd251a4e0b0c1628e9a9a4f3e7c8304d259f4a3de41648e3a931b349468f82c7131934961ae83612681348e1c090449a432ae45c84d1f9c563d9c1668f849a3b1a9cadc4d1b87d2496a68cd3372669345e2fc8d1311f134569c293950261344e1ae836117412f9e5d68be68a9f093c17a833b0a9d344602986f325f12e7e2618b9e9a1f194432a80ba8ecf1d9c18e4d0b8982130c2bb809e9a07340c6858e6505963a32685c2d505924142681d0471d060b348594cf98aee33de95c8773106e15e266ec0b3026d25e63378978973f13045cf809e8ecf1dcc04f8766857b33745dc8aed08c22cda158c2bd19ee33e415982b099f333dc80f82c91cbd33de16582cd056a395a5cfc5ab0af12b965cf8ae499e70a8c152801900421ab435a823b06ae0eda672d0371ef60b1c8434cdd97722c12669d25f0a55330eac68f29013e476a572cae51ed132de0ba8df1044e2676a4683bf028e478a15dc99d057532d61519535016e074a654c2b31e223c6c1b08f12993f0b347fd4c6398c63c1c80e836d2015318e6318f0f06be4052631c37906c23c12619c36117ad2f9e7868be59e060b347094bd7a01239841669032977b0ad475a4bad975a0acc1608f18975b385415a8e2097571544353948090db0a9415186a510d92ea695289a493632d7ca8491aa934b26c44d24ba7abae178a3b6d097217a0d8487f42bb8eda0aec1698f54857738a415d8e50973f4f245cf4ba19c760acc7b24b9f9eb20ad47ca4b9b973633045cf82c71a7e0d746a64b9f9a4e0d746914b9ba74e2e6c5ceccf9059a338a5cdc35d05a634fa37cc6f90e452e665cc8b9b1e260da481b4b9b86ea0d747884b999ed24d4c7754abd957a39a25bec36119c92de61668d2484a7094c7b44b6f859a3e525afc6a50d4e48141544b5b851211847844b4f969e41225a8d049217a0b1c7c64b4fa0ce0d8481d4b4584de468a5a1c04323052bd61a983510d6a00841544ae5a78e3ff2568cad1058e0b346b44ad19b4a0b146bb41138256044c7064abd9d3e0b1c71848fb8fa61e443f84425868a4e5a1ddc42511f610aa1a3c04729021a9c270423d9e0205f40ec823d07760d1a22fc45f15a12ae655c8b43168a11745a74ab99572118422c8b5a95732d442338b5e9527022c0cc425d952609741318f729527413c12c8f929507034c90b45618eaa3c9c2db94a505c6469c314856094eb476c538c1a923c929660a892d4937b18fc6d4495182e2066a2e2c5c523a51db64ce8f75200e0ae4738456f8eda15bc4a881eb03ba2c524a8c76d03d215ba2ecc40f08cb22dc9c7444f8f3e23248d885d88807113c201895108b2119457f495197ce2bda47cc8f912a241141ae8f7892a30ddc1b08f66928b398c1b08e7291f341547b4836b206d231e338911b294115be3b6856f03da077c4f2456f944a07844ef450f890e254207fc31500b215bc09780b301fd01de03b850f271519de33b91ee8e03) (q (ReplayFast.packedGroup 6 0x31ec5278c8703c62ce40d49251268a033464888af0a5d14b60b58acb0a5a16fc995452d83d204ec52744e3a61e2b2a0b5c7f30cea47fc99e81a902d6556431a920324a24a044a8924b268a16042df85a7245a053c0ad8155078603342718c6f18fa32547198c8889c71ebc1ef84e318e2267c639925f25ba2f5431f863d0fc1138e3d792ef134e319463f925f0a5a2f621efca35148e470451f432f9b7a046c732416b8fe605ac986933714a505ae99e933707ae1ebc8ff87f908620cbc2d985a70f0e027c0b5843d07be07a454c8ab115762afc22593f309c6249449488b3112652c408b84b087bf274451a8a1b147e2914316852d14224fdc504416b87ae19d434284410a1a20cc1f7816b0b8e17946a18ae51e1e103c6fb416b87ae1ebc34081e902d50cbe1eb87af035247fc33a86cf241a0cbc21e83df09f207a4340cab11586470455d44f9887a34143aa80b50aae070402491a709be3e24a4943df8f5e274450d956b27e645dc1ef432fa5f2110c36783d708821434419816b065e07a49838ac282d71ebc34089d1146a55ac5088a4702d6054427c535d83d227aa9a1ca6903d227a299ec7f30d1a4cf49a195590b6631f40708b3ca6a705d4a065343a67a1fcc5008acea67b47fc346933d2ab216cc2df887f8f5e4d0c5928b2d07ae470459894ab268a05940ba81af15f621fc584534383c6038451f533da66e4bde98092f6a66f16fc09d5335823204946b25331823e380a83fc44128761e9441983ef07ba30dc0388ddc98872c6c0708c4294b741fc52d49758d2618444ba532b83d2293a23fc47f2a2d4c3e0ef8b38a61b07a456753078f5e10c425893fd111d4c060f493faa5f319d488c86030d254bde4f481df13a1483633a920d0d25273e4e781e903c6299a4e7c9cf03be279a967c1df13d115f62be857b0bfe4abe328869297e3151c5f849cb939626fa6f0ca7b16e92a8e5518de0978f1a8c5e352ada23215ba8a6c3a922994a2602081be986307b45b04bc78d5a1d622c1c5830b1e161461844cb8066132a5e1c96b037d2f065e18bc1178d43a6021813a9ddb07fc2958eed2512124a870c14906a137868748de10a0a4382954c04309c148a600c92a8a40b004c1a851bba21e46ea8f1d1e3240a416c9148de0a40b047c0928dbea3c7399c9148d709c37386c74985d11d3530d68f18dbf1cce047c82d4583986a160c62248e780824812450c79128b5189e473846d1185147e137851f0086517a19dc2f7067604ca088c8a10c4e0444761405b80b6247a94fc0431e5547be02991eea4cf013c8c186a5259d463632a92669b9b4c746e650e38cf646326f1d1bb26393736a1a8dcc9bbf065c2b74aa39546438c2838dde819302b40644aa389fe14046f147118f7e29dc1ec8aa28c4b1bcc36487110c4a4d9294dc94f15e14a66acd88d4a52331ec6358c910ace321a947c54901914a3602b95aea517006400880a28cef46a433b91a6a5130a7490851e3a452478a943c09b0add4a1615682a4a4af4484235524f8d16568291dd211228d48ae5b381e515a948a6095811d1d29487617c87390c5256d290bc97b0f4932960218ca4819741642a48e66818f012c2ad4003818e000c06551d381660ff607e91d307f948168f8809ca3df00b403c51eb81a2159a380c0b306221c028f1cd71024a00128ebc11d1d3147560d58162a3a7018407e51d1a3424c32313c1270c4d24be185892ea39304b487551c585ee4dca8dcc4f309b9273628289cca34b07fc8a0952a851f0a3c6c293649e27141c789428f806e0a3a34bc69726b9031605680c4a333043434d5195855a460a89ac059226945ee0c88e1c84470bac111516da342061a8a8c25b05d61b24379836f11d623b414a88410446000488649cd80661b1c4e692f726f945361d58614a2970ab489044c9807204942a2928f0195032601c80c9099144fe02381bea26f0ab49525135825e0282899c0ad030d44c632894c6818713fc0614bf18196464c9cc40c38a8a1b1c061421d97e22f1c10e8b66a25b13cc2e05123a95a325a88fc7c5037d425e84b89e4978b16f409b4a9b8d4a521a537c6c726f9288e9f989291126465239dc73b2a7d035e074813681a7271c54d807314dd033e0698bc5019e035c51140d393be2c440698ae8a23b31e40708c98918323045c65101966a42f685e8c96a1f32cd485ec0e118ed425e5248a3b81c228ea83fca9d01c22a8a4e5c9cf01c2272a83ecac5193230943168c08a0771ccc314913f055540861488666a03f2c942638b309fff03846274ff7953a077451049dd889627727f1c46308ae304a79dca3d098e28ca17fcf3b05fe174487c42ffa06642a487f82ff1fed3f3658491cd15f51f7639d87dc9f970e149664fbd98a601f458c4b1396262c3a7d2cf55188d312679385ad0eaa31248fb91a705c214cc074953e9f3f04ec3c382d096df0b145b74f959686460c02381989f1707c448d91829f0b08141ed83889ef74aec5654e399c720dac73e4efd89c20b9a2f3c6311dfa179a7bacf7513e201d450f4f7580e201bc5b04dfb9b4237ec1b5800a9ec710e494d4643801e082c3214f5d88e212ea285c50b24f93d563af858701a6504a7a9c79f19393d462c0878a9e9f411c1628f8a9e7f07845844805812e535a193c32710093ce604f80eb173d17c63aa94da888b) (ReplayFast.packedGroup 6 0x21fe8aa81308acb18a433344759892294a11ec4751e020f94ac681710aca21fc5d0823d0332011c8f382849913083435f491587864d621ddc9150775158679384cf0ac131c68d48f28924b121c4924c499412293c6cc8a1a924b15ac492958a9127041c980452d912614b2312c2490c491c461208710950b0abc8a840c58566031215fc2cd057d1bbea3d86ee939b545c54247db84ce273229bc7db0a6d201631b8804983f01c460f4c4784da32924a3c60d128d26d603881be870710cc1c1411f823e26d2387c5cd0e1d310e12a8d1093370f9c65b42bf857e266a60fd3d31a990d8e1208362974311d4661485fa44e2e82149c2f10525120e127885e8437086c2414c0581f2027c92f4bf7a5b64b341684a1f8b1e287a5ecc1e115f52f563aa94c8979305c4a854baf8cf650fa5c9c1ef146d2ba62c9847a8c3f0b3430f4a0188962ba24dec2c51c25203e2de8b928e931d240f6880e8e931d245524913941203e4522487f917a3ce48ce48719e3241ac2e8907881eb1234901409382e2192c04980f4901f07ac51447e5969a472c5e8475f97fa30142978c008ea307b4534474983de27422d4cac703d2292a2c5cc511632079451444d38b2a164c61744d180e215ba23fc62f09a511463a2832487bf35f46bd83691b0102be268845080e301c43fc83df015e45c4552407188fe162c23f95590b520f7c3fc80710d1a47fc2d38c4300da49440668c4d186e311c2b38c4088ff16a405783df0ff201c4346847f14b516a605783df0ff216ccaac8aa4815f06041ef87f900e21a343f98c5318ae1ebc2d480af188211fca4c9115189916a63fc83df0fe6315c62981810cea01c43a493d31f7a31342d48681188e03a41ee8bc90ebe26f23a4c7f907be06040388a2908fe2fda340c1a90d02451a31ec6ad0e91138e8fa863d0cc6003c4bb444f975e2b2a1efc3df00e201b43f9844f0c6a55648ff858b24fe16fc2d386ef18fa1e946378c9514a6322426385671ea6045c836447f8cea3592227c7f307be1fe4038806d159e113c0ef8b3d1ae616a48ff94990b7e32246378441192a483462480cd0ace31f2227c7f307be2b3c6a18a0087bf11fc22783df0b7e5564271463da3ea198c8fe801512ed11fe227807108fe5564097925088ff01c422785a90b760f7c036847f087a16fca4c920d18920334948447f889e01c466981a90cea1fe4220883308fe103c1f78d2a88171f44205461f85a63db2227c61f089e55641ef807100da47fc2d985a70b162ce45278c6b18f6321c8f58c908c3f113c1ef9251019a5564038806d23fe16cc2d3858b2521113e6b989cf07bf113caac85bf07bd162eaac86350cea01c4a2a8d9b1aea14542d9920a87bf113c31a83df0d1a47fc93f887e889f0f7c3fc858b089e01f41eb85bf23ba1b3c30b918b252e242444393f31611113e3fc858b00fa0f7c038806d086210f41eb85bf0d9e462c8ee8617252e244c103890b10e21e942ff87af0a1a255c4ac8a691662187c0a89115137a2bec7c2844f165a1d6c3588adf098a155ca7e92370ea1162e97b83df80e206a46a4863d2ab2480c9288443019a04bc1eb95590c6a1ebc8ff927f0b4e4d141ef858b12124d246118c6518fe31cc297880f124e4fca2c5c8ad110e4fcc9108c190b16307a340c1c102ee570a31ec0711ae6334c22185a90b7635240d486750ff216fca4c8441241a312407481c1029e1ebc3ef83d70c7a1a045ea8c231b3e31fc5ec87e518e52f563d78bd5222a26f43af8c7097ab44545ea4d738cea01c46b2d1ff003935260d4867500e210f46a1955924061e1c20783d7038214340c889a49a871fe48ff8833087a06a433a807107de545c00e8cd3081e34ae0e080410a1a2ea65d485f8803b06a400e801f244900760d492252452003c00e8059247526f631587af1e0a1e7c4de4d07a0f20b1475a4cd3a67204bc97c4c558c5a308a546c3dd1519310e0578c5297ef077458c4baf94d2038455d4a8d87962a3a542ca8515192e5e5b4807d15a92db6908911896bb2d74ab78bae96bb049c08b81211ac92ba6231846115d12bde6218c5495cb34ac655811f198d2b46059830d1a912afe55f8121024e35ca566cad516da2d7255fce6902363702197c32f0242049c6b74a978fa2498a515cff7161d11462288d0717ed11a62348c56942b14b451549dfa912289a296c52d13bd11a67f18b1888a311a422849dd9532118c53448af915e299a4a8ce1f06d239e2494c369213d249695c821091673c04669445188a22bda457cacd08c62a5a0c1c1831bb9224e22b89dc9077077c9ae47e19b42364c1b4800a8c7b31749778c648aa71e9495d92fb211113e62d9855302d71de4685407182d61fe4629816b0fe61fe462b816b0ff21ebc03895590c6a16cc27c81a912a2492c9a2814f078631049778c4c89f31a34057d4bd163101c699b816b0ff218f427c8aa500e210f43d78a291882304c88a862d189a2fd436793f72aaa169c5e484431f4901c63fc816b0c7a13e4552862b23fe05ac3fc8b97145230dc62080710b2202fc05785a70f0e311c3f08c4d0bca2b446b647e18cde20ea057c0af1b861f645e444f9835247fc33a85b3241a1b3c5528a2909f216cc36791ff20fd18f60b587f9163205ac3fc94368a5b118c50a416b8cea05ac296955923fe16cc2df85a718d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d425d84430092453c3fa914521f2188c65681752a4618dc22d819d029e119c0f28b2d167a2c242c993d088cf11d4410846688f7163c23d44f580924514644843f00920354aa3952309e9119e5259453148d01263fc8048876b119c7aa4049809219e421f88f50b2a2cd41da859524f10ed62ca83b5158d165665b83b519a501263fa83b5087e035425d844300921d5c23885950fcb227c83e45958b2a116c94e817f1e0a27b23abc43f076a1fd406a84bb0eae11bc5394049a13a1d5472c81bf1b2a11ac8f8804922751d5e24d958f0eae43e45994757a58e2a343ab81e523161f9457d8a5916611d5e4e881e113d10f3e6a6918a876b0f3c3ab885b0fea0ed464b889f981632346138c9b239a45dc46243b581aa10fcaa3885b09ea12ec22183b50b2b116c44e8c9d149e30ac6078c7b0f6651aa27ad09d0eaa39646ca913b08d60b9c9da91a6876b188c42d87a501aa10fc25d84432a8e28ec0fd929d09ea0ed46088bed180e1f44335891d28d6227ca988c00876b551c06a843f10b61e9451d81fb09ea0ed48fd894d02e2116cac488b314ce11ec2c9859518b9299e64a94b318f922ce6118c1d0d9630621dac3cb0c46350c1da8b3d2316388c7e644f58c4624e4ab58a53142213d44598c4922ee518242dc43f28b11d5e1e7843f01aa12ec3ab847710ea440442d8a6709ea079459c4a6788b613d43d281e52316299c57d4757887e035425d83cf2a8e1d5c42d87a50fea126c92895451476138435282ab2a71299e3d883cb14cd216ea2a8c3910b64cbc99684d489eb286c5238a4f13d213d450847578cf64274a1a94f50cc60aac39987571df90f3e06a958f263e4fd41e787f52202116c54881e515f62ce459e8b2d23160f2c6614a91948e293c5088a3f25aa1b2c0a7926f14690f3e06a951327ea4c7cac787f51522440422d8b3703ca2b7c57d8b39165a462c1e78cc38f66330a59bc1e516792a464fb8a4f149627a45088a09079e188c6884a67a0aa04b45a44a3b92e2444448149d7810a574a0d0c5ff0c22068243ed11d166d1f965338a5f14d626fc3d785930cdb19b45a4445b8cda19ac63943f19476279206ac43f01aa0fc4985805482ff27445678acb15322b1c55d87af0c4605fa1f8c0d5228a0fc425b920282ff1f446be40d593ae2a44405843f1b2a1fe43f287f502fe01541f1802302b24ba422d83e325d2035464b89b310fa302a06ac3e301aa4b240f08d6482ff275c54887f902fe35ca548c43f1b2a202c3f283e92a4a05540c894f5026204ec17c95450f0e3ae4abb82ab153605024ebc17f0fca1fd44eb83e307d21fe4539ca731612116e534845b15f529cea3c8a7293af27dc56f81e50ff22e220bfc43f07860904548880b029e36043fa817f06fe275c59c8b3d1662550c59649d787862a443fc880b029e09044eb8d81087e1fd40bf837f1a1207848804d0995962aec5619543159d275e1f28d0882ff10fc4eb8d9510161f9433c81c9004605640e294f50cb2198c332817f028240ec6db809f0f0e52fa6c0ca9104820fc4684c43f1b2a202c12087e52a4a05540c894f5026204ecaa2958705f23ae43c49577048e2a6c1554a9195222ce452787f903ca325a548c7f515222cf44f482411a1229a465b87f9166934263d787e516121f4421f83e51a1221d457d8623165a11746bec66d28d12a4654882411af92a463fa8a530fca286c120843f152228441f2887513a228fc0f080e09afb0794684c43f0ff221d487c44d582ba13546844b05984a2c140708c1a90eb1d5443a846a846308c422d81e11af9116e3168b3c872f2a3c54c8a69159e116c0b683410f660e5a6bec62d193535ee6008c1d0c5a31f26b9cadf1712078453c4231a5ce2c220bfc15907c61a7c795948724ca0d1c99086a502fe18041558473046132266b98cb7191135ce96c89d09acb2a644a5887d90fa4c0c8db4d099a1244ea6a6c1e52ad535260f28a4e876b13d41da4d4383ca2c22180d32f06010e5e97a839692d348144b443f9a0ce41841fc90448fcb51bc3f24d2b9b5653d23f2cd2b0fc92b165628a6501c22ada3f2c7e528da2cd433d90bc91ef08e411b86af11ed322693c8b349183230456d47e5887232243f2829708de4c5c94194f5008e0b7a3f2c7e51a5745149fa8d2a8fcb06bc21c83c30fca2ce43fa8b3d0f5e42744059393165a053c33c92ef16611f960f087e507ca0f0c565958f15761fd456787af10164e4c0a7867925de2b0a3f2c7e5030234ae64483f0996f078496047e587861f94547931f181e301c95e87f51822461c0a7880a8fcb0f0c3fa8cb710164e4c0a786790fca2cf4598918b230e2ce23f2d3930cf2202c0a78c890fca2e3496a8b868fcb32241f893930cf22274334864f0c9a10e46ca880b19120f0ca9287c9031e06440ca94f5027604c495b829d0b02213c347806511a6235c30a8877119e1eb48e187e517c132de3fa83c3196e27a45348b3d263e1ecc59c958f1662462c596866b1987164c5a44cb79912330c1e183f1263e227465b81e51a23293cab5929d22f25432669d2d713a1330e0f289f6996f07945044261a72a0982652c67925953226a2e80549743565c6df4889859a416a42ec01b111114de5a08537191106c60d8885c916711dc459470f808649920d8c1710d1606c432581d306a603ac35787970e1d) (ReplayFast.packedGroup 6 0x1eec0fe8201091a05f41e044c18866288a25fc9af00e212ce0ff81fb1b2a13021c8c0230a1a1af40ff81fb03fa1aac10084bf09662e4468c84fd07220dac3d192271fa112ce25f84f9096607ec27c80230a1a07fc00a8201087634645d48341079625fa27ec1ff03f607f41008b911a320e447a68f4b0566389225fc4f9097e12cc011850d0d7a07fc0fd80150d5608043d188f91a32344c5d444bf92e613e4038958d07ca451425f89ae89f307fc0fd84c38046130696d850c897f25240f08956864b008c1528325196a1ab4033823e88af45f4a8a87a705450ed63d983b4880b005c0ff92a685c702cc2fc4289a6660ac20d2c01700e217540df815b227505ae21e850c813f005c01184e3178d009e14194ef04f9009600b8d1b012a05540ad9410803f4734490888308ba008c28684350682007c20281a50512171200fc4351151005e012801f02d612fc6cd93d9002e229c4c340258cfe007c0b5809f097e366c9ea93d90c06518c27e401f9322005e0b593d5097e366c4a58603013e005c0138025003e07ac49c946303c2502a0b5c457013e0b8c2d3816a85c7130404f84570b4e342c3b980710cea373417144c188ae01c4354809f09861adc26084f90eb2169c67c82b089f313e422bc4571316115c4d9887510fe21ec5cf487f83de24e243dc09f002e009c012801f01d601f4a054875936624cc04f8b9f01d63bba22bc4571365216e3e0907888af26a44dc8023013e1adc354867f0eb2268422b85a50d96265222bc023013e130c2608cf908ad19fe04f84bf0986167c33d855489fb13f442d807d0cfd216e9dd895489fb26ac27e89529087210c25684af2165210e82f84ab20a118863109328905713fc6f6480b88e24c5a22bc0230a1a005c35491ab05750ac615882e30a1911567b38f7906da3baa172c4ad20a90ade17282b70a19114e2298ae7177e115c5db445388aa114c9cd44559616115457f43cd878a0d04219879f118a3ccc1e647e58eae04c20e4c1c92b211e9e4bd8a948cd306a4421809f2b7d191e3d7918e86e31ebc30c87d1034e118c4ed89211246220c38b88cf28a623241b892a089c719ec2db94bb0c8e01fc42784e28bbf19d4038931c8bab01c491e45b588c62a5c911459591d24c222b0c07128b1154e33a807111e9146633a80710b69126e28885190c2910fe0ae92fe887301a48a6440990660d5a1cbc7bd0d5e0efc1de840d29010c4e189810d02323a22189ced3024a381a118c3751ef1035689094ae811f44845d340499bc227e2011c7f90092008c21f880b0fea36540478a8b228a23a421c809f261249643f2408f809210fc04780230ff24402047cbd52139008e024880b029e10fc6ca80d50fea08c4047831300462a2c8a291fb11d2027c888930924aa216c1cb8d7b081230ac3168c0e88130f743d788b325de18b46034397959601ae5468552804710fc02480d50976110c4058d950fea0e5c96881e112b22c2459c862d0f5e2bec2338cad1662158457881c90046056459692a300d62cba1cbc0491016053c21f8d9501aa1fd4565894b159e29a454c862313b6102449089230e161c5c43d945310562b0c547802302b24c24981944c8627202c0a787f50462023ca65944f272610e496386690cf24a745468d0903c23c145984231811e012406a8d1b012a550446d94d12b3e1e243c3828327d6018c059884e811f1fe402480d5011e08c421f880b0f4e32b425d87f522aa21fc0208313104108c63fc808f0092035421f880b0f4e4fb465684bb0fea455443f804106264b1c546839704622f62189c80b087e0554189414182ea26741db408f828210fc0478875220110e621c889e8283012406a81410fea10fc40584bb011e126c7b19155178a1652047c049087e365406a84bb101611c479c808e8937012468a80d5087e12ec24d93930cf217545c6931914f207842338ad88bab1e949638a6d06fe462c0f092ba86ff3f9482a8243049a093c7cc8ddd174643520a0c43f009203543fa84bb0282202c46d815d1b2a496424d891d1299050602480d50976110c3fa837f0f9211b40ba85d51016236c0ae8d9522aa053c43f81371bf2064c2c085ab0f0e193432783b302820d1c1de87ad10b6324422d86230bbe22ca2eac1750092035425d846d08861fd41bf87c90b9e1864335880b11b636540a7887f22aa37e40c981370c9a193c2c08787084a491c0a088d5068e1c5c1de85d50f5a25e42ef949e92f3173c42d494d80920354405952511b605546ca8d1529ea0a748ce813b0f1209445c3491d8092035425d87f50936202ca9288db02aa365468a94f5029e0a748ce813b0b021e24923825111aa1c5c979879f1719227e06a8f5c90b731f464a921518dd023e92c88e926122a5443f8e1d22aa023c91d4821958e326c605862d184d16562ca887e8627012406a84bb2b3e0c4c098475781da395a2cad28b1a560aac39986a525520b9a189cd9529ea0a6418883131ad2467227acaef160e118459d447b8c621a7c9918f2b2b65119e3358f0482ff0d9c81b40498ff20124233914502fe2ce223acc1b182e25e4610446788ce05fc64b44679a9205fe0249145087e035465684f521f21fd425d914f088605fca91846708b611d40f28b2d167a2bc45748b0888eb282451f8a53146a11ec50d417f996e05fa233c43f01aa)) (q (ReplayFast.packedGroup 6 0xa8c03180270f8a0a9415d4025802e052c00a925902b60554347808b0046009427e8953054a1d5c9ef42a5804613f42a080230a1a12d43fa845f1721009600b814b002a213c0ad868f0046143401282a52b3e02cc15d867d0aa10a960a5815d02aa1a3c011850d0f8a0aec15286a50d6a0d5c3d4867e804b052c00a84e30f9201c40ae814f011600945c48b7f16e648545c344e3802e052c00a815d044f1f24271414b802e06fc54980152b22066403f92190046346c7ca926d0d1e022c3d28ba5171a1aac5af814b27e2219c5d280230a1a1bbc35e825306f24d020a5c0230a1a008415192cd044e052c12946ab804614345d482bb07ee0ddc37c83790f823be2347c43b037e10ec205d5250976008c4c992a522263e54158840b2b3d19f600b86a70d46025492d815529021a3c3fa92730cfa520cacf82b1037a4562347c01724b6055404a8023004e567ca0892e48c8b41d442d905088b7008c88f440b816623ca11ed07520ba0b54737409f861608ea045c09f07ca09040118f952a461e94286808b0f0e08f419cc6ab268108f600b8023013e0f941208f951326453c286833901161e1c15d8cf302820c3414385810862548c322801509c61fd411e918b130e102c22d81cd07b63b0475b82c71dad116e1ed8b508817116c6158c9d034e1f44231840b110a220c05389210fc61a3a045c09f07ca09040118f951326453c0a095230f4a1fd411e850d027604dc04587cf17520fdc5c8918b07b630ac2318c9c8df32f1c32444c38972091204fc2410046027c26195252305130e04f8339004614341b28f9e86b34af460743398482008c7ca8338813f10ec04f84b90482008c26183590511130e011850d05a2008c3c384c319ba4b3219cc9930975027e37c82411a2a005404f81990262056c0aa8756813f005c12080230df20ce44ce88051f2a0054286808b273a56443578417013e0d4c33f499d802e090400a93a1256a003c00c801b2aed1be600b802304823e5412286f90c6e509431880150a1a267415d86d709c61d624cec2411f2a091431b94250c621e9457a82a9016604c44cdc19317491be601182411f2a091466d80150a1a1f244cd86f90b6e1e1461c82bb0f4a2bd433f46f9802e5094011850d026e04ec06f808b2aee0aa42e6816f05761b5c37c499b804609047ca8015284a0a944ca86d70e46105ca2a809e932b008c15d850c932712d4011850d25b60b44399878719ba23ca1e3c3c707b62fca304c6b50d4e008c3ac4061802e18343048061036e455c014499194022f2c58d498fa75e2b523dfc7bf14ee2da24c6c1251971262e4c58ce91a9e0dac698498b93162df467f498b86ba0ddc6a04989937a3c0a4b9c973198113e663184f912dd261e03891228217042c765498192fe38ac71d83611c5925fe4bf8e9106d639d24bfc35d06ee3a024bcc01716d925ce1598ce2929734645cc85f906ba0d7c4a544f986f20db427c496f995215a24accb450639255e396902092ab255480e835d202925561bb836b2015254e04a94d10f0a0a124a6ccc519be0b14686494b9dd20acc7084949934a24e415a82c1128924ce4998bd707f617445f24933856a0b044ad42bf926624e41af82bf1e0524e664f8e5292672eb415a82c106be398a46dc8db134924764d288c906be22f2453c8a7123a421c1b690d8923b229c1bc835f2151236e464836120f23ad415990329193410473e82b3202522f65d68f0c914f3d2479283611e61227e7d38abd058a4192228cd1f20820b1473e41d58876008c0d49339228a0e140ea81bd08a1089e0118af5113e2d7c11391bf0ddf008c57a91450a1a08145af917d00e21aac1bb8381116652040dd81bd114e1ad43cc859702ba178c1548a55016604c4377813691674bf4a1048a780462bd48be872d0a1a52040dd81bd0d6a1e6433382a9152a0f94169d3a7199d089e00b8023002a14341f18227252a4ac42ae931305a610840a3804113364c84a468a9502f10b4e9df91670d560ddc1c088a705a63862355c6ab05a6341a453c37707023cc244fc02308e6481a43fc64d0cb2070243dcbb5173a33020a5c02316be2bd4286814b028e0d348b287a926820de435ec6bd1dd521d63d28ba48f4f33bc67886668d7b008c28686b99df60b34a1046b799c2263c65f46b38d660b14169907906d64102359c6ab1c720dac1638e628d573ad41638e728cff23e44c68ce516de3a441b58e2c8b8b3e0c7d883611f2113f645c9599254913e699d9036897f345c68c443d9f720b3471e43fba006396a1fbc85f201a3de20ead17d0dee54ac0ea4327802e23a445e944486030b842864015802a0e444c4401590ea25241808015130210f42868431097e1af435c86b30d56079c0f78957126a13f490188331dbe2a2c221897312de268c1e287b3064d005625f85c506020e441fb8441097e1adc4ab8015029e05744d383fb133e48544c987c90f4d0fee0ff81fb0eaa0b8200ac3010722110425f86bd03f60054355820109f2269c0f789351b4a1f244cf83fb1326250490a84c706da0e047c044f98cf21f32180c4bf0cfe0c040a784bf0d1a0e440fd8201265e26dc4b887fb09f225cc1f792d502ba269a43ac1ed097d1e9e0f789348d6f079c25f46a982e205743ba941d295519fe0f389568b8b07b44a444fd83fe08040da89ba89f3) (ReplayFast.packedGroup 6 0x9043c382e106024d8c13c8931139a0bbc37f85351ffa39948288009209514d619b886110c620943ff85348dff3b4476b8e0700123af229ac0d90002015c4728e428a67023c24d82ba8a37005400b86790352070419381d1026d126e6d68758836b25ec05d84111519020e0d488e9002a1a2c2db867b23ea06d4041867d01ba14d405d897b083634120dac1a923ea005441885b715161a2c54a91f7027603a4020854102c620842e681b50aae49ac28d85330f161fbc3bb86a30dfe126c26f41b5835247d400a88310b6e04ec020854125e247dc0748a950eaa228c25a8441036a2d4603887fa935329a4286c1ed16310ab615689a885c30b842864289855a0a224d8c2ad13612496156892488af0ab422b48e1855a23824acc2ad12b105b6156816c89fb0ab427e4b45855a2fda321c6430a19035615680d4811f0ab40474b43a9f614324d6c9ad0a1914de29b850c8047008c2864b4198e2143259ec2ad178d0eee15683ba96772f542864b37855a2ea2313c2ad0c4d264e4c9850c92a70ab44a945f18be2143248dc2ad12352cbe60f850c91470ab44514b1b855a2d0a585c2ad19ed2c161568cf895ff0ab45af4407855a101a57ac2ad29dd2bbe1568baa90db0ab44364ae9855a473a573c2ad1689230e15688c295ab0ab457a4465855a11922ecc2ad0bb12b3e15695828def0ab437b46f1855a1bc2564c2ad25991f6615687d890b7216c28647c5855a1f12561c2ad23452af6793850c95570ab4ad24a97855a3c1a548c2ad22dd07c615681f091e70ab44794a8f855a483a546c2ad2a292a0ea98850c8ac70ab42b14a79a2aa143241bc2ad106d29dea52850c94eb0ab45644a73a5061432536d4a30a19299e976850c94b30ab48ad4a23855a521250ed3930a1927fe156943093f70ab467a49ed855a4cfa4eecf350a19276e15692b8937b0ab499949bb855a2fa23a2c2ad0e891546156855093730ab48c049b7855a45f2251c2ad094526ce156911285bb0b74286420b841614324d7c2ad235522de15688b685b70b6c28642d985b2143216bc2d70a190a6e14d850c853f0a7c286429985321432027c2ad009d0856156821485470ab4151474f8e9e14323aac7550a191d66156875885530ab415442a7855a0a9a173c2e70a190836106850c8ea71d4c28642df85be14320d1c2ad034511061568440852f0a5c286429d853a14324d5c9d7034926a62b1831c85c30fac098827505c1227e29a80288c3f2af430f889e92b72d540f28a1c8bcb18741e644cba0e63c5c1c08f7087d3161c7aa85f515050f8e13b827504d60ab41f4805507c6448425185cf096e256c265867911ea0ab42f289a913562f6497d49ab86823cfc54c49a9855a302c1a0816d1609132e81c908b211a372c7ea909109960bcc70b889692b70fa44ad805493470b2c757495b855a179421a867911ea4ba2438c9a310e20b241658ea51d6a1744710487190e20b544ad460f8bfe184430789fe92ab25547ab8f6506c23d62437c0231f9611dc43749a7852a47424d1cf151c360b3479b90e50ba243ca3d4c02117850a2693382888b6b069c2da4083802a1ea2035c08b00d6020a00bc01714e9072600b81c88b2b005c2ca44d5802e135229bc0170a6d268600b8ef0933f005c99341b1802e06c24cec0171791024e00b80929327005c7764953802e469248bc017249d221600b923a889b005c2264883802e55da1dcc0170771204600b881090cf005c4fd485b802e2d0242bc0172605213e00b92009073005caa94831802e564a410c0172421201600b95908fc7005ca3347cf802e5382058c01701611ebe00b94e68f53005ca9746f9802e4d1a377c01710ad1afe00b93048d7b005c8fe46ab802e5142347c017288519f600b944482f3005c0bc41b7802e06da2f0c0172611150600b91da8a57005c29544e3802e37da23ec01724b1119e00b89168817005c8ce4227802e213a0e7c01708f9059e00b917482a3005c659414b802e44ea081c0172281037e00b86be8053005c0144083a996020c1c587f9004a2082041c1030ff2532c6058c27228a2cd423194cb184e451459a81a7004a2b1c0b383dd23ee52ec04180cd00da32340e78151107220c4a3b406b802e022c08187af004a037c33d94cb035245140e09111002a54bc0358a8f08ce301a035c02515fa01ac3d7846718a9037e045814b02060094011850d2996089c06f840b096a27745c8445f802e00543d285e129d9102e1138023224252bc152c023002a22e4555933281bf008ca65917d01be4b3493540df8cf6532c11382a501be47da152c023054621bc74f4227a996008c286909d035a2fdc0b6c1bf290a495a0a5c08b02061ebc23392df29960f740f08b090c5a2f64041c017002a020c01280230a1a16dc8fb94bb00b247f48fa91e502b2387420283e31751040e3fc802519362b3c9688017004a2b3c4dd87f9193654bc8a28c95253a119a045cc7d0ff231dc081808b0ff231dc08187af228a119c6bd8ca518e5040e0128aba81170784596402782da040a012c02707d20092013c027002a005c9388226804f1fe404580270f922e245bf8b73170e1b2c5c64027802e18c4011850d002a3e2c0e49455268a3c1c18c88b705750096012840b0295009600b802500fe00640a5801524b2056c0aa868f0116008c28695770262))) (q (q (ReplayFast.packedGroup 6 0x2d419083ad063d002e3c18219067e035c16e807100460a143c3800b0ff61de43c382190ea6138c06b82db05ba008c3ef880f237e161c12c88108bdb19e41a89111002617b210cc7870431232602093c11c3910de020917b03224f0210cc0d705b61e0c10c88c912a2245c472883f108e1de48d09191086e3c2c8998f44922f40f41b48f16886f0da480780ad086d2396218894312522772464c2dd01ae1e0c16d807100461de440787df0ff5086610c87a502ba138c16d82dd002a01c4011856f14ce1aac09b4895824232e2412c15d07e9086610c858380e2008c3fd4233826e15ba10cc2dd01ae0ba416d801500461f7c3b88b3f10b61e0c10c880f0b06090412f823307d9203e71a8f5f1ee23eb47d780ad0525160e407858d0b0641ca407cead06d639e22c6c03702420cdc432917f221a250c2c6421991f225542e2897f101e02b401b812104320cda407c25704b64332404c809163229a40f6880e90232b7c2998b6a8a1b1434407c071166920260388533154a078462847698ed22b7c29993ae8f4f409c9bd90308f0b1eec1e047778eee3ea41b68f7e8eef0e041b490988c4b3c84779836b1e79138e271807100461de43fd848f2b4615ac96245b18b620e0477f8e1f0c4a3d0a271c0d705ba008c27145178a2e3ec47c1836d1ded16c675691070c4a3fca28bc51721460da47a3458d8da6441a271c01500e21fec24787712b461e1caba84e307de27343d290831f220dac86845879ee241cc1bb904c8acf2dec5b88b850ace2e0a2c1c36b2079145e1b583811e450e7e33387a71a6e0dac6ae40d780e2035c1cf875518ed0e7e1cf81ef01ae0e7c29985810eaa1e12269c755091328e42c48a2c81af0e7c29980d70ef2160400a848909a6164c2c1851724ea202407b86510cc607b44df8f410381160e26985850b26035c52244d381ae15940388587190612241cf853300e2461459a4489873e14cc06b87790b020b6c03884d30b0616442c38b2118be05ac2d880f9182e31a4190925109122ab43168bf88b07035c1cf80711496134e29985930b0a163c51789e101f249440f689c8873f035c0388023073e134c50b8593143d134e1cf802300e2035c2698a250b0e31148c28fff1629134e011859314510e7e011807101ae1d5461e8a2109a6163461d918503ca2c3a06bc39f0a66035c2c080710eed0e7e06b80710046314206bc80f0b1e16142c080d700e2008c408839f17be160c0f087c9153d0e7e588839f1619204606b853303da04dc09d80ed163e025c530480f8b02035c0118755101e2c3c0f68a5f0f9204dc58e80ed0b122ca2407c755004614cc62047cb82ce53da3c2ca3f01ae2cb23bbc0d716691da60388adb0a662d9a39fc13b13dd1cde03889e50a6628921e7c3cf130d1cd62098ad48dff105c11f46819b163672334d4d5187919264dd81c087670ecc29c8bb48acb01c4525453b80e22f7229ac79d28aa261a0abc157005114ce0f381e300e2292ca878071192d146e00a82db29ba216a26cc3190551130e0b085c70cfa2214032891688af1a0409843e18f3a51541e743278f3a51548c54325890e1fac2b242ff822638340848e6c85df503c2ad41b597ae41e41608e7281d73fec46482c11cc5038e2db80e3026d03a636e878a81c719ec07480e30d3e2af2071c0e901c6004c07585b71372155a075c6e3042a1d52071c0e901ba038c2db81fb0052012c55e89bd0aad03a617785b701d21e2c13c94ba81d30bbc06a80e90ed2008c59787fa81d30bbc06a820b03f616dc0da80e901d61ddc06e88210fde44620dac0dd01c61cdc39a81b485df1d542db90e9226d083e3bc87f0836b1a2c92181fb0052012c2aa40bb8d8e13fc37694d2811b1b1c2828c42809b10ec0d4935b228a020c012868b0046013422b808d11d20aec59e823f00460aec25c878304fe0bfa046c015008e12d42a0404d8106008c21d914503524d6c19280bb0c9623a400a81c105c200a44078017036a136459e823f041e013404682ef05ff008c26184b50fea3482177c083004610ec8a281a926b60c9405d864b11d200540e082e10052203c00b81b509b22cf411f820f009a0234324420f804626f4021805502761e1414141b58106008c21d914503524d6c19280bb0c9623a400a81c105c200a40da86512566005c15d804302762be410786a50d5a1cfc027823f0efe1f2a107c023087645140d4935b064a020c05d864b11d200540e082e1041e00a2170c0dd1a1d083e011843b228a06a49ad832501060aec02182e1041e23a4351823f0dba452c05d8025002e2bf43fa89a504a22ae45c683e1096a24cc17f42e1804610ec8a281a926b60c9404182bb036a02ec0e086510c9e009400b88e9002a01c434580df135e013c38d880f0086204402a86390fea26941419311112a07441708a7f17662eec64e862d15010b8627c8304836b10ec8a281a926b60c940418023002e23a435386af11c208fc15d89af009e010c02a93e88177128c1a988e10575005e00a801703524d1433c808311d22a2c34581cb03820c9c33e860302fa074428d82e112f6104405d81b50cd2110205dc015002e19e40d481c1064e0744474867d03962a2c0418a71268a180c0be851b05c202ec345897b00460a643f5899285c316f400a867d015219e408388d90a7614cc01181311c3a) (ReplayFast.packedGroup 6 0x97c3f0826181324a1a107c6890f4a177420b897d041e553c11f818f0691097e344801500ba54ec1d9867c8473258c0c34233847608e437f843900cd02763c387791fe239341148fec807f01c401187fb0d121e94204815d0ef21e1c20487a50bba173c16e81f70e1608cc13f82db0eaa201c04e822308f225f40058023007e1efc12ec2230d92095c1b7825d218643246e98f13202d097628284ff1ba9095e7ef8fc51fba08a4721403f8e16008c12b8d2704ba13cc1b7803f1fb9097670e934d123d095e30783bd0a424d32119c1f7081211e44be870b0ea60b7400a807100461bfc1478281032249ec3d283ef04ae2e3c3c387e1176a19f405a823284af008c1f7800b0d16183434483c102d6125a111c6c911d623b414a884103e64d9488682571c8e396c00086f30445095e0f993651cd5030e41287a4813b11e42048755100e25f40fb870b00160b6c16e80230482096c12482571f92091412384011f7238fc37f8191008202b41f58b8f086e027412f81070185095e12d82410046095c37f833304c2195c32c83a3085e30546944257848217dc9b041f78812002c16d82dd004607dc3c1827104820bb44be84550bee09746eb82571b8917de20b939688ab1b5437f833285db090422a82ed06d6421469d8d390d2d0bb61208d5f20ee17dc6b08259066637f40c983f484e307dc3c1800b05b60bb422a86d306d640c483b8eb321aa1e44883877b221632e4178811d169a09c46fe47918f060bb4369836b1d6641dc16d9031024a32e43bc910a8da70bb43c182db214e39ec81f90110da600dc056910d107e46840c38779214911561ae8377214d0bb63c184090eaa0b6c40382ed0e7e0d7473d909b207e404422a80ad03e61dec41f916d21491cfe82790c51d1640640f980ad045220fc86691a10ef6061c8694455a13e39ec84d8229207d019e00a806700ba0a1437f834511021e4442d42ed92fa07dc3c1840900160b6c00a802305da1b5422a806900ce08bc42d87910c2a1bfe2ee87a488ab008c16d800b03ee1e0c36a897d08aa180430983ab262111560fb87530016115437f820f874649ec10744558046002c0fb873f08aa0e8c0b584928e7f1d3c0b5879288ab008c16d800b03ee1e0c36a897d0812005422a911926722ed40be80b5047e19f435787a088ab008c16d800b0f0610243aa88070e7e05ac22a473fa0c63a7487b822910ad1b5634586890cae19649d2842f182a3562176c00b05da105c11d42ed8ea61e8c02e80630eaa201c00586af04720e8c3c3875500160b6c09a86d505da2d7439f46d58a4a41bc737906912c2371234bc333032a0fd20fbc78303ed0a3e3d28023104a10220fbc86708121d5416d81f7207e39bc802836b06ba41dc827880720d21b542a2828f05ba090e011824283ef219c204875505ba008c0fb8fd71c920dac1ae8ff51fc2201c7f5822904870904ad6824683ef219c20487530eaa0b6c12181f7024a08a43d382eb066e2194430917f23421a5a3d3d01106d61e9a114c1250a8a08a40f941f7848610243aa82db1cf639741b58eb3100e3a8c0fb883f134e1de475848678f06219c3c38ea890cf1d04433942d20dd219e43387871fdd219e16d824310af1e1c3bc902b26d64412264c4ff0d8e132235fca0516cd102635f8409232e1e923f0c779246a1fea35fc787004601c435f87fa87bf0f7c08a87e105ff04640878d6c822b045417f43df87be1dde706812b26611dbe47289d48d7f10243d28835004605ac3aa800b002a459435f84d529564f5c3bc88fa8d7f008c20487a522ca06b4331867900160054038856f027604dc35f938100b21dbcadd85770bfe368a312c0710d121fea204c16b002a008c16e8b51167e216c3a9874f02ce219c5d283690eaa002c03892b30fe21e1c28b8783025a189420483a30e1213ac273885706560f9c31d807d0a1a2c643bb8ac4865701c47de853312622b6c1958aec926314cc4988ad706562baa498c58f0b0a2c7a42bc02309a61cda312c2dd06d2008c5a880150ea61e1c28b812d10ce2cfc42d8ba505b601c432595a303520fbc1f681c102e21894328941d23b2292c269c4d30b1e161451744098922100c204477783da1ddc553858915691dde2c78585155118963c38a67026e037442b445588a6264450084470a662bca1b4c45506d23c441b58f1a86d30da469144098eee18921aac93d1e0210241aa4929873a23da48bc0632621239629989f0902350ec4c381ef2ad51a5e34b936487530e8c1d492ac8ecf008c268458d84fe091440845878e5a262a271c15b044e55b442744798f2220d220ac79729010dd609d856e80171d54005431fa20e0e047a142299b0a000a10cd3552a660c8206bc41508f1002e3bc800b04320b6c06b839d07360c7206bc21904521e5400584e301ae0ba416d82dd00460fb41f7824106ea103418f87df0f0e17b43c1880f29a20f3c839851b8b1a3ab21bac023043208a43cb879900e21fc43fd431f881a1252114c00b04321d4c16d80150046216c49e87670a3608a41f6400b84321d4c8df821901ae0b743c387790642051c0058357221e103428d400b80160b6c3bc82dd01ae1e1c1908219004634b40b5831e86430c8477b8fb106f23e42190c3211e8e0ddc797432186ea0e04868431fa73e00540a3804100521e642e59111176a)) (q (ReplayFast.packedGroup 6 0x387a05dc00b007e1034061878305ba09fc05d40c3875a502205dc03f0f06002c16e80c3048a02ea061c3ad11ed02ee2c187eb0ef2008c05d8b6b07ae0f14061923516ad030e29983d715b902ee011878305ba163403882dd05b61e0c2c1812b007e1034011800b01864f5c05d87eb0ef21e1c3aa9235035249447638219019a07040ce8199283a19442ff806d243615dc39f82570ace088c1b785890b1e2dda061c0bb0b061fac3bc8787007e10343c1875505b60b7403880230f7e04ac3b4923506a2006c00992410e7e095c111825d06de13cc05140bb8b061e1c01f931b081a1d5400a94550cf217b424680bb0c5e030cad5928b014a17aca61867c8187515416d82dd14ce1d9a05dc583007e1d5420680230bda12341d780150ea61d3c0b386890e5a002c1d891732642446c288813b23c208ba033c6530f324f7201fc7830b06008c03882dd05b6002c01f80c30176041409284090ea61de40c3897d00ce105c41a87a524f608ec11f88fb0bba1f84142826104bd061e03882dd05b600fc08280bb0b061de409587df002a255459f81870dd6216a095c12b1f25061e0f982f10e561d8447f91af030e02b471583611c7507ce7c383611f6d04963448687198232bc66f915319fa26343c38cf0820b030c01f800b05b60b740118125020a1a2c34486570cb24e942178c1519d9049605d80c3007e102416d82dd002a172c0b48a89194632fc42d811d0e061bf467d8695197104160618409001600540388023020a1a5c3fd8b3f10b6049411683ee820b1de43a9883508f2030c204800b00e2008c3fd820f11f502ee03880230ff6041416e8755081200fc71487871ee21e0c7b987791eee02ec6718ce1018600540118b3f10b604941f7822d07e904960c781950689041616e8755081200fc71487871ee21e0c7b987791eee02ec0618753001601c401184790ff649ec10787f081773da447c88071ede00e42a280bb07b617ca061c78305ba030c0828244818700fc06182dd1c6e3dcc09082db1ec232e43bc8fb2820b0b7412184088187041438584090ea61d3c00582dd002a01c4011812503e6063c0c883e7048e1e1c3bc82710ff6059c3c295a301861fac1178b3f037606f40aa815b1e3e15cc384885a83e705ac011810500e207cc0fbd1e90ff507ce204802303e6049416e870b07ea0a045448105001601c40fb83a7092e1a243c387eb0ade2ed40de81bb002a01c404c8081026e02d433e93810c7215cc30a41f780e21e143fd41f38e16008c09281050ea6005403886110c260e943fd87790e1205443f84125820a1c2c01f82db05ba01c4011824504fe04ac09281750f7d04962048015077a0e5c3db885a820b1c2c01f840905b60b740388023020a09fc09287a502560574693412b80463d647b48e2d0ef21fec0568f970fbe0a4a092c07100460b74204870b020a09fc01f87530eaa1d3c00a88f90f0e1de43fd85c502ce2cfc42d870909de13ac273911b024a349c7c784c91c5904960d0804101421d540058015004611f4195410587da0fbc0c88280807f0b7401181f70e1604940f9812b05020fb401f801500e2008c11982dd03ee1c2c0f9812b050201c40118247001604143de822109d61fec8f4822f8ede04045ae42218ef21c22095c1250812002c03880230442063c0ca812b045e08dc9c3823b07560e8c3838b95271a1fea117c12b024a10241108195031e00fc00a8069045e0eac11a8b950f36216a117c02307d904ae01f801500e2008c095822f046504ae09284090442063c1f3800b047e1c140ca8707172a09040f98105007e07dc385875505ba0054038802302d606ec0de815d02aa056c417954b0f0e1fec34487b9262255a4248865b133e0e7c11c8507049204ac572424989a628c211ccca1196208a46554221820a0494038802307520fba0f9c105024a102402081910ada04942048191008204140fb82db0492096c0f9836b0ef208e437982211cfe394c3958a850e9613cc9198e0484431bcc12d86c90046250c8cc883f10920a5446683ef0e260e2c279822124663b3211ccfd91f7608e472041f383ee09240928409020a00fc3a9875505b61de40f98fc11c9e3fe411cc0ad0472250a0f9c25b032201043648023051e07cc9b28ea71cc2446c2798a84851f1bcc41f8849052a2334266871309e60fbc919838b04423b9a124c03f03ee1b2416d8779051e0dac8048e7320f609247e8428f8d923f0c8218e631ff6092612489a7107e4d92138c2db05ba008cad68a66820b01c401187fb05ba102416d8a670f0e04dc02c812503221de401f81f70e161d4c3aa800b002a008c59f885b07ea0fbc91b92e323d217fc275911b26422a540824125807e07dc36482db05ba23e44bf895504b600dc9b280ad108e4644477803f002a01c401181250dd608ce42d8b3f0ff5049620482dd03ee1c2c0928285008209fc01f88f912fe1b2412d93651092233438984f3101a06340c982dd1316005403880231a5a1fec1a28b3f10b5049616e800b03ee00fc47c897f05b6255405686c904b64d9441f91a1030e21244668755002a01c401186bf0f0e1de43fd8b3f10b61bac3898125221242841b090ce824b04942c789f2807f1de401f8479081225f40fb870b0ea6002c16e80710046105c41a927b0f4a1fec2ee868911f608cc10782852a7a) (q (ReplayFast.packedGroup 6 0x45602c8404817b045400280bd041d03a60388675298e03a20d0c1a117c503a62d380e902a707d42bb40e98d0a169c0748153016619d41098a6d05f1084e41b81a30c0a2c12107c2ff1afd054e0a985ff0b4e47720a9c5a70af219440a9869283e3082c17341a195e6038463e41538b4e18d48a48553026e1a3444992cf139501ce0398dae81d3169c3b980e90af9045608a877681d3169c3b98153016603a40d041cf96c216445b140e981d2054c038878305a106863c585df1591054e14b80f902a60684074830d06221dcc97080230fe602bc12085a72ab227341f7827d04fe41247c690b9262642dc1148e8482a7068414d87730b4e07fc0e781f10f6e169c0fa80e902a61dcc2d385770cc219440ff81a1039e0a6c0f8831101d20c3407b80b30502083c11c83c10f3605e46ba87a4841f01c41a692890809073e27581ce83e3216c06f871f0f15073e38d9236834303a418683110ee607fc0d081f1039e169c3a9844d00460fd42ae8975077d07c603882e6839f169caac41a180460a5c3f980f9015e03a4186831101da1dcc2d383ed02a61e2c1b181a1039e55646938f8d1d0a374485d90b9130642fa0e7d559014906862d395bb0c664aba0a9c0710f060b9a074c0b30ee6169c038815303421e2c0fa85770ca2198c07493b3042d03a63b985a70fe603dc0768311061a03e40748153016606843c587f9039e07d42bb86510b3a0a6c0ff949b041609dc38d82790cee101406f81f1069a0eda0f8c0af03e248c44e641f19d0a37440f890b883eb17fc8ee41f192c242da0e7c5a70ee602cc0a981a10f160c3418880ed055a27ec49d80b3034219dc20392bf0cea02cc0d0859d03ea27fa0d0cac905b1054e2d3877301d202cc14b82a102a61d6414b85a70ee603a403881ff0f161fe44fd81f10ca219548ec94190aee073c39182771a0606844e641f1852e1dcc2d3878b13f602cc0768153062201c40f88da912ca061c0fac071008e012c99288710b46291c6398c35017e07cc2c88c6483e73aac1658e6c83e31dcc2d388b081d31b8c0744187935e44dc074415383fe1eac339859d0a62181427586e30aaa254c02583b8823b014c2a68132822736341598d66817b08840898004801b02f400683c3229626ec4b287a502a6047411b891d152e0a946cd8186833f07043c39168830f01c48cb8c8882a7452c4dd87a5277e17f433c8d9b0dce49ec18c89652a2202f400683c327ca176448e8a9702a611040d7916482a70f0c48e8071228a0a9464440bd817a29d4008893f001a0f0c8a581f10f4a0c6415482a7081e37c411b811d9b36273205ec741001a26ec3738965057d003605e800c81d71b0c946400da8b61e5400640bd830e11040f8823504d608b453a8011229626ec49f840f045e08e41f7400d830e07c411a827704d608641208a75008600ac8a5811d02a603ac801800d058210f43668549200a36cc37995030a0a067a006c2192296054c80184bd03f207c411a827704d6090453a8043005626ec45e90071b8e3f3c83a813f015a141402986f30d8e07cc00680bd068607d414686a0823b084c16682b3041e04746dc42138486397c6bb8ea51c963abc17585050d8e1bcc1094243856a10f41fd8e5d1ad64dbc3ec808c84731804a75418783e208d40c389bb22ca015211ac2350432269411bca75002210ec26c42358432269403887fb14ea00443738319054e11040fd8167283d08ce6668b791a9508be9df87a4845b061c9a287a484471feca0f84408443044c99a42198dce086433d83190eb108663248187a2961954331818728b623843c38554830f061c18c88b709722692107c2b3200640bc7df808d1b7107ce0f8824114ea010c8a581531b8e41ac7e7907500a6482436385050179067633286590cbe195420c89ec830f06bc220415394ea010c6b689bb1c2a00ac00881f1229639ac25e8e710d9a516c35a878d0f2a398c0fc835f027e399413b826b1cde38fc0a980530de60ba41538e510e520a2c89e417d84ea2c6a0a9c92b229635b49b78e6a827b04f4188830d076d04f6314873b176904ae4ed8136820b1c443df40bb878612fa05cc0b906ee0d746a240b99a020d8467340679aa20dac675403f92e2002c47c80b900ce00fc3c38f90817325c42fc800a807f23e44b8800b13162e9405c806719d602ec01f8440817725c400588f900ce3e641718581062601c421d813710de292c1f08c8880cf0b144bf403f88362ed2005c16b001600fc3a9874f002a1de42c1816700ce1fc204ec17d21c1002e01f802301760e6c1f6803f01760e6c76382dd0eaa1034aa68013127a1e5401185ed248200ec2c18787027a002c24880c30fbe1e0c16d824105021de4aa7818124a2026c04a95490abe041404e8153030e50ec095956a830f41ec80483031fa1054e92880711782244c095c12303de14d4739409d85ba0b6c3c1803f081a160c3ef800b018602ec49e879507363b1c3aa85ed2a9a04f43c38013248200ec12087792a9e06041408095020a04b416e82db0f06008c01f840d0016030c05d893d0f2a0e6c3aa85ed2a9a004c92082412a9e0a0404a849124a255242af956b12261de4092809d05e23eda092cfc105ee40d204ec2f105d60272082c80f09960c7c2d886c9221a211441681050f3e146c88482f12059041652381530242) (ReplayFast.packedGroup 6 0x7e0548a1113d2286c077801f143618b44e8401f803e1102077ca1b0c5a27440118a1b239a249c05384311152190422e80a90aca00543ef81712406494424982e901f203cc0778227283a05a45218145146505a6066856512264d5c51a40a9943602a4514856502d2291c30c825d949e505c3234169815205a4aa88233945215940e3c1ed13a105a6054852d13d215942998a270c46488c0f08923138e233ca2a8915237902a62b29145143627a4527837103c2291ca9189d08117022c2e392532296196c3278b428117022c054804302d229d489b817d04660af415c8cbd06f233420b4c08b09e6172c2e6864f0586166400582d702d229cc1ab81c7055e0974064c6cd0a920322161c08b05f502a62fd86050a4e02a43908ac2857b08cc66c83791ac50ae63a082cd046633541bc8d2e855f32f4668836d1995097666c8d6306da34f20e3cd5b19ae0db469a40a983f617ec30285270a461b74327865f0116071c00582d70efe1c64468408b83f6197432d85c70b9a181432785fb008e058c04585270b361f3a045c5cd0b8e011c0b184f303f6197c327809b0322025c3e2929f0aea13840e2831f00461b04054808b1ab633449478d628117171c408403f811612e412e808b0876008c399875915fe1b8c56489b711c20ffc01f898b174a02e41578bb48117022c12e8733004623843ac86e30dbe0af425d408b84ba1ccc011808b00aa19e4304849b0bfa4c742e38023159e0abe3fa87dc811706fc01188e105725204157825d0e661d6436f8d250dae3d6c37086c10ef21fd43c3808a857312dc0df802311c20b0c0d782af04ba1ccc3ac86df1a4a1b5c15c42c391ea45148dd42b9838a378c2ea87870cf2051c887918b150e557c1ce813b13810abe12e873305b6008a12fc9bb037d097612e8023045a06fc12ec0230876238412e86e3117200344de89af1556004c02a8357045313e4631896f04520acc822835f20a908a627c82291d21097601188e104be0fdc12e82af05720e044c442b98876008c774836d06f20b3c7ab42af84be097401188e10876520425c895484bb008c12e82b3055e238421d83f705863464a40916306ae0d4c7758013228a0de415c8b368587008c12e82b3067e12e447c425d855e008c16188e1087632fc1aa81bd03765204397825d097226021aace290046238421d825f1c22217c1b683791a320b3e2fc916306a60d5415cc3e522ca0d32157c02311c210ec15c82af059e097c2f783811ce50b3e66382c3037a06eca40872f1a3209741b58e72858725344b982b9055e3322114c4f90ad20d7c7404205840a3d3c16782c91ed108167328e83058638b2045c023011608141be836b211e39dc81c82292119022e011808b1ece3df41648e2a811707e41b3878f1f463dac7ce8f9b1c5e1bb409684ff0072151494984270be6022c3ae8a52857b0af44814363940e283c5288a491486168451e43459436350c61342bdaac625c205dc25700d7265425c87870fea12d401183450bf22e4409b813b00b201ac98d825f08be252a035c13b026e0164012843b002a01c401183f701760d3433c93dd11c214fc35e806b038222bc35582bd03c213d21a6d18b130e07847bd4349a8ae485a1a2c345069219e40ae85e712950d261e787a507ed0d160388c88830b0af44e28345069207ac0c289eb16b627621a4ca6b08c2295a1a2c46313a50d0e1c882e686673c044cf852a865718c44ce431fa76a089a110c221129e27a2181c67506061752189c67b213a0c0e98e81ad05450bfe89f821485db01040a542e78cf6091a172c6e3008e0852171cdc705bb0b546b642db8dc61d6216cd195009e004c471410b821639ca168ca23037d0b068a281a900464b2c238880b070a0eea15fc0b311450aee012890e84530b1411442ad8c16183a152c5cf22450a4ea9c8256811b00cc046428f87c6008a146c4fd00150a2e22584c0841f1e64107428593620b5a13fc679087d09c6313802284c30aec180425f952e002a12eca910015096e479802284af4b6c16f424987424b4a123c14b03890806100879501bd06c63f1847d103a05c488c89a1073606fc20681b0848b005448c4239878a0e0a084c8bf0a1222fc45588bb115a131c337854b021214ba11bc2d105cd032e2ef8553048a08e406582470d1a08e407085bf0d9e16ec9f989210e2e2c9459892eb029e26d2065cb39045e032c11b42478d1a0384584424581961a3411c89cf01c24d0a065c2390fbe1274117955923fe45c43c485a70f0e15842a980cb048e02bc24a87a52ae201c4346824521bd091e31a83e7002a26aa065c0710ac2522c12383c30956210c25780ca848f01c42b0948b0fbe1274123849507da415a123c6352ae21e9403882430f4a01c4342868d048a43bc83090e71aae351c7f4824f171a038480f4245aafe078c07084331431090e17290b4847308bc11c91710aa6491459642398aa608bc596822f046f1a340ef844e846b00540d49579152a2212117c7f9046a08bc28c8a28846b146411a822f0aa64b3a11ad2810a322744117c5530b66556408388930ff250e2110c10704424a6a043c087245e00a2116c2b114464b6a110c94f2755086655e91a714ed084e3aa855681a73dd4069420f88461f720fac1f51ce604b475641f582460484839410f86263994760810f2099))))) (q (q (q (ReplayFast.packedGroup 6 0x5154523800b067e494439b82eb029e09cc101826085d7060c06b800b06022e8c0cc41258efa05ac5a880150d1e0b6c061883d03065154523872101ae002c19f870b024a1cdc094827d04061f0c139c431070e4b0c97941299746090ca47412585b6030ca2a8a47088648d488883511452497400995492ae650a42af90cb024a3cea06bc83d03065154038877d0f1205ac5a880150e160f0c1ae83ed01ae0d4c888835104ee1c8413d82730d1e1ad40098f8905b6084c22183172af255d409d95492a7e157c0948a292ad6291c0928a33147a250452441258862244ca03812505e20bac7fc412982520d7ea1d81ef130d0c5e0b5911128aa074c1af8129862e132c0948dc886bf04ec39b8a29148e14cc4f089e30d96279a1aec77d02d62d441cd82db0fa6520495941d3864e14cca1d41838efa05ac5a8801503060fd41f7839b0d1e0b6a0c1c83d16a205ac00587890efa0d740a4835f0352240488c81d306a6273424786b52a7e465c1308ba302760cbcab5818313a10d9e2a18545218d0d7e5a8816b001601c43c4877d06ba1a24268813702764acc5d182db0602090c188953f0c764e04314829100fa2a0c49d897b0a1a299452e8a5f0d96298a1aec071222206ec16f890104c22e8c1ba42df8e5a1a240a381bb037a44bc333848b0c5105260a490e105be44bc9c6435b82960702182c30521f643fc81280091d410d5671d8fb71f6a3eac3668bf086630e044594323849249a218fc6811b16373c1c08d90862f04b40938dfa85cf457418042df875e438216dc7f1271a1ed216cd0cb1e5a0db484042c7914e02e416682b584aa34fa0bec2b5173102e60be856880cf02e403342c5873246c4a29406780ce34ca15bc7f309f6008c15b80e523ee18ec03e89a922010ade00a84fb0bc2008c40442b5856a37641298d1f059a0d7ca1042b5858a0b1c746835d08a10ace68f836d0d71095612a837906be411212acf1b06c23c42112c9a511b6251415a8c33127105f60be8e8106be3a420bec37906da39d205fc277158500f615982cd206600f478685510d4e452c81486d100e21f1457a902f017e2694a19836120265204887840d204620cc252843b0c7646f4a1d40bfa29640a40be80bf1b7100f68a590290da20de41b6901b202605f46dc80bf15860b64817838b073a00f47df88970de6095414a8224817f090413b826b205e3efc28286f3017e1c4a121c0b304c1088658b919b07e107fe35b887a83b70b6c25c83ef00e24fdc2b787a502b2058416d84b907ea0fbc03880150eae51043fd41a58cd22c3a0d0c67500e21a1450e81c50cbe1994088913f00e219d40e284b3029616fca62417f88864e34201411185be40ec11b40f388a626442238a01034102c6058837306c240e2058c17f208d009eaac86350cea01c42df822f0f121e1c2d385610222009c0ff88d9136a056c3d2831f01e64c740e281a50cca06b44eb89ff068e1f3c0c680b100ba076c110906121de3b747f491991d35076e121905503b63b62110c35b095641140ed8ece83ff01c4aac87870561076e08b8a28822307ec0ff82b6804f08bc03891ff0ac2522caac85a70f0e1e243c085bf0aa618d43f986750d0a1a34088844304420ba43d2831f05ce26d40aa8a871bfe37246f38e011be637f465d82cb06461bb4256943509ee140c5148af71626045c6c4831707fa36c43d6824f004e076a173c22f00e247fc2b0948b2ab21e242df87a5063e0b9c19183310a0a0d5483b433186aa41b2191d1ff063b1fcc61b80cb18dd0b9e18f822f23fe15843d28071291655643c485bf0fe6418487390ef024e141451480cb146d0886088822f00e247fc2b0948b2ab2169c3c485bf0aa61fcc08093a50f4a0c7c173831d064608847658ebb1dca049c046432382020c8a088c67500e24c7408843238442362218ec10104423b8a088c367063e15843d295590b7e154c3f982fb136a055454381111a5e049c65d41118aa61fcc23486852ab2169c8ff85bf0aa61fcc05786351a8e0f9c17d831f0ac21e943c0807101960444080831d23a60e84616844907f20cc4570411182220c8c219845286cf1584aac85bf00e21e944da8155150e0c7c6f7906721be0d5609384ad14510c7e11785610aa61fcc346943b2316032c63e8f5301c2324a173c07106c9034ea9282e680c301840a1916a80c31f5c243916b00c24ce201ac03501a6376c0628db481a700d41bc8e01018a36ea03acd6f1ace0de46bc406f8d4a0aa2024c0d30196012403a8a3700de2aca17dc52d2712285216dc15d0f4901d60248a7b00ea2742167cb810b222dd2161ca450b0a425a150d1f92359021e0ff82a10f95016e014808700b618c426f42bd83c607bc56d42b98ca25752157c2af07a60f5c1e28b56855f0f1c5b483cb16a506ce4ab8464834f007c4f5416980e2007c5264145803e27e207cc771151e122c1f640bf8a0a23b44788899102e540c05f91ee81e701c411b40ef88662a62054d1e90add024e32f805b0295007e00f843b145215940e3801f0aca005421881af02d602a407789e92aae05c490192511422449c221840d082203343d983c528562824258888b112222b444380a71c4e1f9c522875b247e06cc1138093146a18845d78a3e81df007c21d8a288153007c21d85331451007e21880a91436007c0d388a91421) (ReplayFast.packedGroup 6 0xb6401c80c11036208c8d084a913fa1a747f2405b8056002409483f504f6479a015c0870012002c0b5812900e200ac3fd87890f925344a1e813b026e0fb4a1292b317461b94a9f83008057002400980150056016c0548091037a496c10b88748153002402d80150056004c3d2878929a204ec10b899a8123002402d8015010e002c45a814b0382089c0488ba304861e2409b4091a3ce002202dc15b152500ae33c88050c6235d4a0240098012021c3d280a90c62057401587890cf200dc93d800b002a016c33184d5231a23f43e7405b8012021c3d280a91b360574015807102521fec24f877d11f61e243448679125a0c6401b927b1482002c0b58013002a199c0a680bf05ce0c0415583110dca0bac08783df055e024402d9312817f366c33c8015174611ec025919f0e4250a40b9889e815304a4038856f002604a4043800914821e9433c80710ff61a24015849f0efa23ec00581a92472123c1928301174600ee4e68071065e28a44e881ed149500ae0948071010e00243c487a50cf21fec0b5802b00761dd4682403b8012021c3d2812900e21fec01586311b36057424f877d11f61e24005816b00264c4c0cd91c727ae09dc17583010e020f7a004c12900e21c2c00483c30ff602a4a2a803b0aca55ac523866b1452506c8f483ed0e42293c16291df029e4974a5b40a980e204a4004802b0ff500ee094878906be07d2015c07101520fba004c037010e04a400980150e1600ec05f8b3f0f121df40648009018a037c37586fd0e361d0c47c89811fa60484015815b046500ae090800b06021f7c0b580f9005604f4a2a956b21b21c9c86d413d814a086c4fb40f9837a0054038911b09be34143ba8ddf0c5100ae07c90d70056432207cc2f70ec223fc46587ff10c2000c19b83672ba1031604380c90efa1a243ef80370016004c39287d5284a035c120826f17460b5c1979501223603147218d6f1d1e2fbc72a40c5818a00ac82890d7112a406a062d04b202e2254864402b8d9a15243a391930005002600980bf167e00ec01b8015001203e406f40098026021c5d280b905ae318c15a800b114e1df437e871b042e1a7c01582d90a92002406288de81f3021c0098ba505ae1df400580bf0ec60ae4a0740c980262cfc34480870016005427987af0e421f5407c8ba5114e0b5c34f80c881f3021c009874301af002c4c583010e7a2ed2064cc630172032416c403b817e00ec094807101ad02fe0948b508077004c094803b174606640099455025200ec5d18047042e09bc4af80bf0f1207d41ac83c5287502feab98a28807723e44c08121095e28a201bc03b037a06ec36c86dd010e002c094801300e20c0405f898b1302019c47c8121006e03e42b789d1003e28a41ea81ed094e293476a848f064903e601b803b0dba021c005830102d61a943c4871d0e3e04ec09b8e1d01ca54fa01bc03b0dba021c005801502aa00dc3c4813b026e090c20540378db2515401d80130dba02fc47c89810242291c033898b010e002c18086db0d8205ac09480710ff655ac3c4877d04261c7c07c82af1f32436486d90d1006e2fc207cc15502b6053c00a8071247204f49b482211e3e0b0a05fc03b0376053c36c812900e21c2c1e187fb0f121c7c1f683f512025154a1e81d303ea291c39b82c5162d00ee36d86d90dba1a94043800b02d604a40098071174a1fec3c4877d0e3a1c7c1f68301017e54fc09b803a817f4acc372403b8076002c1808ba507ea515428b836902d60aaca9f837b24a20f7c18f81d30ede09641aa40878026021c05f800d15ea02e415a82cd0f06229a043c783025201c413080870db2290493d87a5063224b431284410ff619e4a0f8ae8810f098404380130d660ce41598368810f004c0c281870d661adc0de81bb025201c422087fb0fae1a243be8a59010e1c7c07c4187837a06ec0948a410db249ec0ed8d2d14b106160de81bb0252004c038867f17361b64520927b125a088c52c41298026008c25c843b0f0604a4130867f173605f44db86d9148249ec5da41298f0612d425c802300262e8c0068af52296229c05c822901860b340ea918904aa1e2409d83cf20a9004e41e8013004612e421d878302520a140c1c9b702931cb419c814929021e645da81ff06ee0b4a0a4c33104a60de435c8eea8253004c3c184b5087612e4011883d00e2098436e8ba315ce2bd48a584a3135e06642ae9145134a246c3c4877d0fea04ec4ac834d030a0c12061c67b05dd004e5a880c30252104c20687890efa1e0c93b94010026061c13041298882030a092c5d1148d00f65eb81b5007a2ef206bc0a91399030e41e818328aa030c1af80c30f1220f40fa40c381ae060c5a8816b0efa05243c4800b018604948da81370276509468e8ba306a6520418092b30dca54fa092c0c301ae060c5a8816b0efa05243968689024a04a43cb85131a3904a6396868906a60d5c3dd851310b9049689c81991a3a5202061c83d030651543c494d12ad62d4400a868f03061df40b582eb018606a491a957906a6049435a953e818701c43be816b16a2005434782db03060bac061872101ae20f4a2a878909221cdc0948273050a0b7c31483211b0625dc2bd82c3091104a63be816b16a2005434782db03060bac06180d700160494094828504f90baeaba8a290a6627a2139c83d0306)) (q (ReplayFast.packedGroup 6 0x7540bd8995097e00fc3c3845e807b00dc01a81bb0016008c03589b7007a017e00584b9004600fc3fa867f17360d2201ec00b004601ac4db8037006a06f425c803d0ab6200433f403d801601ac01b80350972008c3c38ac90fea487c059880123ee23e44c08121034d00de01a81bd001612e4011800900e21084a4091110e5a1ad43cc914500d626dc1548037250a05240598689072a492401f878723ee069c52a8adb07c207d201ac00b097212d4011803500be075401e826080bf00d400584b90046017c00682c700460186033803d801a269401e8be680bf00d400580458972008c0358045174a104c0c14045804601148df841315fd01160be8022806b002c25c803f0f0e1de402f803500c21e948cb804480c3002c25c87870ef2017c25a8023174a01342fc838500c1013600587f509721e1c3bc805f174a00fc011806b041e104c33d872d10fe2b3a01ac00b09721fd43c3877900be12d401a8025009a0c84036812d2406069a026c0150f4a4c6c1958b9926a204b40d34035801600d4026800b09721e1c3bc805f007e011605d88dd23e900d600584b90fea1e1c3bc805f007e002401a804506420074096806d80da0de41bb8eea80db08c478d40458f4a4c6c34c8b9926a22034096814507b2274201ac00b09721fd43c3877900be00fc25a80350f4a4c6c1348b9926a24f9409689d1003e0f245094035801612e43c3877900be008c0088ba500c200fc29f8035008a19ec0cf406188262b2202fc03f0a7e008c146800d226e0044021813b2b6201b401a843b159100d602f807500c2372401a8d9680db0cbc048406186f2017c0898d8e80bf0cd40c489d080771d4459a401782764e0409b400b80be202402f800b002e0fba00ec01f14a5005e03881f6801701c43fd805f001647a44e6400b81061a2c00a81a90cf2005c8f4919702c2065c030801d2232075c4bc83330c060e1405a897b0fa61fa4220800b00be00243c582610076516c05f94f2803b1fbc00a8083232e19e40b08061088247a400b805f001201b42f8801c80db020c33c91e9002e017c036801d803a00ea036c083232e005433c816100c2110400585c70d16065c0d4832504c2080c3f780090f161fac4bd87ed029e47a400b805f086218bc26180b5228e059401d806d26c60fcc3ce838910e6081c05c874900e20274550818b0c56313a04ec09d0a7502e603889d1145207b40c5862b149102761968ffd20a60c1c76040838106121c02f8833042215ac4e6877902d6276c4d240838f4a017c0d480831202273440890551d22048411940918f4a2744ab593bd148d020e220800b0f4a1a2c02f800900e22a2c47491e9139a035c06e809d22321fb43f7878b0b7a04bc31c80830e5a0d4c30a86af09e1020e004800b22321fbc3c585bd0fda1fac27d91e911d2020c545868b002a032404880290b9a192c30a81bd0c7a13c2048c2d7020e002c3218d150d3e011c63182b5114e024405c40c989f606a43458a67174a161c0de8324813b037427d91e911d2110400a861302ee074404e88210c86043c09d878101921fc2087c70f00822e9206bd1470262115c04e81bd174a0b5c0219147002a208411a82e1242503263eb8a8f0e764acc00580470601031627681b681871dcc9a5405f8192005400480710ff61a2402f920302e2494407a957522d61fac3f780cd0882031400580c301ae188c094810f03de291c54588310fc631fc639959d18c904a6603800b03de284492880cd002a2a2c41887e30f16160492388d3115a1d7a087c7b107ae1e7c3358f511691035e615800b0862035c9018443002a227460783c503de12c45278891151620c40538c87280631ea06bd203088610c43c5858119222f846079247078a0d041c988d28187480c221801500e214d4061853b065a325c60583d72406110c52587b1036220c43f186170f8e242c38b8475079a3232061c071192e01c421883d70962222c4478877119e08ac60580710f6223148928c2080bf01c40648533166a032406b853300122ce40618b3100be2bec3d88859121221dca0d82bb268a0594488405f80e21fec29980090186017c59840c38a662ce406b80c315f6506c59c80d7021e053c8cd94530b021c5ca68890b15be49f43e48b24821f2ce4784810f164a1b2c59640c38a66216496a890b029e506c38b80c3120e174c59684c71649030e33d91f50cc606bc220800b0ab2030c2c084c52532491a087c67b23ea198c0d794e480bf005402f40c980e21fec34480c902ba19e43e687d3021e03d4062410f80e203e2064c0710ff6032407a80f8819301c46288c4d0cd6314ca7487fb00122fd41e587b1169203e490188030fde110406440f99f7a162a06bc79d28aa074a02fc1750b8e057433c8d9b237a18c437c899928920f9c0cd805f120903260058f50818b06a4354897a817f14542f140ad85220aaa01ec379007902a646d8949134a08941b082cd0369021e04a8b1a80cf104c142405ba7222b4a01bc413136e06ca015c0ab01b1004e0af8156801301c40098129010e05ac00580090056016c3fd8789027604dc5d18301006e2e943d28319056e54fa01bc0870016002409480710f1204ec5d18137048601643fd805b005600dc00980150cfa1e9403387190e363872033cb3f00ce2e9400a815101ae037a048c729015a) (ReplayFast.packedGroup 6 0x1c2c14180b51db604d42de91a9006e02b205ac9db0e8a1bc43c588330b562b42054c009011e0ac482f810704da09e413a8fe721da02a42a78edb13b604bc3c540a98012210a047c0091d32417c011808f1bca09b413c82751fce43b48cc8edb108602a2047c009041a07c474c905f0482026408380b9067a21940dc8815017642cc05a808f21d902d605a807b07ba1c5205dc009048209dc13590ed1fce02d48f740b9801207c482f8099020e02e4859827704d643b47f3808d21ca4b8c8d440b98012083412083d507ae023c87680b51c6102de00490ed011a452c87240b5801213cc28284dd21c902b687287db21e102a6004905f020e090419e8865037207c404c92e31682439405487890f0204bc87690f11bca141453740a980123a64875813b0a8a09e461784ff21d902660048099046d02760048966813300240fd80d5157a2cec02586e909c219ec0e18e9f013a0264040867d04310276004853f020e035474c80e320be000c40f881521c62af402586e909c2090415885b721d63794955808f15a243b47f3850723dd0246004824d04ce3f9c84a90ec811f0024120877d04ee09bc87890b31fce170c17b8053078a087a041c009124901d6004823680e300244b8406d8e9216a4628406b801244fa034c2752551017e05b80ac80ab039402c8ca723a501362228a28807f06fc8ea81c4806f276c5f540359c1604847624025804a37ac87a850521f900960128de90a0e43da012c501105500463fd800b8016002401a845b046d002e0088009006a002c13a8236801709040088037001212ec01f826d00160ba4188804d0132008c00889fb006a12740048d03004a08f402f81bf137601543e08e7305aa418202ac05505aa380c0758e3e80bf0024011801113f600d424e8025047a04dc7648fcf00ae16dc8d4906b0d8e56bc12f8644809b002425d8037001611cc188846f08ee004401f826d004627ec01a849d004a01340df91110ff20d14058843520c101567e38ec301d6417a026c0090046097c01f400b8046004401f800b008b010c53a4025808a0b341658e971c8a00947044045808a04841648fe721da153c76d40459c1e392c7578025822e153a005c023006e002c436803e8017002c01b8011007e010c00484bb083e008c4d786a50f52096a005c011007e010c0118009006e026ca2a8085234e0d0c0df815510da0b042028023006e0094004830328aa44041f0800b296e042c0f2832915e100fe0048035046d00460048035046e004401187c5007b00240df40118012004414793b700a9004601b80090976004401e8131027602cc12d86a50f12008c14182fe807b01145ae8009004600d401e89d103322bd401f403d9a06062401e804c808b008c01b8045106e00fc00484bb0166276c37b84710f125472022c009097600dc1888b5d004600d4681803f0dba017c01e804513a100f60c48061007a019e1648d7680c30b2c16e405f807e002425d8023006e0c445ae80351a061b7402289d1031201365d08d70808b15440cc403f8022002425d80370506094401f831116ba27da01fc023003b002414440118046002400886dd04de0bfa008c037001212ec1858023062600dc00484bb0616008c1818037001212ec01a82710f1600dc00484bb007e2d740988023006a340c185883704e21fd4022804d08e2004412d86ad047e01a42bf85c106c64ed400e401180460064008823f0d4626ba026c2a30d764a12022c037001212ec185802308da21b201fc0230dee11b43a2403d9b8e0624828403780120ac401ac009007e008c0df909d0cf606bc32f86590cca2b3c116401d93a20f444e18a0c801b494c2d691a6801741b475382c921cd00260058023001200343fa84b9003a009401a88b9008e1544353843b037a06ec9ee9483015226dc4ff8597011e2a5201ac00b004600240068035039612e40268036803b00d400580230fea002400681cb097212d400e804d004600de0068061058d0076011800d1172007421d8aef0151007603380230aa21f1402388b9001a072c038843b037a21b44ff94831be2457c4ad808f0eda2d3c1e782cd1d41002600587f5006a072c038843100d60a1c00e803700122ccc21d89c50b6a2b0201bc037001600d40e58044801300dc0058035039601ac25c80230012007c21d85b7136e06ec02f81472286052200fc12b0f1500760058037006a072c03587f5097212d400f87810876008c00e81e500e210c429a803d19323094231861e807b07940128287039600f42da8344807b0a1c0e5802310fa30a42cf85af10f232146348c0d01a2142ca91814117161e94378912917723b8200ec0250039007e01a800b00461fd401b81cb00d612e425a80090f16067439c843b003e26dc461805f02821cd201bc00b006a072c03587f50972002401f87870e9a237401b801f804a008c21d867b136e0aa42aa81c1002220040ae926115c6026c1e781f5028a007c9f38a50806f002c01a81cb00d6237401f874d0f0e1fd4011843b0cf626dc1548555038200640598a95099e04dc9128b5d13a207840b44035801610ec01a800b097212d40118015037606f401b800d1172011c57787c51366154405489ff03aa26dc01087f52906165c0478163231600943e781a704da07d43c08562806f00d400584b9096a008c01b803d2232))) (q (q (ReplayFast.packedGroup 6 0x44c2068c009168903260048a3a818300244d640bf8012478a05dc0091b5102e6004931c816f002414940b58012143a056c00908d502ae00495068153002453c40a18012415a04fc0090bc10266004896a8123002474b408f80123a4a046c009215901ee004905880f300240e24077801210aa02ec0090851016e00490b080af00248304053801235c2028c009215d013e0048e66808b00246df4043801210b201cc2c9059a000201bc009006e222474a403785aa07ca019d07105923aaa017cacd121a016a015c00904ad00a6004909c80470024069401f8e661d62009c7f90fe6007a003c009037e071432795bc80070024a2c400180021fcc00180010046032c009849d000d008e000800300261fe4514401f9452032c003c0270aa620ec4e840018016002400090f1000e007c86e87ef0ff5007e00484a720bd001e00180131451000e004905f000e0024001905f000243c401680ff23ae3792003c1171db5000e0048e99024643aa000c009000e000400190eb005201d43ad80130f1627ec1378de513723a64a7e811f21c9001e00480291fce417c003801f1bca0cec04780090046000c7f3905f000e00a400f8de506761274000875b0026354c6aa802b005b0024158402b81660c4437b88370346547433a8a7c804700247f38007000643ac0148edb005602ac74c401f8006000403a875b13f61e2a003c00920be000c8e440018012000c8758e9902460024000801f1fcd00060048e990052417c17b833710ca218c42887ff238a0004003401f8012008c001875b056200dc3c540038012002c0018de520be160401480750026049c01c8043005a27c44fa84a703ce07b486e89d513a2494413f8f1d148e3f9c30c866b248e007c46a802f00664582016c00900521604001800b0072010c6f2905f024e00b2021c0091bca417c09380132166210c0c48a2513a20664a02814f148e466c51340398012000c6f2905f024e002c00980392166062401389d0807300240018de520be049c0058029002600e44f8802713a2077c2a989d4807300240018de520be049c014802d80ea09dc13590ed1fce0bdc099808d052a4394430804b0dd226bc19b400380160024158800920be00a403a802d1d3201147f386f50072010c76d8ef5021a02ac42687ff0005010e004804304ea3cac8798013226a4d3c28e85150322439479b85e902420492022c00900ea3a64021905f0052004c6a98d5504da0174623945f0a3e18dc279851521da4394363937d119a21a43628edb080a05bc0294039801200b474c905f008a21343ff80391db604340558002807300240168e99008a0a54430905f05ee42cc01480392366437201cc00920be004c01c40458012417c17b86f5216600a4009838f26f2437476d80398622210c0908a02805b002403a804320be27ec87686ed005a09d413690b31fce00e476d804521e60e344758295071e092c86e9093083a1bda022c04500e900e60048075099a2154466838d14ea43ca016cb1b00e9000e00480750182000c01c853f26c64392014c00920be01d40168de5009e42cc1328028809f002403a802d1bca01a4004807500ae3b6c82f8e99021a00b46f2804f004624ac87980430562090400986a30dba43b434d8fe700ba311c04f945f0322437423f84a713bd013e1208b1a805b002402b8edb20be3a6408682b105fa090403a805104c6099c126802d216643b47f386dd0dfa24bc3fb804f00123cdc86e8241128e015c76d8e99015601d40fd875b0026008c03b82970536037c03c839d12d101e600490dd002624dc84981f9027e1cc441380d903960bec47d8b3e80ef002449482a123f207640bf82fa80af002412080571bca417c04882b080af01d400480130482010c9a78059014218dc6a98d5520be0ac4202816f00a63f9c127802880a70c342124037802628a4004905f1086129c49790dc8063009c052402b80ae0c2406d4029974643b200fc24d00a60bdc03b4013802600ac09a802b0026007c01b831b00521e2a015c009005643940098de5006e041c2df85bd0f1243b43c085050d8e417c878826716e24df44788817001630c403d402b801200c2014c0090562425409a4013801200dc11b8043232a002400f803700ba08dc0218013215608ea009c009003e07f403c80370b7a017411b88a51072010c04c802b21ca04bc76d800b0562417c185829921ba00a425381cd02de2c4c2338631002624ac2f44079801201e43c58ba3046d01e6004801f00ba00dc9c3830f0561007e004801f21ca00c601b869f046d00ae0049363046d007e0048fe700f2002487680311bca417c0158edb025e3a64158801f099243aa015c0090d8e041c02b82f5099a153c2418853093a20a474c807d005501e6004823700123f9c0188ba31bc900c60048031049a417a018c009006e0264018807909e602a487291a9046d02a60048107011a1404876878921d500c60048033006202b203cc00900a600dc08380791032233405490ed011a0dbc056d0e50d3e3e82054c10700121df4878811d20bd00de0048037046d023e25390dc806f0024083808f0152379405690ed006e09ac05b8fe6815b00240548de5011e0ac474c905f04820264083872104de46a47f390e50f1243ac09a850113b647bc87885c9102500de00480a91bca023c158905f0132) (ReplayFast.packedGroup 6 0x2ac05b805f01310176197800b005e03940318019001e028400a803d280a213c37f815f1fca41541bf90c105e6017202bc02f00c60edc02b800b02f20cba02bc02f00c60edc06f80a10036003c0028015007a1d5c0b2805701ae22d437f815f02f2430202bc3b700ae37448248fdb049a05ec0b4403f8fca3222017c131007d00162ea80050cea009c00a803d0082052c02c802f004e47fc2df80a4805f04dc3498633014900162ea81ad0aa600bc99b800b16ba001407e403f96ba002a017c0150baa01bc0d5800f010e00fc32f81af0cea19942a981ad004e002c015868502162d741888abf01ee0be403a80c307fa1fc431986910eaa00bc03e80bf00e612840be40c38c021e1c3494035820e058c05083b7019e059401a403f807a01ac07384e100d6009c33a86e90ce200fa037c1af035a00f4068806b05ca0854037802c817b059c00840b1874e00da01dc03b021d023634681ed02e9016e15e817680a3023402884ff00b502263c180d4807702240ef803a8113022456340098a4a002403e408983ce00ea03bca5f03ce03a2036c5bd00f90036367800c804b02c482a4013811201f2005c077004a24d4009806d1412002c5298149004e292c04e8a3f1136291491f925101e2089c01e406d9dbe00962a9806c8027004c4e88027149605240919551148e186450d800b04ba294a009c181002601b2005c149149e004c0618013004a292c0e38003017a002c3118a47143628441e68a08818747a40914025818627440f680248187009c4018122817b1a34008868d024655d40e3407793d205240f380258026292a002c005027e01d2002c6750b4e04fc03b949d017a00142a980251096016407d802c804b02f400285530b4e04fc03b949d288e009c919822f235201f42a980770b4e1fcc34680b9004902f605e8077027e030c0d040bd800a01dc09f85a7009b1e2c4ed802c800b0134009800500ee04fc2d3878b0eca1dcc01680bd16160a9c2728027245101362d38136800b154c002400b801601320bec00b145505ee005898e81f3002c07c417980160aba0bbc00b2455009e005802682eb002c0d24105801604120b9c00b172d05be005853c815f002c057402f801600ba0b6c00b139905ae0058a5a819f002c0674169801608720b2c00b0805058e005895c82c3002cab4415f801650ea0abc00b16cd054e005898482a3002c5fa414d801630f20a4c00b145105160058c448283002c62541398016314208cc00b1881044e0058b648207002c5b440f380162daa074c00b1539032e0058aa4818b002c1fa40bb8016315a02ec00b168d01260058b188087002c62740318016304a002c077027e169c3c5876501e607ec002820d041600c42bc80c50ddd00c600593ff01e601dc09f85a70f161dac0fd80050a6e0834081820b0eca1dcc3f9822f0cc614e42b8804301d200c43d2943b0d62126402e834f027207d40094031801607ec46388a10402369c05d81790931001603b85a7000a1394319869f0a41001603b813f0b4e1e2c002877303410016005807d00ee169c3f9822f002600c408980050e1a54b461f80cb18f9001600580130fe6169c11780270092001416780cb039d044e00580130b4e1fcc01380491b8a361c08c8df48063002c01840f380ee169c09f87f30f161dcc3b5802d27f2487203bc77d0b4e1a4c2ff8112804b002c24b80f30049010e005804300ee0d2c24c413f8ef2169c0698152827b002c1f741338cf604cc3318028826704b43aa8558825b00a432a865f0cb21994095914b005606bc567412ba29601d2045c5c70116469a036c00b00d901260058048812f025c03e41298a4a01f204dc09b00f904969ef807481ab1e1c004407d825a03542a98c6700fa04a206ac0d5164901f606a8b2500fa30649018443024a03d4aba9551025a1fcc633889d18d631945e883cd17f90356096812b01a901f6096807d0257002c18e4125801604ac0968125027a319a092c12b025a2e4c0958997025a04cc593803d08fa049209ec0271566077c2a98b26825704b4065812a8267079c096c00b186d04ae63381ef146a319c0f3812b164a400404e817128c631845e8889b18b904a60f68ab080fb04a403e8c6703de28d2094c129090e480c095cab103da319a094cb2501ab079c633407d801604a406a8a8b00f90356633812918c204ac637809d106647b462e86231136500c5d8896d11ae035446788c5179904ae005807d80fa2c92094cc670252079c591412998da319c0f781ed106628cc5578bfb013a400450587b318b62f3caca8c60824b07b4559410d8a0a0242077c10d01dd048ea0d8a4a824302dc035802a823f01ac10b410d83da52d2043c7e50341015e0058d26806f002c1f64033801600cc16682d5188216f42df8789007a005401b847d00ae07b455d40578b7e31da01bc0d900ea46a403d803718b22cac28281df008a021c55b403780ea00f40f681e71376297c1938056806701d429f8547021a4c5401b8033000104760058027045e2aea08bc00b18a5044e06985768223194c3328078821f002c9d8410d8a920b54166807a80130024551403f801200fa058c0090161042e004811081ff002410240eb8012091a071c00906c9037e0048de281bb002416840db801205b206cc0090479035e00481c881ab00242ca40d38012)) (q (ReplayFast.packedGroup 6 0xc00e80010075000e00e80050006010401d4003801200f40a7801d001a002c2c08003000e10cc03f91010cf2079c8cd8b30800f0024006800b00da160401e814f002a00740448075040643e400483d7003a079c8cd8021071221cc0538621003e001a010c3270075003600c800c8003002400a8047000a00f4020815b001601b43c38059000100660358015000a00f42ea800b00320bb200fc04718e5003600e80f88013002400681330425006eaab8022802745ac011400d801a000c3aa80ac801b1e1c03a802d0cf600a433181ad035e031c4ff40018002008428287890065002601481ad0cf602e406d80d08007007c001874f001a002492986e9009646e402784d70d3e022c0fd809f00f2004c32c802b005d003600187870019000e34f8003005a00c40fd804b0dd2135c0049253003646e40128405009a018c028806d00c90096018802e8037006c0ac835a800700c400492530dd2012c8dc804f00061a7c01a801b009a014402b804500aa00f404c802f0352009201ac00924a607ec04f40318012494c374804b23721a7c0fd8013013d00ae05e912a8033019c00540098012000c01e91f100a61ba4025805b0012006c00180190eaa00b408a8a83045e026404e918d00de009601f80728033176c3aa869f005a2a0c11780090036000c02586e903f602ac04c802f013a0174033826d00d2105401a80bc8007012c37481fb09ae00ac3aa800302960d6c9a2815500b60064122400383f61a7c01580250dd2012c03e80310006016a018c01900a200c203fc0b9004501f6007863100b501c6401802280cb015c0948281009e494a018c04d00ad008e018802303d2008c00e81df1611008e54c8023004e309a011ca99004607bc0184023804e309c00e8015008e01f45818023160e00f40a7919b0b02002a011c07d003a009c00a80471606309c032807100462c043658b0680fb009c61381e7006101ee3e883e880ef041c8964073820e0402005c13b001501b6036800a80e3025c005406f8b6e002a035c5bf0015019e040800a80cb01fc005401d803a002a030c4590bc9017e30d810880bb1964049405b89e6137a02cc4f309b5015e294807c80ab169403e4053899e01f2028c72100f9013e317807c809b13a403e404781ae002a022c5b900f9010604a800a8073078c0ee816a8057494c8d481fb220500060158000804b021401140218042009401c807a8067036401c89a3012100ae171806100cd0096010803905aa41aa010ce6b1d4a0b2c047401d807a005423e8005004247a427d81a900f219e454a813d003a020c8b58643104100760d485d500f219e401091e9007a005423e816d027a001497186390f4a2a5404e95c100fa090454584fb0c9e23a434581072222032401280470a8208d441089170fda185427886ad0e360aac141801d00a203bc0af901d1d2232e4a11402183521754008401f8f0e01d200ec1a900f219e401e8041025e08d200bc03701ea0312007c63700f900260fd867b00d603aa003c08d00ed000600b80070002003c00e801f00fa0024a5780330f120434047401f802e04ec2de8016803b04ac003c00701ba00aa004c13b002d001e00e80170f0e00240968006803b3afc00bc00b003a049c00b800a803b02fc0078787000100662d7807c802f046c027400f808a0b340294007826a0134370801e800b00f400a801d000a006404f8a94800b005c00e81050242003c01e800700820054069800500b24d3c09782f900ba028c04f9275014225e43d28ad102be0dfc0b94005803a00f40038041000a0054442803a802f001400e8011024200f4003804101a602e40558679003600840a1814723e6239c464916b01be082409b8311002d0076090800f007a001c0208005002a064c008868900aa02843f687ef012601e432784e300ae121488b829d003a05e407f4057800e00f40c680050022003c02a80a10fda064c34480150082024c03c864f0c2a138c0ae812102aa045411a80570f8a0d1c14c82ad02c1015e3d28075024a1e1c005957103e90156002803d000e01040ae812102aa045411a80f8806b0a7c14d8034801f001c07180c4800f003c01b8121000e00bc01e955510660172003c00f000e00bc0028015007a0484059805501da03dc1138c8880ab017c0624007801e00bc0888005002a00f402b815502b606540c7812101662b44202806500be0c4418a888300162afc02d800700aa01bc303803713320042037c7f1078202ba02acad104921cb41a38054800f00f405c81af01be1934124800680bf00bc01e815502b60484202806500be01bc05c81af0c9a001c19180b101bd01be0608a9b2a7d015e062800e807f00bc00a8c05007d003e007802f007a048402b805c80bf007415f807480bb1bdc05440578242003c05c841d0cf21e9402b811f00e1015e05c867b0cf2003c090841d005e001401e814f00ae004405a84812b0e09444608b59171a079c96a8ad880af03cc128958709020042007c00f005e015c0318179249a041202bc02f024202cc0078015007a089c082400f801e02840178015007a027c02e8057044e02cc05b405d865e002c09d8581000a00f40a7806b02be1e946ee90551f3209640ab81132336040a02bc32f0016005405080050a82043a007c32f001600bc01e800f003623a402b80e500ba) (q (ReplayFast.packedGroup 4 0x4640a8815f022e164c3d883cb0cd9002e005800580062b1c006800f000a00f40ca819300260f5c1978000800b003401e80092aa24944001800102b6055400a899f0026005c00280770f4a52b40fa4013801249440ad801502aa30144cf814f001e480c221955102e2000c0008c75191632045ed8013181247a400d807b1931004e004800318ea19bc00083b51932004c1528238802f492c1e1800f2aa2000c00b9353191a0024928815b002a0554602899f029e0334001879f00322ffc5e987b1118a01843fe890900e218fc443886b18f100663cf861d0006000497786fb0bea1ec445d8e871805005e00483c324a2056c00a8155180a053c0079203088655440018001006e005c5a5801b08660a2c2588c79191e2234337861d0d05001604d8004801f000c021801d003e003c925881d013605bc00c401f80125544001814102a605349288001098e00f40a7815b02aa4bac4cf805f028900761e1803d00330024aa88003028218740a6866f02a649440668001029e056c0aa899f0f3e4bbc0a285d70bea525a006c00d000207bc00480032201003607c8003804e000c56580270aa61a340018a6901c20472001c0090002009c2a9868d0072001c001400b83de0002003c1e90001000e2a980488003006400e800d00022ce40f38c968003) (ReplayFast.packedGroup 1 0x7000604e400081eb0009001e0038005800a1f7c0018010800b001400580ca800b002c05d8009001a5544002800101ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31635 : (runProg 6 (evenMask 217) (s31635,get4 s31635 0) p31635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h62 h70 h78 h88 h90 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s31635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R Z7570 u88 88),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4815,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1473,(R (R Z5685 u62 62) u126 126),Z1473,Z1473⟩,⟨(R u107 Z2229 107),Z6881,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z173,Z3589,Z7690,Z173⟩,⟨(R Z1038 u88 88),(R Z4976 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1611,(R Z5844 u124 124),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6990 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z350,Z3823,Z7815,Z350⟩,⟨Z1160,Z5260,Z1160,Z1160⟩,⟨Z1850,Z6344,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7213,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z565,(R (R Z4546 u62 62) u126 126),Z565,Z565⟩,⟨(R u26 Z1327 26),Z5396,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2049,Z6737,Z2049,Z2049⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7437,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,Z7607,(R u65 Z28 65)⟩,⟨Z958,Z4860,Z958,Z958⟩,⟨Z1509,Z5738,Z1509,Z1509⟩,⟨(R u43 Z2247 43),(R Z6913 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z190,Z3652,Z7720,Z190⟩,⟨Z1083,Z5016,Z1083,Z1083⟩,⟨(R u16 Z1628 16),(R Z5954 u70 70),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2505 49),(R Z7014 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3882,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1198 u88 88),Z5280,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1884,Z6442,Z1884,Z1884⟩,⟨(R u120 Z2673 120),Z7240,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4644 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1390,(R (R Z5486 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2079,Z6787,Z2079,Z2079⟩,⟨(R (R Z2993 u124 124) u126 126),Z7457,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R Z7639 u88 88),(R u65 Z63 65)⟩,⟨Z989,Z4882,Z989,Z989⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5766 u62 62) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2301 45),(R Z6948 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3713,Z7746,(R Z268 u14 14)⟩,⟨Z1105,Z5042,Z1105,Z1105⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6044 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z7108 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z429,Z4076,Z429,Z429⟩,⟨(R u26 Z1255 26),(R (R Z5325 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1944,Z6526,Z1944,Z1944⟩,⟨Z2734,Z7276,Z2734,Z2734⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4735,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1412,Z5542,Z1412,Z1412⟩,⟨Z2097,(R Z6821 u88 88),Z2097,Z2097⟩,⟨Z3067,Z7499,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,(R Z7658 u88 88),(R u65 Z125 65)⟩,⟨Z1005,Z4930,Z1005,Z1005⟩,⟨Z1587,(R (R Z5800 u62 62) u126 126),Z1587,Z1587⟩,⟨(R u109 Z2325 109),(R Z6969 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z330,Z3765,Z7776,Z330⟩,⟨(R (R Z1144 u70 70) u88 88),Z5207,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1782,(R Z6302 u88 88),Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z7150,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4312,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1311 26),Z5373,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2006,Z6684,Z2006,Z2006⟩,⟨(R Z2809 u56 56),Z7418,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z784 16),Z4775,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1433,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1433,Z1433⟩,⟨Z2201,Z6850,Z2201,Z2201⟩,⟨(R Z3232 u64 64),Z7526,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R Z7576 u88 88),(R u1 Z11 1)⟩,⟨Z906,(R (R Z4824 u62 62) u126 126),Z906,Z906⟩,⟨Z1489,(R Z5699 u124 124),Z1489,Z1489⟩,⟨(R u107 Z2234 107),(R Z6892 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z177,Z3613,Z7695,Z177⟩,⟨Z1044,Z4996,Z1044,Z1044⟩,⟨Z1615,(R (R Z5852 u62 62) u126 126),Z1615,Z1615⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6995 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z354,Z3858,Z7840,Z354⟩,⟨Z1167,(R (R Z5266 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1859,Z6384,Z1859,Z1859⟩,⟨Z2626,Z7219,Z2626,Z2626⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4582 u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1333 26),(R (R Z5410 u62 62) u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2054,Z6746,Z2054,Z2054⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7442,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,Z7614,(R u65 Z34 65)⟩,⟨Z969,(R (R Z4866 u62 62) u126 126),Z969,Z969⟩,⟨Z1515,Z5746,Z1515,Z1515⟩,⟨(R u43 Z2251 43),(R (R Z6934 u70 70) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z194,Z3672,Z7728,Z194⟩,⟨Z1093,Z5022,Z1093,Z1093⟩,⟨Z1636,Z5978,Z1636,Z1636⟩,⟨(R u113 Z2509 113),(R Z7022 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3886,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1204,Z5285,Z1204,Z1204⟩,⟨Z1888,(R Z6464 u88 88),Z1888,Z1888⟩,⟨(R u49 Z2688 49),Z7248,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4688 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1394,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1394,Z1394⟩,⟨Z2084,(R Z6794 u88 88),Z2084,Z2084⟩,⟨(R (R Z2997 u90 90) u126 126),Z7466,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R Z7644 u88 88),(R u65 Z70 65)⟩,⟨Z993,(R Z4895 u124 124),Z993,Z993⟩,⟨Z1575,Z5773,Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z6954 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3721,Z7751,(R Z272 u14 14)⟩,⟨Z1109,Z5050,Z1109,Z1109⟩,⟨Z1754,(R (R Z6056 u70 70) u88 88),Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z7114 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4114 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1280,Z5332,Z1280,Z1280⟩,⟨Z1962,Z6552,Z1962,Z1962⟩,⟨(R Z2759 u62 62),Z7288,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4742,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u26 Z1416 26),(R (R Z5549 u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6827 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3076,(R Z7505 u88 88),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R Z7668 u88 88),(R u65 Z130 65)⟩,⟨Z1009,(R (R Z4935 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1591,Z5810,Z1591,Z1591⟩,⟨Z2329,(R (R Z6974 u70 70) u88 88),Z2329,Z2329⟩⟩,⟨⟨Z334,Z3774,Z7782,Z334⟩,⟨Z1148,Z5225,Z1148,Z1148⟩,⟨(R u107 Z1819 107),Z6310,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z7189,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4364 u62 62) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1315 26),(R Z5379 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2020,(R Z6716 u70 70),Z2020,Z2020⟩,⟨(R u120 Z2818 120),(R Z7424 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4782 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1456,Z5657,Z1456,Z1456⟩,⟨Z2205,Z6856,Z2205,Z2205⟩,⟨(R u128 Z3239 128),Z7537,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7583,(R u65 Z20 65)⟩,⟨(R Z930 u90 90),(R (R Z4847 u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1496,(R (R Z5707 u62 62) u126 126),Z1496,Z1496⟩,⟨(R u107 Z2239 107),(R Z6902 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z181,Z3618,Z7700,Z181⟩,⟨Z1064,Z5001,Z1064,Z1064⟩,⟨Z1619,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1619,Z1619⟩,⟨(R u128 Z2478 128),(R Z6999 u70 70),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u16 Z358 16),Z3862,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1188,Z5270,Z1188,Z1188⟩,⟨Z1867,Z6410,Z1867,Z1867⟩,⟨(R Z2650 u56 56),(R Z7227 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z605,(R Z4612 u124 124),Z605,Z605⟩,⟨Z1371,(R (R Z5429 u62 62) u126 126),Z1371,Z1371⟩,⟨Z2062,Z6753,Z2062,Z2062⟩,⟨(R u113 Z2921 113),Z7447,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,Z7625,(R u1 Z38 1)⟩,⟨Z979,Z4871,Z979,Z979⟩,⟨Z1519,Z5754,Z1519,Z1519⟩,⟨(R u107 Z2272 107),(R Z6938 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3683,Z7736,(R u65 Z231 65)⟩,⟨Z1097,(R (R Z5027 u62 62) u126 126),Z1097,Z1097⟩,⟨(R Z1647 u64 64),Z6002,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2513 113),(R Z7028 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4032,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1218,(R (R Z5301 u62 62) u126 126),Z1218,Z1218⟩,⟨(R u109 Z1918 109),Z6494,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z7253,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4703 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1399,Z5523,Z1399,Z1399⟩,⟨Z2088,Z6804,Z2088,Z2088⟩,⟨(R u43 Z3009 43),Z7477,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R Z7648 u88 88),(R u1 Z89 1)⟩,⟨Z997,(R Z4902 u124 124),Z997,Z997⟩,⟨Z1579,(R (R Z5781 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R (R Z6959 u70 70) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z309,Z3756,Z7757,Z309⟩,⟨Z1113,Z5194,Z1113,Z1113⟩,⟨Z1769,(R Z6094 u70 70),Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z7130,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u26 Z475 26),Z4232,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1301 u90 90),Z5352,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1986,Z6564,Z1986,Z1986⟩,⟨(R u120 Z2772 120),Z7405,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z767,(R (R Z4749 u62 62) u126 126),Z767,Z767⟩,⟨Z1423,(R (R Z5557 u62 62) u126 126),Z1423,Z1423⟩,⟨Z2175,Z6840,Z2175,Z2175⟩,⟨(R u45 Z3121 45),(R Z7510 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z159,Z3564,(R Z7674 u88 88),Z159⟩,⟨Z1023,Z4944,Z1023,Z1023⟩,⟨Z1601,(R (R Z5821 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u109 Z2356 109),(R (R Z6978 u70 70) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z341,Z3799,Z7791,Z341⟩,⟨Z1152,(R (R Z5233 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1833,Z6328,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z7193,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4416 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1319 26),Z5385,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2034,(R Z6722 u70 70),Z2034,Z2034⟩,⟨(R u120 Z2822 120),(R Z7428 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4789,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5667,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2213 43),Z6863,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3263,Z7554,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7592,(R u65 Z24 65)⟩,⟨(R Z934 u90 90),(R Z4856 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1500,(R (R Z5723 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u43 Z2243 43),(R Z6907 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z186,Z3633,Z7710,Z186⟩,⟨Z1071,(R (R Z5010 u62 62) u126 126),Z1071,Z1071⟩,⟨Z1623,(R Z5867 u124 124),Z1623,Z1623⟩,⟨(R u49 Z2493 49),(R Z7005 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z363,Z3868,Z363,Z363⟩,⟨Z1192,(R (R Z5275 u62 62) u126 126),Z1192,Z1192⟩,⟨Z1878,Z6426,Z1878,Z1878⟩,⟨(R u120 Z2660 120),(R Z7234 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4624,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1385,Z5473,Z1385,Z1385⟩,⟨(R Z2074 u56 56),Z6779,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u113 Z2937 113),Z7451,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R Z7634 u88 88),(R u1 Z42 1)⟩,⟨Z984,Z4876,Z984,Z984⟩,⟨Z1547,Z5760,Z1547,Z1547⟩,⟨(R Z2294 u124 124),(R Z6942 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3694,Z7742,(R u65 Z239 65)⟩,⟨Z1101,(R Z5033 u124 124),Z1101,Z1101⟩,⟨(R u128 Z1664 128),Z6012,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u113 Z2517 113),Z7085,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4044 u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1225 u56 56),(R (R (R Z5310 u62 62) u124 124) u126 126),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z1931 109),Z6514,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z7263,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1408,Z5537,Z1408,Z1408⟩,⟨(R u120 Z2092 120),Z6814,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3042 107),(R Z7489 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R Z7653 u88 88),(R u65 Z115 65)⟩,⟨Z1001,Z4926,Z1001,Z1001⟩,⟨Z1583,Z5791,Z1583,Z1583⟩,⟨(R u109 Z2321 109),(R Z6963 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z321,Z3761,Z7764,Z321⟩,⟨Z1128,Z5202,Z1128,Z1128⟩,⟨Z1778,Z6218,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z7135,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4248 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1306,(R (R Z5361 u62 62) u126 126),Z1306,Z1306⟩,⟨(R Z1993 u70 70),Z6612,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2785 u126 126),Z7413,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4770,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1427 26),(R (R Z5575 u62 62) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2179,Z6844,Z2179,Z2179⟩,⟨(R u109 Z3150 109),Z7519,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z164,Z3574,(R Z7683 u88 88),Z164⟩,⟨Z1031,(R (R Z4950 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1607,Z5831,Z1607,Z1607⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6986 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z346,Z3816,Z7799,Z346⟩,⟨Z1156,Z5253,Z1156,Z1156⟩,⟨Z1841,Z6336,Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z7197,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4520,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1323 26),Z5391,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2044,(R Z6729 u70 70),Z2044,Z2044⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z7432 u88 88),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4798,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1467,Z5675,Z1467,Z1467⟩,⟨(R u43 Z2225 43),Z6871,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z7564,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R Z7571 u88 88),(R u1 Z4 1)⟩,⟨Z883,Z4816,Z883,Z883⟩,⟨Z1477,Z5688,Z1477,Z1477⟩,⟨(R u107 Z2230 107),(R (R Z6889 u70 70) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z174,Z3591,Z7691,Z174⟩,⟨(R Z1040 u88 88),(R (R Z4977 u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1612,(R (R Z5845 u62 62) u126 126),Z1612,Z1612⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6992 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z351,Z3825,Z7821,Z351⟩,⟨Z1161,Z5262,Z1161,Z1161⟩,⟨Z1851,Z6350,Z1851,Z1851⟩,⟨(R u113 Z2614 113),(R Z7215 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4548 u62 62) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u26 Z1330 26),Z5398,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2050,Z6739,Z2050,Z2050⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7438,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,Z7608,(R u65 Z29 65)⟩,⟨Z959,Z4861,Z959,Z959⟩,⟨Z1510,(R (R Z5741 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u43 Z2248 43),(R Z6915 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z191,Z3653,Z7721,Z191⟩,⟨Z1089,(R Z5018 u124 124),Z1089,Z1089⟩,⟨Z1630,Z5970,Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R Z7017 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3883,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1199 u88 88),(R Z5282 u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1885,(R Z6452 u88 88),Z1885,Z1885⟩,⟨(R Z2678 u124 124),Z7242,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4666 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1391,(R (R Z5492 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2080,Z6788,Z2080,Z2080⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7458,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z7640 u88 88),(R u65 Z64 65)⟩,⟨Z990,(R Z4886 u124 124),Z990,Z990⟩,⟨Z1572,Z5767,Z1572,Z1572⟩,⟨(R u45 Z2307 45),(R Z6949 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3715,Z7748,(R Z269 u14 14)⟩,⟨Z1106,(R (R Z5045 u62 62) u126 126),Z1106,Z1106⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6050 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7109 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1258 26),Z5328,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1955,Z6527,Z1955,Z1955⟩,⟨Z2744,Z7278,Z2744,Z2744⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4739,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1413,Z5543,Z1413,Z1413⟩,⟨Z2102,(R Z6823 u88 88),Z2102,Z2102⟩,⟨(R Z3073 u64 64),(R Z7501 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R Z7662 u88 88),(R u65 Z126 65)⟩,⟨Z1006,Z4931,Z1006,Z1006⟩,⟨Z1588,Z5802,Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R (R Z6971 u70 70) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z331,Z3767,Z7777,Z331⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5220 u62 62) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u43 Z1789 43),(R Z6304 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z7156,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4337,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1312 26),Z5374,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2015,Z6694,Z2015,Z2015⟩,⟨(R u120 Z2815 120),Z7419,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z785 16),Z4776,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1444,(R Z5585 u124 124),Z1444,Z1444⟩,⟨Z2202,Z6851,Z2202,Z2202⟩,⟨(R Z3234 u64 64),Z7528,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3326,Z7578,(R u1 Z14 1)⟩,⟨Z921,Z4838,Z921,Z921⟩,⟨Z1490,(R (R Z5700 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2235 107),(R Z6893 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z178,Z3614,Z7697,Z178⟩,⟨Z1045,Z4997,Z1045,Z1045⟩,⟨Z1616,(R Z5854 u124 124),Z1616,Z1616⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6996 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3859,Z7846,(R u16 Z355 16)⟩,⟨Z1185,Z5267,Z1185,Z1185⟩,⟨Z1862,(R Z6402 u88 88),Z1862,Z1862⟩,⟨Z2628,Z7221,Z2628,Z2628⟩⟩,⟨⟨Z589,(R (R Z4584 u62 62) u126 126),Z589,Z589⟩,⟨Z1360,Z5411,Z1360,Z1360⟩,⟨Z2056,Z6749,Z2056,Z2056⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7444,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨Z35,Z3403,Z7618,Z35⟩,⟨Z970,Z4867,Z970,Z970⟩,⟨Z1516,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1516,Z1516⟩,⟨(R u43 Z2252 43),(R Z6935 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,Z7733,(R u1 Z195 1)⟩,⟨Z1094,Z5023,Z1094,Z1094⟩,⟨(R u16 Z1637 16),(R Z5982 u88 88),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2510 113),(R Z7023 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z372,Z3976,Z372,Z372⟩,⟨Z1206,Z5287,Z1206,Z1206⟩,⟨Z1889,(R Z6470 u88 88),Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z7249,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4700 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1395,(R (R Z5508 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u120 Z2085 120),Z6796,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7472,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R Z7645 u88 88),(R u65 Z71 65)⟩,⟨Z994,(R (R Z4896 u62 62) u126 126),Z994,Z994⟩,⟨Z1576,Z5774,Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R Z6955 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3722,Z7752,(R Z273 u14 14)⟩,⟨Z1110,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1110,Z1110⟩,⟨Z1755,(R Z6058 u70 70),Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z7116 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4116 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,Z5335,Z1293,Z1293⟩,⟨Z1965,Z6554,Z1965,Z1965⟩,⟨(R (R Z2760 u56 56) u62 62),Z7398,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z724,Z4743,Z724,Z724⟩,⟨(R u26 Z1417 26),Z5550,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6830,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3077 u64 64),(R Z7506 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3555,(R Z7669 u88 88),Z139⟩,⟨Z1017,Z4936,Z1017,Z1017⟩,⟨Z1592,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1592,Z1592⟩,⟨(R u45 Z2330 45),(R (R Z6975 u70 70) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z335,Z3793,Z7783,Z335⟩,⟨Z1149,Z5227,Z1149,Z1149⟩,⟨(R u107 Z1827 107),Z6312,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R Z7190 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u43 Z522 43),Z4384,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1316 26),(R (R Z5380 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2021,(R Z6718 u70 70),Z2021,Z2021⟩,⟨(R u120 Z2819 120),(R Z7425 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z795 16),Z4783,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1460 u90 90),Z5658,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2206,Z6857,Z2206,Z2206⟩,⟨(R u128 Z3241 128),Z7547,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7584,(R u65 Z21 65)⟩,⟨(R Z931 u90 90),Z4848,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1497,(R (R Z5715 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2240 107),(R Z6904 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z182,Z3619,Z7701,Z182⟩,⟨Z1065,Z5004,Z1065,Z1065⟩,⟨Z1620,(R Z5861 u124 124),Z1620,Z1620⟩,⟨(R Z2483 u80 80),(R Z7002 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z359,Z3863,Z359,Z359⟩,⟨Z1189,Z5271,Z1189,Z1189⟩,⟨Z1873,Z6414,Z1873,Z1873⟩,⟨(R Z2651 u56 56),(R Z7228 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z606,(R (R Z4614 u62 62) u126 126),Z606,Z606⟩,⟨Z1381,(R (R Z5452 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2064,Z6758,Z2064,Z2064⟩,⟨(R u113 Z2924 113),Z7448,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,Z7628,(R u1 Z39 1)⟩,⟨Z980,(R Z4873 u124 124),Z980,Z980⟩,⟨(R u26 Z1520 26),Z5755,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2273 107),(R Z6939 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z7737,(R u65 Z232 65)⟩,⟨Z1098,Z5028,Z1098,Z1098⟩,⟨Z1652,Z6006,Z1652,Z1652⟩,⟨(R u113 Z2514 113),(R Z7029 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4040 u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1222,(R Z5304 u124 124),Z1222,Z1222⟩,⟨(R u109 Z1924 109),Z6496,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z7255,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4704 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1403,(R Z5529 u124 124),Z1403,Z1403⟩,⟨(R u120 Z2089 120),(R Z6806 u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u43 Z3018 43),Z7480,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R Z7649 u88 88),(R u1 Z91 1)⟩,⟨Z998,(R (R Z4903 u62 62) u126 126),Z998,Z998⟩,⟨Z1580,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1580,Z1580⟩,⟨(R u109 Z2316 109),(R Z6960 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z310,Z3758,Z7760,Z310⟩,⟨Z1114,Z5197,Z1114,Z1114⟩,⟨Z1771,Z6182,Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z7131,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z481 u14 14),Z4236,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1302 u90 90),Z5353,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1990,Z6586,Z1990,Z1990⟩,⟨(R u120 Z2773 120),Z7406,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4750,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u26 Z1424 26),Z5561,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2176,Z6841,Z2176,Z2176⟩,⟨(R u109 Z3143 109),Z7512,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z160,Z3569,(R Z7676 u88 88),Z160⟩,⟨Z1024,Z4946,Z1024,Z1024⟩,⟨Z1603,(R (R Z5826 u62 62) u126 126),Z1603,Z1603⟩,⟨(R u109 Z2357 109),(R (R Z6980 u70 70) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z343,Z3800,Z7792,Z343⟩,⟨Z1153,Z5234,Z1153,Z1153⟩,⟨Z1837,Z6330,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7194,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4506 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1320 26),(R (R Z5388 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2035,(R Z6723 u70 70),Z2035,Z2035⟩,⟨(R u120 Z2823 120),(R Z7429 u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4791,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1464 u124 124),(R Z5669 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2214 43),Z6867,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7555,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7593,(R u65 Z25 65)⟩,⟨Z936,(R (R Z4857 u62 62) u126 126),Z936,Z936⟩,⟨Z1501,Z5727,Z1501,Z1501⟩,⟨(R u43 Z2244 43),(R Z6908 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z187,Z3635,Z7713,Z187⟩,⟨Z1072,Z5012,Z1072,Z1072⟩,⟨Z1624,(R (R Z5868 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u49 Z2495 49),(R Z7007 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3875,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1193,Z5276,Z1193,Z1193⟩,⟨Z1879,Z6430,Z1879,Z1879⟩,⟨(R u120 Z2661 120),(R Z7236 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4628,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1387,Z5475,Z1387,Z1387⟩,⟨(R Z2075 u56 56),(R Z6781 u88 88),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2942,Z7454,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7635 u88 88),(R u1 Z43 1)⟩,⟨Z985,Z4878,Z985,Z985⟩,⟨(R u78 Z1548 78),Z5761,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2297 45),(R Z6944 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z244 u70 70),Z3707,Z7743,(R Z244 u70 70)⟩,⟨Z1102,(R (R Z5034 u62 62) u126 126),Z1102,Z1102⟩,⟨(R (R Z1672 u80 80) u88 88),Z6022,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z7093,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4048,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1226 u56 56),(R Z5311 u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 Z1936 109),Z6516,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),Z7268,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4730 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1409,(R Z5539 u124 124),Z1409,Z1409⟩,⟨Z2093,Z6816,Z2093,Z2093⟩,⟨(R u107 Z3044 107),Z7490,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R Z7654 u88 88),(R u65 Z116 65)⟩,⟨Z1002,Z4927,Z1002,Z1002⟩,⟨Z1584,(R Z5793 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R Z6964 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z323,Z3762,Z7766,Z323⟩,⟨Z1130,Z5203,Z1130,Z1130⟩,⟨Z1779,Z6296,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z7141,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4260,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1308 26),Z5362,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z1994 u70 70),Z6646,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2787,Z7414,Z2787,Z2787⟩⟩,⟨⟨Z776,Z4772,Z776,Z776⟩,⟨(R u26 Z1428 26),(R Z5578 u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2196,Z6845,Z2196,Z2196⟩,⟨(R u109 Z3151 109),Z7523,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z166,Z3575,(R Z7685 u88 88),Z166⟩,⟨Z1035,Z4951,Z1035,Z1035⟩,⟨Z1608,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6987 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z347,Z3817,Z7801,Z347⟩,⟨Z1157,(R (R Z5256 u62 62) u126 126),Z1157,Z1157⟩,⟨Z1843,Z6338,Z1843,Z1843⟩,⟨(R u113 Z2604 113),Z7198,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4532,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1324 26),Z5392,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2046,Z6731,Z2046,Z2046⟩,⟨(R u120 Z2869 120),Z7434,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4805,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1468,(R Z5677 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2226 107),Z6872,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z7567 u88 88),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,(R Z7573 u88 88),(R u1 Z5 1)⟩,⟨(R u26 Z894 26),Z4821,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1487,(R (R Z5691 u62 62) u126 126),Z1487,Z1487⟩,⟨(R u107 Z2232 107),(R Z6890 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z175,Z3595,Z7692,Z175⟩,⟨(R Z1041 u88 88),Z4992,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1613,Z5846,Z1613,Z1613⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6993 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z352,Z3830,Z7834,Z352⟩,⟨Z1163,Z5263,Z1163,Z1163⟩,⟨Z1853,(R Z6356 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7216,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4570,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u26 Z1331 26),Z5403,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2051,Z6742,Z2051,Z2051⟩,⟨(R u120 Z2878 120),Z7440,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,Z7610,(R u65 Z30 65)⟩,⟨Z960,Z4863,Z960,Z960⟩,⟨Z1513,(R Z5744 u124 124),Z1513,Z1513⟩,⟨(R u43 Z2249 43),(R Z6932 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z192,Z3654,Z7724,Z192⟩,⟨Z1090,(R (R Z5019 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u16 Z1631 16),Z5972,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2507 113),(R Z7018 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z369,Z3884,Z369,Z369⟩,⟨Z1202,(R (R Z5283 u62 62) u126 126),Z1202,Z1202⟩,⟨Z1886,(R Z6454 u88 88),Z1886,Z1886⟩,⟨Z2681,Z7244,Z2681,Z2681⟩⟩,⟨⟨Z618,(R (R Z4668 u62 62) u126 126),Z618,Z618⟩,⟨Z1392,(R (R Z5497 u62 62) u126 126),Z1392,Z1392⟩,⟨(R u120 Z2081 120),Z6789,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7459,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z7641 u88 88),(R u65 Z65 65)⟩,⟨Z991,(R (R Z4887 u62 62) u126 126),Z991,Z991⟩,⟨Z1573,Z5769,Z1573,Z1573⟩,⟨(R u45 Z2308 45),(R Z6950 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z270,Z3716,Z7749,Z270⟩,⟨Z1107,(R Z5048 u124 124),Z1107,Z1107⟩,⟨Z1731,(R Z6052 u70 70),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z7110 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1260 26),Z5329,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z1956,Z6528,Z1956,Z1956⟩,⟨(R (R Z2756 u56 56) u62 62),Z7280,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4740,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1414 26),Z5544,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6824 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3074 u64 64),(R Z7502 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R Z7663 u88 88),(R u65 Z127 65)⟩,⟨Z1007,Z4932,Z1007,Z1007⟩,⟨Z1589,(R (R Z5805 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u109 Z2327 109),(R (R Z6972 u70 70) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z332,Z3769,Z7778,Z332⟩,⟨(R Z1146 u70 70),Z5223,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u107 Z1815 107),Z6306,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z7165,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z4338,Z512,Z512⟩,⟨(R u26 Z1313 26),Z5376,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2017,(R Z6713 u70 70),Z2017,Z2017⟩,⟨(R u120 Z2816 120),Z7421,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z786 16),Z4779,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1445,(R (R Z5586 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2203,Z6852,Z2203,Z2203⟩,⟨(R Z3235 u64 64),Z7529,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,Z7580,(R u1 Z18 1)⟩,⟨Z922,Z4844,Z922,Z922⟩,⟨Z1493,Z5701,Z1493,Z1493⟩,⟨(R u107 Z2237 107),(R Z6895 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z179,Z3615,Z7698,Z179⟩,⟨Z1046,(R Z4999 u124 124),Z1046,Z1046⟩,⟨Z1617,(R (R Z5855 u62 62) u126 126),Z1617,Z1617⟩,⟨Z2435,(R Z6997 u70 70),Z2435,Z2435⟩⟩,⟨⟨Z356,Z3860,Z356,Z356⟩,⟨Z1186,Z5268,Z1186,Z1186⟩,⟨Z1863,(R Z6404 u88 88),Z1863,Z1863⟩,⟨Z2648,Z7223,Z2648,Z2648⟩⟩,⟨⟨Z593,Z4592,Z593,Z593⟩,⟨Z1362,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1362,Z1362⟩,⟨Z2058,Z6751,Z2058,Z2058⟩,⟨Z2893,Z7445,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,Z7621,(R u1 Z36 1)⟩,⟨Z971,Z4868,Z971,Z971⟩,⟨Z1517,(R (R Z5752 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2269 107),(R Z6936 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,Z7734,(R u1 Z200 1)⟩,⟨Z1095,Z5024,Z1095,Z1095⟩,⟨(R u16 Z1639 16),(R Z5984 u88 88),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2511 113),(R Z7025 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3984,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1209,(R (R Z5290 u62 62) u126 126),Z1209,Z1209⟩,⟨Z1890,(R Z6476 u88 88),Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z7250,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4701 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1397,Z5521,Z1397,Z1397⟩,⟨Z2086,Z6800,Z2086,Z2086⟩,⟨Z2999,Z7474,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3500,(R Z7646 u88 88),(R Z87 u70 70)⟩,⟨Z995,Z4897,Z995,Z995⟩,⟨Z1577,(R (R Z5777 u62 62) u126 126),Z1577,Z1577⟩,⟨(R u109 Z2313 109),(R Z6956 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z300,Z3733,Z7754,Z300⟩,⟨Z1111,(R Z5055 u124 124),Z1111,Z1111⟩,⟨Z1756,(R Z6062 u70 70),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7125,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,⟨Z1296,(R (R Z5338 u62 62) u126 126),Z1296,Z1296⟩,⟨Z1975,Z6556,Z1975,Z1975⟩,⟨(R u120 Z2763 120),(R Z7399 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4746,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1420,Z5553,Z1420,Z1420⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6833,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3078 u64 64),(R Z7507 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R Z7671 u88 88),Z141⟩,⟨Z1018,Z4940,Z1018,Z1018⟩,⟨Z1599,(R Z5815 u124 124),Z1599,Z1599⟩,⟨(R u45 Z2331 45),(R (R Z6976 u70 70) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z336,Z3794,Z7787,Z336⟩,⟨Z1150,Z5230,Z1150,Z1150⟩,⟨(R u107 Z1828 107),Z6320,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z7191,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4386,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1317 26),Z5381,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2022,(R (R Z6719 u70 70) u88 88),Z2022,Z2022⟩,⟨(R u120 Z2820 120),(R Z7426 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z796 16),Z4784,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5661 u62 62) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2211 43),Z6858,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u128 Z3244 128),Z7549,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,Z7586,(R u65 Z22 65)⟩,⟨Z932,Z4849,Z932,Z932⟩,⟨Z1498,Z5716,Z1498,Z1498⟩,⟨(R u107 Z2241 107),(R (R Z6905 u70 70) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z184,Z3620,Z7703,Z184⟩,⟨Z1067,Z5007,Z1067,Z1067⟩,⟨Z1621,(R (R Z5862 u62 62) u126 126),Z1621,Z1621⟩,⟨(R u49 Z2490 49),(R Z7003 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z360,Z3864,Z360,Z360⟩,⟨Z1190,Z5272,Z1190,Z1190⟩,⟨Z1876,Z6418,Z1876,Z1876⟩,⟨(R Z2653 u56 56),(R Z7229 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z607,(R (R Z4616 u62 62) u126 126),Z607,Z607⟩,⟨Z1382,(R (R Z5462 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2067,Z6760,Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z7449,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,Z7630,(R u1 Z40 1)⟩,⟨Z982,(R (R Z4874 u62 62) u126 126),Z982,Z982⟩,⟨(R u26 Z1524 26),Z5756,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2275 107),(R Z6940 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z7739,(R u65 Z233 65)⟩,⟨Z1099,Z5029,Z1099,Z1099⟩,⟨(R u128 Z1655 128),Z6008,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2515 113),(R Z7032 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4042 u62 62) u126 126),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1223 u56 56),(R (R Z5305 u62 62) u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z1925 109),Z6506,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z7259,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4708,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1404,(R (R Z5530 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2090,Z6808,Z2090,Z2090⟩,⟨(R u107 Z3037 107),Z7484,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R Z7650 u88 88),(R u1 Z92 1)⟩,⟨Z999,Z4921,Z999,Z999⟩,⟨Z1581,(R Z5787 u124 124),Z1581,Z1581⟩,⟨(R u109 Z2317 109),(R Z6961 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z314,Z3759,Z7761,Z314⟩,⟨Z1115,Z5198,Z1115,Z1115⟩,⟨Z1772,(R Z6186 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z7132,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4244 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1304 u90 90),Z5357,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1991 u70 70),Z6588,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2776 120),(R Z7411 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4768,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u26 Z1425 26),(R (R Z5564 u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2177,Z6842,Z2177,Z2177⟩,⟨(R u109 Z3145 109),Z7513,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z161,Z3570,(R Z7678 u88 88),Z161⟩,⟨Z1029,Z4947,Z1029,Z1029⟩,⟨Z1604,(R Z5829 u124 124),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6982 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z344,Z3810,Z7797,Z344⟩,⟨Z1154,Z5247,Z1154,Z1154⟩,⟨Z1838,Z6332,Z1838,Z1838⟩,⟨(R u49 Z2588 49),Z7195,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4508 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1321 26),Z5389,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2041,(R Z6725 u70 70),Z2041,Z2041⟩,⟨Z2833,(R Z7430 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4794,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5670 u62 62) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),Z6869,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7559,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z7595,(R u65 Z26 65)⟩,⟨Z941,Z4858,Z941,Z941⟩,⟨Z1503,(R (R Z5730 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u43 Z2245 43),(R Z6910 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z188,Z3639,Z7716,Z188⟩,⟨Z1076,Z5013,Z1076,Z1076⟩,⟨Z1625,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R Z7011 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z365,Z3880,Z365,Z365⟩,⟨(R Z1196 u88 88),Z5277,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1881,Z6434,Z1881,Z1881⟩,⟨(R u120 Z2666 120),Z7238,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4632,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1388,(R (R Z5479 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2077,Z6782,Z2077,Z2077⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,(R Z7637 u88 88),(R u1 Z44 1)⟩,⟨Z986,(R Z4880 u124 124),Z986,Z986⟩,⟨(R u78 Z1553 78),Z5763,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2299 45),(R Z6946 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z251,Z3708,Z7744,Z251⟩,⟨Z1103,Z5035,Z1103,Z1103⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6034 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z7097,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z406,Z4056,Z406,Z406⟩,⟨(R Z1227 u56 56),(R (R Z5312 u62 62) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1939,Z6518,Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7270,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4732 u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1410,(R (R Z5540 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u120 Z2094 120),(R Z6819 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u107 Z3045 107),Z7491,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R Z7655 u88 88),(R u65 Z117 65)⟩,⟨Z1003,Z4928,Z1003,Z1003⟩,⟨Z1585,(R (R Z5794 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R Z6966 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z328,Z3763,Z7772,Z328⟩,⟨Z1139,(R Z5205 u124 124),Z1139,Z1139⟩,⟨Z1780,Z6298,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z7143,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4280,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1309 26),Z5363,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z1995 u70 70),Z6666,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2801,Z7415,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z782 16),Z4773,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u26 Z1429 26),(R (R Z5579 u62 62) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2197,Z6846,Z2197,Z2197⟩,⟨(R Z3153 u126 126),Z7524,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z167,Z3578,Z7688,Z167⟩,⟨(R Z1036 u88 88),(R (R Z4964 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1609,(R (R Z5837 u62 62) u126 126),Z1609,Z1609⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6988 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z348,Z3818,Z7803,Z348⟩,⟨Z1158,Z5257,Z1158,Z1158⟩,⟨Z1847,Z6340,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z7200,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4536,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1325 26),(R Z5394 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2047,Z6733,Z2047,Z2047⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7435,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4811 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1471,(R (R Z5678 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2227 107),Z6876,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3317,(R Z7568 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R Z7574 u88 88),(R u1 Z8 1)⟩,⟨(R u26 Z898 26),(R Z4823 u124 124),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1488,(R (R Z5696 u62 62) u126 126),Z1488,Z1488⟩,⟨(R u107 Z2233 107),(R Z6891 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z176,Z3599,Z7693,Z176⟩,⟨Z1042,Z4994,Z1042,Z1042⟩,⟨Z1614,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6994 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z353,Z3854,Z7835,Z353⟩,⟨Z1164,(R Z5265 u124 124),Z1164,Z1164⟩,⟨Z1856,Z6364,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z7217,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨(R u26 Z1332 26),(R (R Z5406 u62 62) u126 126),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨Z2053,Z6743,Z2053,Z2053⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7441,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7613,(R u65 Z32 65)⟩,⟨Z967,(R Z4865 u124 124),Z967,Z967⟩,⟨Z1514,(R (R Z5745 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u43 Z2250 43),(R Z6933 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z193,Z3656,Z7725,Z193⟩,⟨Z1091,Z5021,Z1091,Z1091⟩,⟨(R u16 Z1633 16),Z5976,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2508 113),(R Z7020 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3885,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1203,Z5284,Z1203,Z1203⟩,⟨Z1887,(R Z6456 u88 88),Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z7246,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4686 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1393,(R (R Z5501 u62 62) u126 126),Z1393,Z1393⟩,⟨(R u120 Z2083 120),Z6791,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7464,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R Z7643 u88 88),(R u65 Z69 65)⟩,⟨Z992,(R (R Z4892 u62 62) u126 126),Z992,Z992⟩,⟨Z1574,(R (R Z5772 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u45 Z2309 45),(R Z6952 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3719,Z7750,(R Z271 u14 14)⟩,⟨Z1108,(R (R Z5049 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1742,(R (R Z6054 u70 70) u88 88),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z7112 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4112 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1261 26),Z5330,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z1959,Z6545,Z1959,Z1959⟩,⟨(R Z2757 u56 56),Z7281,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4741,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1415 26),Z5546,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6825 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3075 u64 64),(R Z7503 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3548,(R Z7665 u88 88),(R u65 Z128 65)⟩,⟨Z1008,(R Z4934 u124 124),Z1008,Z1008⟩,⟨Z1590,(R (R Z5809 u62 62) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2328 109),(R (R Z6973 u70 70) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z333,Z3773,Z7780,Z333⟩,⟨(R (R Z1147 u70 70) u88 88),Z5224,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u107 Z1818 107),Z6308,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z7170,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4362 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1314 26),Z5377,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2018,(R Z6714 u70 70),Z2018,Z2018⟩,⟨(R u120 Z2817 120),(R Z7423 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4781 u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1447,Z5653,Z1447,Z1447⟩,⟨Z2204,Z6854,Z2204,Z2204⟩,⟨(R Z3236 u64 64),Z7535,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7582,(R u65 Z19 65)⟩,⟨Z925,(R Z4846 u124 124),Z925,Z925⟩,⟨Z1494,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2238 107),(R Z6897 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z180,Z3616,Z7699,Z180⟩,⟨Z1063,(R (R Z5000 u62 62) u126 126),Z1063,Z1063⟩,⟨Z1618,Z5856,Z1618,Z1618⟩,⟨(R Z2456 u64 64),(R Z6998 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z357,Z3861,Z357,Z357⟩,⟨Z1187,Z5269,Z1187,Z1187⟩,⟨Z1866,Z6406,Z1866,Z1866⟩,⟨(R Z2649 u56 56),Z7225,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z594,Z4596,Z594,Z594⟩,⟨Z1365,Z5423,Z1365,Z1365⟩,⟨Z2060,(R Z6752 u88 88),Z2060,Z2060⟩,⟨(R u49 Z2902 49),Z7446,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,Z7623,(R u1 Z37 1)⟩,⟨Z972,Z4869,Z972,Z972⟩,⟨Z1518,Z5753,Z1518,Z1518⟩,⟨(R u107 Z2270 107),(R Z6937 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,Z7735,(R u1 Z206 1)⟩,⟨Z1096,(R Z5026 u124 124),Z1096,Z1096⟩,⟨(R u16 Z1642 16),Z5992,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2512 113),(R Z7027 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z386,Z4020,Z386,Z386⟩,⟨Z1215,(R (R Z5296 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u45 Z1892 45),(R Z6486 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),Z7251,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4702 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1398,Z5522,Z1398,Z1398⟩,⟨(R u120 Z2087 120),Z6801,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u43 Z3005 43),Z7476,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R Z7647 u88 88),Z88⟩,⟨Z996,(R (R (R Z4901 u62 62) u124 124) u126 126),Z996,Z996⟩,⟨Z1578,(R Z5780 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R Z6957 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z308,Z3735,Z7756,Z308⟩,⟨Z1112,(R (R Z5056 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1768,(R Z6064 u70 70),Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z7126,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨Z1299,Z5339,Z1299,Z1299⟩,⟨Z1981,Z6562,Z1981,Z1981⟩,⟨(R u120 Z2764 120),Z7401,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z750,(R Z4748 u124 124),Z750,Z750⟩,⟨Z1422,(R Z5556 u124 124),Z1422,Z1422⟩,⟨Z2155,Z6837,Z2155,Z2155⟩,⟨Z3105,(R Z7508 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z158,Z3563,(R Z7673 u88 88),Z158⟩,⟨Z1019,Z4942,Z1019,Z1019⟩,⟨Z1600,(R (R Z5816 u62 62) u126 126),Z1600,Z1600⟩,⟨(R u45 Z2334 45),(R (R Z6977 u70 70) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z340,Z3795,Z7789,Z340⟩,⟨Z1151,(R Z5232 u124 124),Z1151,Z1151⟩,⟨(R u107 Z1830 107),Z6326,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2577 49),Z7192,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4414 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1318 26),Z5384,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2032,(R Z6721 u70 70),Z2032,Z2032⟩,⟨(R u120 Z2821 120),(R Z7427 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u16 Z797 16),Z4785,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5662,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2212 43),Z6861,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z3246 128),Z7552,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z7590,(R u65 Z23 65)⟩,⟨(R Z933 u90 90),Z4854,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1499,Z5720,Z1499,Z1499⟩,⟨Z2242,(R Z6906 u70 70),Z2242,Z2242⟩⟩,⟨⟨Z185,Z3632,Z7708,Z185⟩,⟨Z1070,(R Z5009 u124 124),Z1070,Z1070⟩,⟨Z1622,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1622,Z1622⟩,⟨(R u49 Z2491 49),(R Z7004 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3866,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1191,(R Z5274 u124 124),Z1191,Z1191⟩,⟨Z1877,Z6422,Z1877,Z1877⟩,⟨(R Z2654 u56 56),(R Z7232 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z611,Z4618,Z611,Z611⟩,⟨Z1383,(R (R Z5471 u62 62) u126 126),Z1383,Z1383⟩,⟨(R Z2072 u56 56),Z6762,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2934 113),Z7450,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7633 u88 88),(R u1 Z41 1)⟩,⟨Z983,Z4875,Z983,Z983⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z5759 u62 62) u126 126),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2277 107),(R Z6941 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3690,Z7741,(R u65 Z237 65)⟩,⟨Z1100,Z5031,Z1100,Z1100⟩,⟨(R u128 Z1658 128),Z6010,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2516 113),Z7072,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z4043 u62 62) u126 126),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1224 u56 56),Z5306,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z1930 109),Z6510,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z7261,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1407,Z5532,Z1407,Z1407⟩,⟨(R u120 Z2091 120),Z6812,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u107 Z3041 107),Z7486,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R Z7652 u88 88),(R u1 Z100 1)⟩,⟨Z1000,Z4923,Z1000,Z1000⟩,⟨Z1582,(R (R Z5788 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z6962 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z320,Z3760,Z7763,Z320⟩,⟨Z1126,Z5200,Z1126,Z1126⟩,⟨Z1775,Z6206,Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z7133,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z489,(R (R Z4246 u62 62) u126 126),Z489,Z489⟩,⟨(R Z1305 u90 90),(R Z5360 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z1992 u70 70),Z6594,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2779,Z7412,Z2779,Z2779⟩⟩,⟨⟨(R Z774 u80 80),Z4769,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1426 26),(R (R Z5570 u62 62) u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2178,Z6843,Z2178,Z2178⟩,⟨(R u109 Z3147 109),Z7517,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z162,Z3572,(R Z7680 u88 88),Z162⟩,⟨Z1030,(R Z4949 u124 124),Z1030,Z1030⟩,⟨Z1606,(R (R Z5830 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u109 Z2360 109),(R Z6983 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z345,Z3813,Z7798,Z345⟩,⟨Z1155,Z5248,Z1155,Z1155⟩,⟨Z1840,Z6334,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z7196,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4512,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1322 26),Z5390,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2043,(R Z6727 u70 70),Z2043,Z2043⟩,⟨Z2839,(R Z7431 u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4797 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1466,Z5671,Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z6870,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3300 128),Z7562,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z7601,(R u65 Z27 65)⟩,⟨Z957,Z4859,Z957,Z957⟩,⟨Z1506,(R (R Z5736 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u43 Z2246 43),(R Z6911 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z189,Z3641,Z7718,Z189⟩,⟨Z1077,Z5014,Z1077,Z1077⟩,⟨Z1627,Z5903,Z1627,Z1627⟩,⟨(R u49 Z2500 49),(R Z7012 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨(R Z1197 u88 88),Z5278,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1882,Z6438,Z1882,Z1882⟩,⟨(R u120 Z2667 120),Z7239,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z615,(R (R Z4642 u62 62) u126 126),Z615,Z615⟩,⟨Z1389,(R Z5485 u124 124),Z1389,Z1389⟩,⟨(R u120 Z2078 120),Z6783,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u26 Z2962 26),Z7456,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7638 u88 88),(R u1 Z45 1)⟩,⟨Z988,(R (R Z4881 u62 62) u126 126),Z988,Z988⟩,⟨(R u78 Z1559 78),(R Z5765 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2300 45),(R (R Z6947 u70 70) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z263,Z3712,Z7745,Z263⟩,⟨Z1104,(R (R Z5040 u62 62) u126 126),Z1104,Z1104⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6042 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z7102,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4060,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,Z5319,Z1254,Z1254⟩,⟨Z1943,Z6520,Z1943,Z1943⟩,⟨Z2731,Z7272,Z2731,Z2731⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4734,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1411,Z5541,Z1411,Z1411⟩,⟨(R u120 Z2095 120),(R Z6820 u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R Z3047 u124 124),Z7497,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R Z7656 u88 88),(R u65 Z118 65)⟩,⟨Z1004,Z4929,Z1004,Z1004⟩,⟨Z1586,Z5797,Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R Z6967 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z329,Z3764,Z7774,Z329⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5206 u62 62) u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1781,Z6300,Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z7147,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z500,(R (R Z4308 u62 62) u126 126),Z500,Z500⟩,⟨(R u26 Z1310 26),Z5372,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z1996,Z6682,Z1996,Z1996⟩,⟨Z2807,Z7417,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z783 16),Z4774,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1432,Z5580,Z1432,Z1432⟩,⟨Z2200,Z6849,Z2200,Z2200⟩,⟨Z3211,Z7525,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z172,Z3579,Z7689,Z172⟩,⟨(R Z1037 u88 88),Z4967,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1610,(R (R Z5841 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6989 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z349,Z3820,Z7813,Z349⟩,⟨Z1159,Z5258,Z1159,Z1159⟩,⟨Z1849,Z6342,Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z7209,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4542 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1326 26),(R (R Z5395 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2048,(R Z6736 u88 88),Z2048,Z2048⟩,⟨(R u120 Z2872 120),Z7436,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4814,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1472,Z5682,Z1472,Z1472⟩,⟨(R u107 Z2228 107),Z6879,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,(R Z7569 u88 88),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31635 ok31635)
