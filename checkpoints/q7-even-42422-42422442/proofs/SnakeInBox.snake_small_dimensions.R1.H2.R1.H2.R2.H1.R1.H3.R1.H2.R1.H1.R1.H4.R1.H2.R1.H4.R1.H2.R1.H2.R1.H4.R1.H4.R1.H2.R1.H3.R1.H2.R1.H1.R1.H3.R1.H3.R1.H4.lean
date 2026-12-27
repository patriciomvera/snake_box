import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s19910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100059182366748) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 950349691261059092) (lf 1400875) (lf 1400875)) (lf 6510288969) (lf 3514795)) (node (node (lf 110511187435657) (lf 927828389891833886) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638307680295) (lf 6051198665889813790732) (lf 34638307680295) (lf 34638307680295)) (lf 8929278100447367282850) (lf 92369915904040)) (node (node (lf 1204243) (lf 116553870114860) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 747678905762365460) (lf 1613893) (lf 1613893)) (lf 130857454665904) (lf 927820693310242832)) (node (node (lf 8191075032088930599054) (lf 1144027563506122804) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 53331750412361) (lf 7010555471708161441828) (lf 53331750412361) (lf 53331750412361)) (lf 3473693) (lf 756688303771942936))) (node (node (node (lf 7158066364012550996100) (lf 4295393308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 122606552809508) (lf 59926672416781) (lf 59926672416781)) (lf 778333) (lf 3539321)) (node (node (lf 7453250302387237781643) (lf 8265096195010743402526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558553) (lf 738667308461096972) (lf 35737953558553) (lf 35737953558553)) (lf 16577798375) (lf 136352529055788)) (node (node (lf 116558232961156) (lf 954873077803057196) (lf 116558232961156) (lf 116558232961156)) (node (lf 13893165191) (lf 936830093601931284) (lf 13893165191) (lf 13893165191)) (lf 16712130791) (lf 79169132527632)) (node (node (lf 1368227) (lf 9150539923744552026166) (lf 1368227) (lf 1368227)) (node (lf 1843409) (lf 7010555472807673069606) (lf 1843409) (lf 1843409)) (lf 3244331) (lf 954846689523777560))) (node (node (node (lf 13221601413) (lf 1008916274136809500) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585039) (lf 116010422992946) (lf 61027123585039) (lf 61027123585039)) (lf 6510321749) (lf 107212584615960)) (node (node (lf 113810124972175) (lf 1008898681950552104) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564851) (lf 792710503989641228) (lf 1564851) (lf 1564851)) (lf 136904835915945) (lf 954863187500105782)) (node (node (lf 10330428896601853558792) (lf 123151745187886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8560226109437932765320) (lf 1044926383753330726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140204243140798) (lf 9371765723749927010320)) (node (node (lf 127005875314855) (lf 1144037459110920256) (lf 127005875314855) (lf 127005875314855)) (node (lf 12544182333624451366932) (lf 936842188229836842) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3440961) (lf 1116976278525181976))) (node (node (node (lf 1122313) (lf 9371702681051725103134) (lf 1122313) (lf 1122313)) (node (lf 30240126951443) (lf 738665109437841416) (lf 30240126951443) (lf 30240126951443)) (lf 123709958062240) (lf 116559171977244)) (node (node (lf 114908697059469) (lf 9371900844932887904296) (lf 114908697059469) (lf 114908697059469)) (node (lf 69823216672815) (lf 765699907113009166) (lf 69823216672815) (lf 69823216672815)) (lf 200118431940652) (lf 1144030864524427348)) (node (node (lf 10671579275) (lf 1144037459110920238) (lf 10671579275) (lf 10671579275)) (node (lf 13960298636) (lf 127554087092280) (lf 13960298636) (lf 13960298636)) (lf 3244301) (lf 83566373601304)) (node (node (lf 26940786647049) (lf 950373879711924232) (lf 26940786647049) (lf 26940786647049)) (lf 2023641) (lf 3457359) (lf 819741997224149020)))) (node (node (node (node (lf 1138821) (lf 116553870049308) (lf 1138821) (lf 1138821)) (node (lf 10994736874783114616866) (lf 122606553661476) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5973286937) (lf 3228009)) (node (node (lf 7379454313395251101828) (lf 1144001175226843166) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 135801968418983) (lf 666609717912698892) (lf 135801968418983) (lf 135801968418983)) (lf 7315693637) (lf 13086654508)) (node (node (lf 12013723795) (lf 100059853537324) (lf 12013723795) (lf 12013723795)) (node (lf 14295834821) (lf 765693304271880212) (lf 14295834821) (lf 14295834821)) (lf 1990869) (lf 711647908914774032)) (node (node (lf 88521357598865) (lf 1117015860944044084) (lf 88521357598865) (lf 88521357598865)) (node (lf 14027448521) (lf 855774093315080228) (lf 14027448521) (lf 14027448521)) (lf 3440927) (lf 9371702677753190219800))) (node (node (node (lf 2483101701) (lf 139646432870428) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349391) (lf 950356289807319082) (lf 26941189349391) (lf 26941189349391)) (lf 761883) (lf 3359103)) (node (node (lf 9731940491) (lf 9371954882630858309662) (lf 9731940491) (lf 9731940491)) (node (lf 66524279136281) (lf 738667311950757900) (lf 66524279136281) (lf 66524279136281)) (lf 16040911015) (lf 116559171977262)) (node (node (lf 3691241495) (lf 954876376337989676) (lf 3691241495) (lf 3691241495)) (node (lf 40136939708425) (lf 801730904363253796) (lf 40136939708425) (lf 40136939708425)) (lf 17114783927) (lf 1116971880478507024)) (node (node (lf 29140078370853) (lf 9372062982216054931510) (lf 29140078370853) (lf 29140078370853)) (node (lf 123709085524113) (lf 6567833617236861780010) (lf 123709085524113) (lf 123709085524113)) (lf 3457327) (lf 83567179104280))) (node (node (node (lf 7231862348606289805445) (lf 1008919572671741980) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416622125) (lf 720652915320127496) (lf 35737416622125) (lf 35737416622125)) (lf 778319) (lf 1008913529116033048)) (node (node (lf 927828394321764486) (lf 1008898681950601256) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466523) (lf 792710507479302156) (lf 1466523) (lf 1466523)) (lf 16712016041) (lf 1116999922186387510)) (node (node (lf 10330573028832560988168) (lf 1008906378532012078) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1663051) (lf 93469226237994) (lf 1663051) (lf 1663051)) (lf 8523817025) (lf 1008885487811166224)) (node (node (lf 1035920284480454790) (lf 9371900862525073948744) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 972894631594852500) (lf 855780690384846896) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178821) (lf 9150485864056349065240))) (node (node (node (lf 40134926082057) (lf 900806791724892190) (lf 40134926082057) (lf 40134926082057)) (node (lf 1089971177395601554) (lf 7674611221371986198536) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 876647) (lf 89620801224734)) (node (node (lf 114909770817679) (lf 3490037804) (lf 114909770817679) (lf 114909770817679)) (node (lf 17114325175) (lf 936826793187803150) (lf 17114325175) (lf 17114325175)) (lf 17114718443) (lf 1144037463741677664)) (node (node (lf 1279038238836817932) (lf 1008906378532012084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100949364644900102929465414) (lf 747687701855387684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3440913) (lf 1008889885857382424)) (node (node (lf 97318121824421) (lf 950349690724188172) (lf 97318121824421) (lf 97318121824421)) (lf 1728663) (lf 3391829) (lf 954849988058529820)))) (node (node (node (node (lf 1138823) (lf 3490037788) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 122607358967856) (lf 26941055131685) (lf 26941055131685)) (lf 16711885013) (lf 3342703)) (node (node (lf 2885787659) (lf 9150404802561591132190) (lf 2885787659) (lf 2885787659)) (node (lf 1107986125593821334) (lf 792721504743063564) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15638241445) (lf 13086752812)) (node (node (lf 46731190542357) (lf 1116992771199516716) (lf 46731190542357) (lf 46731190542357)) (node (lf 14295801989) (lf 7010555462912068419604) (lf 14295801989) (lf 14295801989)) (lf 136355684057300) (lf 9150296708473952649232)) (node (node (lf 88521290481808) (lf 1008906378532094006) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027448521) (lf 90167201693732) (lf 14027448521) (lf 14027448521)) (lf 3178789) (lf 83567179038744))) (node (node (node (lf 4630683653) (lf 1116992771199516700) (lf 4630683653) (lf 4630683653)) (node (lf 34637770743847) (lf 1004400585250062384) (lf 34637770743847) (lf 34637770743847)) (lf 614427) (lf 107212047908880)) (node (node (lf 25840603766799) (lf 819747494782402600) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638497305) (lf 6567806579146423091212) (lf 31339638497305) (lf 31339638497305)) (lf 1908841) (lf 10939269172)) (node (node (lf 12282175639) (lf 1008922871206674476) (lf 12282175639) (lf 12282175639)) (node (lf 57729259970569) (lf 936838893184614436) (lf 57729259970569) (lf 57729259970569)) (lf 8121032761) (lf 1116971880478523408)) (node (node (lf 92370051022980) (lf 1144024264971190336) (lf 92370051022980) (lf 92370051022980)) (node (lf 1745107) (lf 8781442906086034505770) (lf 1745107) (lf 1745107)) (lf 3522869) (lf 1116976278525083672))) (node (node (node (lf 2617368583) (lf 1117009263874179100) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622097) (lf 7674512142180183867400) (lf 35737416622097) (lf 35737416622097)) (lf 1827023) (lf 10939105308)) (node (node (lf 44531361898505) (lf 8264961092519480180776) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564735) (lf 76973062160396) (lf 1564735) (lf 1564735)) (lf 7449976939) (lf 123156241842240)) (node (node (lf 7969714099905612644488) (lf 123151745286190) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15772278987) (lf 93469226663978) (lf 15772278987) (lf 15772278987)) (lf 3293443) (lf 9150539902853831098384)) (node (node (lf 26940786663461) (lf 8265096221399022469198) (lf 26940786663461) (lf 26940786663461)) (node (lf 729111) (lf 8781505959779352690736) (lf 729111) (lf 729111)) (lf 3342661) (lf 9150539907251877609496))) (node (node (node (lf 79791760605869319544422404) (lf 1116979577059901470) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339638464533) (lf 936823494652919816) (lf 31339638464533) (lf 31339638464533)) (lf 1990885) (lf 900809546275553310)) (node (node (lf 114909770817677) (lf 113254932529196) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362592313) (lf 87970862792724) (lf 4362592313) (lf 4362592313)) (lf 17114718415) (lf 684626312492679184)) (node (node (lf 1279072873654419468) (lf 113254932676660) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 100949364644899552838074382) (lf 765702100364902436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3408153) (lf 711652307498156056)) (node (node (lf 97318121808009) (lf 116007872430092) (lf 97318121808009) (lf 97318121808009)) (lf 1630359) (lf 3359063) (lf 92361929850908)))) (node (node (node (node (lf 1335435) (lf 123151745138716) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 1004396186398179364) (lf 59926403964965) (lf 59926403964965)) (lf 15101272217) (lf 3408249)) (node (node (lf 11476770955) (lf 1008893184392560670) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813353) (lf 87970326347788) (lf 31339772813353) (lf 31339772813353)) (lf 7449944167) (lf 116561319460908)) (node (node (lf 117108257235077) (lf 116553870213164) (lf 117108257235077) (lf 117108257235077)) (node (lf 13893181639) (lf 855765297222058004) (lf 13893181639) (lf 13893181639)) (lf 8121147447) (lf 9371702673355143708688)) (node (node (lf 303139) (lf 9150485880549023481910) (lf 303139) (lf 303139)) (node (lf 14027448465) (lf 1071946878650515492) (lf 14027448465) (lf 14027448465)) (lf 3162407) (lf 1008889885857513496))) (node (node (node (lf 11074084997) (lf 116553870213148) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810447) (lf 950373882396278832) (lf 61026049810447) (lf 61026049810447)) (lf 1728715) (lf 1008913528579162128)) (node (node (lf 81605370723237347941498886) (lf 1008898681950535720) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 66524816023593) (lf 8560054939110678544396) (lf 66524816023593) (lf 66524816023593)) (lf 13282196222757367775272) (lf 123158389325876)) (node (node (lf 12282224791) (lf 1144037459110920236) (lf 12282224791) (lf 12282224791)) (node (lf 128106595131529) (lf 765703206855852070) (lf 128106595131529) (lf 128106595131529)) (lf 2089087) (lf 1143993478645448720)) (node (node (lf 1368103) (lf 1008922871206674496) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 882798990016839722) (lf 1744981) (lf 1744981)) (lf 3277113) (lf 9150404799263056248856))) (node (node (node (lf 11208351879) (lf 1144050653250650140) (lf 11208351879) (lf 11208351879)) (node (lf 35737416572945) (lf 792721504474628104) (lf 35737416572945) (lf 35737416572945)) (lf 6510288977) (lf 100066497314844)) (node (node (lf 10035389090457605734408) (lf 1008898681950699560) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35738356146207) (lf 1071933684510982156) (lf 35738356146207) (lf 35738356146207)) (lf 16040943787) (lf 139651063988288)) (node (node (lf 972865490711117960) (lf 1008922871206674478) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13624713357) (lf 97867272749106) (lf 13624713357) (lf 13624713357)) (lf 3178761) (lf 9372062961325334003728)) (node (node (lf 31338833174537) (lf 9150593983432754987092) (lf 31338833174537) (lf 31338833174537)) (node (lf 103367511432038938879508502) (lf 936853181466918968) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3539273) (lf 9372062965723380514840))) (node (node (node (lf 110511187370119) (lf 1116979577059917854) (lf 110511187370119) (lf 110511187370119)) (node (lf 1387139475112755220) (lf 8560226073697495678984) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1892515) (lf 1008913529518686238)) (node (node (lf 114910844690577) (lf 139646432821292) (lf 114910844690577) (lf 114910844690577)) (node (lf 565315) (lf 6493992585651732906004) (lf 565315) (lf 565315)) (lf 15638077617) (lf 79167790219280)) (node (node (lf 10551960982613777399822) (lf 139646432968756) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8191291231262545068174) (lf 765702103854563364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3522841) (lf 8264852997332330070040)) (node (node (lf 792726454291169416) (lf 1004396184921784334) (lf 792726454291169416) (lf 792726454291169416)) (lf 6510288981) (lf 3408225) (lf 1116985074618007580))))) (node (node (node (node (node (lf 90119) (lf 4295327772) (lf 90119) (lf 90119)) (node (lf 25841543503883) (lf 116008409726996) (lf 25841543503883) (lf 25841543503883)) (lf 8120967257) (lf 3539297)) (node (node (lf 110512261177481) (lf 954849988058710046) (lf 110512261177481) (lf 110512261177481)) (node (lf 93696104730989123407855638) (lf 6272559594774731063308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315726437) (lf 92369916002344)) (node (node (lf 3422724115) (lf 123151745187884) (lf 3422724115) (lf 3422724115)) (node (lf 11953940565910847266882) (lf 7010510426915794632724) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 15570960560) (lf 1008885487810871312)) (node (node (lf 8191210140627843104918) (lf 1008922871206674484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535523123217) (lf 792723701618835492) (lf 44535523123217) (lf 44535523123217)) (lf 3522845) (lf 6715371531134182948888))) (node (node (node (lf 1089541) (lf 113254932578332) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 116009483468836) (lf 59926403915789) (lf 59926403915789)) (lf 761939) (lf 3187075)) (node (node (lf 1155085) (lf 9150539910550412492830) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 7010501415318493364236) (lf 66524816023607) (lf 66524816023607)) (lf 15638257863) (lf 139648916504620)) (node (node (lf 116558434312324) (lf 1008916274136809516) (lf 116558434312324) (lf 116558434312324)) (node (lf 8486430125394151096454) (lf 747687708834709540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712130743) (lf 900799095143497744)) (node (node (lf 1400995) (lf 9371900852629469298742) (lf 1400995) (lf 1400995)) (node (lf 15101206673) (lf 8781442903887011250214) (lf 15101206673) (lf 15101206673)) (lf 3309867) (lf 1008889885857529880))) (node (node (node (lf 11074183301) (lf 1117002666804314140) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 122607492759602) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510321693) (lf 89620398735384)) (node (node (lf 113810124955787) (lf 1144006672784932904) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564843) (lf 7010555458514021908492) (lf 1564843) (lf 1564843)) (lf 15638241481) (lf 1008906383028650038)) (node (node (lf 10330573011789929414664) (lf 136347495333934) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8560262138234951729288) (lf 91270203408422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203706269886) (lf 900799095143661584)) (node (node (lf 127005875298439) (lf 1144050653250650176) (lf 127005875298439) (lf 127005875298439)) (node (lf 14564368581) (lf 1071950177185398826) (lf 14564368581) (lf 14564368581)) (lf 3506497) (lf 1143997876692058136))) (node (node (node (lf 22541666230281) (lf 86864505962526) (lf 22541666230281) (lf 22541666230281)) (node (lf 63225610018867) (lf 7674584199774221926408) (lf 63225610018867) (lf 63225610018867)) (lf 123709957996704) (lf 123156241842204)) (node (node (lf 88520417992841) (lf 9150593959243499175976) (lf 88520417992841) (lf 88520417992841)) (node (lf 69823216672799) (lf 738668407972724750) (lf 69823216672799) (lf 69823216672799)) (lf 1957999) (lf 1117015863829921888)) (node (node (lf 1302683) (lf 1144050653250650158) (lf 1302683) (lf 1302683)) (node (lf 13557596300) (lf 10738303032) (lf 13557596300) (lf 13557596300)) (lf 3244303) (lf 819738698689249304)) (node (node (lf 31338833158153) (lf 1004417075240370184) (lf 31338833158153) (lf 31338833158153)) (lf 1777815) (lf 3490127) (lf 86865713807388)))) (node (node (node (node (lf 1204357) (lf 123151745122332) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 116009886548010) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 8120901657) (lf 3260777)) (node (node (lf 7379454317793767399558) (lf 819741997895434270) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 855784546461073558) (lf 738678309214519308) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315693605) (lf 100066497314860)) (node (node (lf 7748434236364146507923) (lf 900819985864507436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15369576645) (lf 765693307761541140) (lf 15369576645) (lf 15369576645)) (lf 2040037) (lf 711647910256951312)) (node (node (lf 123705863954585) (lf 1144037459110920244) (lf 123705863954585) (lf 123705863954585)) (node (lf 15101206735) (lf 882795691481956388) (lf 15101206735) (lf 15101206735)) (lf 3473695) (lf 83565971079192))) (node (node (node (lf 4630585349) (lf 100059853537308) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994343) (lf 1004399485335765034) (lf 34637904994343) (lf 34637904994343)) (lf 680011) (lf 3383707)) (node (node (lf 9731940485) (lf 9372062969021915398174) (lf 9731940485) (lf 9731940485)) (node (lf 35737953542185) (lf 8781388846397831544844) (lf 35737953542185) (lf 35737953542185)) (lf 16577781927) (lf 123156241842222)) (node (node (lf 10268893331) (lf 1008919572671741996) (lf 10268893331) (lf 10268893331)) (node (lf 57729259986953) (lf 90170691354660) (lf 57729259986953) (lf 57729259986953)) (lf 16577781943) (lf 1143993478645383184)) (node (node (lf 88255274414894044227608610) (lf 927851479636181056) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14027399313) (lf 792726996664057898) (lf 14027399313) (lf 14027399313)) (lf 3506479) (lf 900803493190074392))) (node (node (node (lf 1105927) (lf 1117005965339246620) (lf 1105927) (lf 1105927)) (node (lf 26941189365777) (lf 6493884492663606050824) (lf 26941189365777) (lf 26941189365777)) (lf 1040479) (lf 1144003925751349272)) (node (node (lf 927828394254614662) (lf 1116985074618105896) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1400987) (lf 801717706734059532) (lf 1400987) (lf 1400987)) (lf 15638012073) (lf 1144021519950659638)) (node (node (lf 10330573028832560971784) (lf 1116992771199516718) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1695947) (lf 882798996190953514) (lf 1695947) (lf 1695947)) (lf 8523620417) (lf 1116971880478670864)) (node (node (lf 8486322021408760414342) (lf 9150593976835685220424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 778329) (lf 936845484885475376) (lf 778329) (lf 778329)) (lf 3195205) (lf 9371846792941266337816))) (node (node (node (lf 79790579942186610048679940) (lf 927828389891768350) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339638579237) (lf 792708304966385672) (lf 31339638579237) (lf 31339638579237)) (lf 106994141370981130044981282) (lf 107212987269150)) (node (node (lf 88520417976457) (lf 100059182383148) (lf 88520417976457) (lf 88520417976457)) (node (lf 17114325151) (lf 738678309751390228) (lf 17114325151) (lf 17114325151)) (lf 16040943823) (lf 1144050655733727352)) (node (node (lf 10478164980977407000588) (lf 1116992771199516724) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100948774286038799349235726) (lf 7674593222366639472676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3457297) (lf 1116976278524887064)) (node (node (lf 128104447402149) (lf 1004392886252634124) (lf 128104447402149) (lf 128104447402149)) (lf 2023647) (lf 3424597) (lf 1008893184392282140)))) (node (node (node (node (lf 1204359) (lf 4295344156) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 122607493185586) (lf 26941055131661) (lf 26941055131661)) (lf 14564368537) (lf 3482023)) (node (node (lf 2885804043) (lf 9371765731446508404766) (lf 2885804043) (lf 2885804043)) (node (lf 1107989974220062870) (lf 87970325921804) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1876165) (lf 109962102112300)) (node (node (lf 46732801155093) (lf 1144014369366392876) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412670170696942895236) (lf 792714905525813268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023543) (lf 756683905188560912)) (node (node (lf 123156108132504) (lf 1116992771199598646) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912858284177) (lf 1071946878650089508) (lf 114912858284177) (lf 114912858284177)) (lf 3195173) (lf 900803493190008856))) (node (node (node (lf 4630814725) (lf 1144014369366392860) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 116010288349232) (lf 25841409253391) (lf 25841409253391)) (lf 1007643) (lf 954852740864573456)) (node (node (lf 43432789811215) (lf 92363272060968) (lf 43432789811215) (lf 43432789811215)) (node (lf 66524279119913) (lf 765688906225369100) (lf 66524279119913) (lf 66524279119913)) (lf 66527500509225) (lf 13086752820)) (node (node (lf 10671546515) (lf 1117009263874179116) (lf 10671546515) (lf 10671546515)) (node (lf 57729796874249) (lf 1044925284241702948) (lf 57729796874249) (lf 57729796874249)) (lf 13872496543862660726840) (lf 1143993478645399568)) (node (node (lf 125355601207458) (lf 954876376337989696) (lf 125355601207458) (lf 125355601207458)) (node (lf 1728707) (lf 801734195918815274) (lf 1728707) (lf 1728707)) (lf 3359031) (lf 1143997876691959832))) (node (node (node (lf 9597689991) (lf 1144030862041055260) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605737) (lf 738678308946083848) (lf 35737416605737) (lf 35737416605737)) (lf 2089183) (lf 13086588956)) (node (node (lf 10035244958226898321416) (lf 9150404808059149271080) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35738356211759) (lf 855760902262603788) (lf 35738356211759) (lf 35738356211759)) (lf 7315742763) (lf 136350381572160)) (node (node (lf 972865490711134356) (lf 136347495432238) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15772246155) (lf 96767761121328) (lf 15772246155) (lf 15772246155)) (lf 3326211) (lf 9371900831738748370960)) (node (node (lf 31338833174565) (lf 9150593980134220103758) (lf 31338833174565) (lf 31338833174565)) (node (lf 679959) (lf 8781587024572645507120) (lf 679959) (lf 679959)) (lf 3408201) (lf 9371900836136794882072))) (node (node (node (lf 79791760605869320014209030) (lf 1144001175226777630) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11363446580124630417428) (lf 74774038904840) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1925351) (lf 927831144039825438)) (node (node (lf 114910844559501) (lf 116553870065708) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362592305) (lf 855771900063236116) (lf 4362592305) (lf 4362592305)) (lf 1144045712696983758) (lf 9150269686876188377104)) (node (node (lf 1302559) (lf 116553870213172) (lf 1302559) (lf 1302559)) (node (lf 131405666967695) (lf 7010528450110397169700) (lf 131405666967695) (lf 131405666967695)) (lf 3424537) (lf 6715326495137909162008)) (node (node (lf 128104984289445) (lf 122604942196748) (lf 128104984289445) (lf 128104984289445)) (lf 2023575) (lf 3424599) (lf 819747494782369820)))) (node (node (node (node (lf 1597579) (lf 136347495284764) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 950356289404665892) (lf 59926403964941) (lf 59926403964941)) (lf 16711885001) (lf 3424633)) (node (node (lf 13624254603) (lf 1116979577060065310) (lf 13624254603) (lf 13624254603)) (node (lf 31339772813337) (lf 6272631652368769122316) (lf 31339772813337) (lf 31339772813337)) (lf 7047274535) (lf 123156241842220)) (node (node (lf 83572884127876) (lf 123151745286188) (lf 83572884127876) (lf 83572884127876)) (node (lf 15503794375) (lf 936830091722686484) (lf 15503794375) (lf 15503794375)) (lf 8523800631) (lf 79167924568080)) (node (node (lf 319523) (lf 8265069186607118663734) (lf 319523) (lf 319523)) (node (lf 15101206729) (lf 6494019617145101828134) (lf 15101206729) (lf 15101206729)) (lf 3211559) (lf 1116976278525018136))) (node (node (node (lf 13221568645) (lf 123151745286172) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 116010288775216) (lf 34637770711055) (lf 34637770711055)) (lf 1728667) (lf 1144003925214478352)) (node (node (lf 87420906365067) (lf 1116985074618040360) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524816023577) (lf 765688909715030028) (lf 66524816023577) (lf 66524816023577)) (lf 13282196222757233557544) (lf 139648916504628)) (node (node (lf 12282159239) (lf 1144050653250650156) (lf 12282159239) (lf 12282159239)) (node (lf 128107132035209) (lf 792724804620124198) (lf 128107132035209) (lf 128107132035209)) (lf 8523735103) (lf 819734301314039824)) (node (node (lf 30239724216359) (lf 1117009263874179136) (lf 30239724216359) (lf 30239724216359)) (node (lf 12544200349672429731908) (lf 1044928579018096682) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3350935) (lf 9371765728147973521432))) (node (node (node (lf 13355835527) (lf 756691601769955358) (lf 13355835527) (lf 13355835527)) (node (lf 11879653521) (lf 936836692550746120) (lf 11879653521) (lf 11879653521)) (lf 12986944728738600517712) (lf 107214597963804)) (node (node (lf 79724190736521) (lf 1116985074618204200) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823350956079) (lf 7674512145478718750734) (lf 69823350956079) (lf 69823350956079)) (lf 15772246187) (lf 954876381639639118)) (node (node (lf 1269787) (lf 1117009263874179118) (lf 1269787) (lf 1269787)) (node (lf 14027366541) (lf 97867273175090) (lf 14027366541) (lf 14027366541)) (lf 3227913) (lf 711652306021744664)) (node (node (lf 57728185999399) (lf 9371954912317672259668) (lf 57728185999399) (lf 57728185999399)) (node (lf 1777875) (lf 107759387836472) (lf 1777875) (lf 1777875)) (lf 3359055) (lf 86864371630108))) (node (node (node (lf 84122371432581) (lf 819741997224329246) (lf 84122371432581) (lf 84122371432581)) (node (lf 1499191) (lf 936823496532164616) (lf 1499191) (lf 1499191)) (lf 1990891) (lf 1116982328389730334)) (node (node (lf 7674638247921714299016) (lf 4295393324) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1614019) (lf 738671706507608084) (lf 1614019) (lf 1614019)) (lf 15973810384) (lf 79167924437008)) (node (node (lf 10551960982613777367054) (lf 1117002666804314164) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8781650092566125297806) (lf 8781415881189735350308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3375389) (lf 9150296712871999160344)) (node (node (lf 1044931881915957412) (lf 950356287928270862) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5973385289) (lf 3440993) (lf 1144006672784883740))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109955994976284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 122605479493652) (lf 58827026571307) (lf 58827026571307)) (lf 6510288921) (lf 3309923)) (node (node (lf 110512261243017) (lf 1008893184392462366) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 6493920523659648335884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047258181) (lf 954855490918711336)) (node (node (lf 10403094675) (lf 136347495333932) (lf 10403094675) (lf 10403094675)) (node (lf 11953940559313576148996) (lf 6494019607249497178132) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1990835) (lf 1116971880478375952)) (node (node (lf 8191210140627843104910) (lf 1117009263874179124) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 53331750412305) (lf 7674647265562168016932) (lf 53331750412305) (lf 53331750412305)) (lf 3359007) (lf 756688304577249304))) (node (node (node (lf 872488965) (lf 123151745187868) (lf 872488965) (lf 872488965)) (node (lf 26941189349415) (lf 122606553235492) (lf 26941189349415) (lf 26941189349415)) (lf 761931) (lf 3219847)) (node (node (lf 24740957921293) (lf 9371900839435329765406) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772715033) (lf 7674584201973245181964) (lf 31339772715033) (lf 31339772715033)) (lf 15638257831) (lf 139651063988268)) (node (node (lf 2080579607) (lf 1117002666804314156) (lf 2080579607) (lf 2080579607)) (node (lf 1646665) (lf 765702107344224292) (lf 1646665) (lf 1646665)) (lf 17114783987) (lf 927820693310373904)) (node (node (lf 1466531) (lf 9150593966940080570422) (lf 1466531) (lf 1466531)) (node (lf 1712273) (lf 855775192826708006) (lf 1712273) (lf 1712273)) (lf 3359023) (lf 1116976278525034520))) (node (node (node (lf 13221666949) (lf 1144024264971190300) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 14160855096) (lf 1450033) (lf 1450033)) (lf 6241820701) (lf 107212584779800)) (node (node (lf 927820697673220230) (lf 92363272126504) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1564827) (lf 7231916387398939181068) (lf 1564827) (lf 1564827)) (lf 15638241449) (lf 1008913531129298998)) (node (node (lf 10330573028832560988180) (lf 139646432870446) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8560262142083443769480) (lf 792727003643379754) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1148553160883421374) (lf 927820693310537744)) (node (node (lf 819747502366670982) (lf 8265096218100487585864) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564368533) (lf 801737494453698608) (lf 14564368533) (lf 14564368533)) (lf 3522881) (lf 7822320290746845429784))) (node (node (node (lf 40133852274697) (lf 819741997224263710) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225610002451) (lf 7674593206973476683784) (lf 63225610002451) (lf 63225610002451)) (lf 1013431976446263456) (lf 136350381572124)) (node (node (lf 97316511015049) (lf 9371954888128416448552) (lf 97316511015049) (lf 97316511015049)) (node (lf 69823216607263) (lf 6494001589552452780046) (lf 69823216607263) (lf 69823216607263)) (lf 69826438094895) (lf 1117015865977405536)) (node (node (lf 1269907) (lf 100059853537332) (lf 1269907) (lf 1269907)) (node (lf 13960249484) (lf 107762877825092) (lf 13960249484) (lf 13960249484)) (lf 3293455) (lf 83567178907672)) (node (node (lf 57728185999397) (lf 950340894631034892) (lf 57728185999397) (lf 57728185999397)) (lf 1728711) (lf 3539279) (lf 900806791724777500)))) (node (node (node (node (lf 1335429) (lf 136347495268380) (lf 1335429) (lf 1335429)) (node (lf 15771984011) (lf 122606956314666) (lf 15771984011) (lf 15771984011)) (lf 15101272277) (lf 3244397)) (node (node (lf 7379454317793767399556) (lf 7822239229252087496734) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1107989974220161190) (lf 747685508469276684) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1908965) (lf 107214597963820)) (node (node (lf 1220629) (lf 927841584031383596) (lf 1220629) (lf 1220629)) (node (lf 13490495621) (lf 6567833605142233874452) (lf 13490495621) (lf 13490495621)) (lf 2040021) (lf 7822131135164449013776)) (node (node (lf 123705863954577) (lf 1144050653250650164) (lf 123705863954577) (lf 123705863954577)) (node (lf 1712335) (lf 936838887815708708) (lf 1712335) (lf 1712335)) (lf 3490079) (lf 83566373732376))) (node (node (node (lf 4630618117) (lf 954863182198259740) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 122606955888682) (lf 61026184060967) (lf 61026184060967)) (lf 679963) (lf 3473791)) (node (node (lf 79174300680324) (lf 92362064101416) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737953542169) (lf 747674507715854348) (lf 35737953542169) (lf 35737953542169)) (lf 15503777959) (lf 136350381572142)) (node (node (lf 10671562903) (lf 1117005965339246636) (lf 10671562903) (lf 10671562903)) (node (lf 57729796874309) (lf 855774099891798052) (lf 57729796874309) (lf 57729796874309)) (lf 9372063017957968363702) (lf 79169132544016)) (node (node (lf 88255274378863047984037892) (lf 954873077803057216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101206673) (lf 7010555475006696325162) (lf 15101206673) (lf 15101206673)) (lf 3391797) (lf 927825091356950552))) (node (node (node (lf 1006706695) (lf 1144027563506122780) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622121) (lf 630578718380752904) (lf 35737416622121) (lf 35737416622121)) (lf 778271) (lf 1144021517937393688)) (node (node (lf 1187857) (lf 1144006672784982056) (lf 1187857) (lf 1187857)) (node (lf 12819194011) (lf 882782497342423052) (lf 12819194011) (lf 12819194011)) (lf 136904835670185) (lf 116559171977280)) (node (node (lf 88520954912905) (lf 1144014369366392878) (lf 88520954912905) (lf 88520954912905)) (node (lf 1925323) (lf 936842191719497770) (lf 1925323) (lf 1925323)) (lf 8120967233) (lf 1143993478645547024)) (node (node (lf 1035927981061849222) (lf 9371954905720602493000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 729159) (lf 96764271460400) (lf 729159) (lf 729159)) (lf 3227973) (lf 7822347312344609701912))) (node (node (node (lf 79791760533807327459983364) (lf 954849988058644510) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339638579221) (lf 7010555456314998652936) (lf 31339638579221) (lf 31339638579221)) (lf 1892581) (lf 89620801290270)) (node (node (lf 97316510998665) (lf 4295344172) (lf 97316510998665) (lf 97316510998665)) (node (lf 140200551833759) (lf 765699907515662356) (lf 140200551833759) (lf 140200551833759)) (lf 17114718439) (lf 1144050657881211000)) (node (node (lf 1279072873654468628) (lf 1144014369366392884) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100949364644900102929465358) (lf 6494019616045590200356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3522833) (lf 1143997876691763224)) (node (node (lf 97318121824393) (lf 1004396184787566604) (lf 97318121824393) (lf 97318121824393)) (lf 1826967) (lf 3490133) (lf 1116979577059786780)))) (node (node (node (node (lf 1335431) (lf 113254932529180) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 14161281132) (lf 59926672416811) (lf 59926672416811)) (lf 15101272265) (lf 3252619)) (node (node (lf 9597722763) (lf 900806791725056030) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 882793497290637324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876133) (lf 109964249595948)) (node (node (lf 46732801187861) (lf 109955995140140) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630279) (lf 7674647256766074994708) (lf 1630279) (lf 1630279)) (lf 8121147507) (lf 756683906530738192)) (node (node (lf 123156108132496) (lf 1144014369366474806) (lf 123156108132496) (lf 123156108132496)) (node (lf 15101206735) (lf 855774096402137124) (lf 15101206735) (lf 15101206735)) (lf 3227941) (lf 927825091356885016))) (node (node (node (lf 9463472261) (lf 109955995140124) (lf 9463472261) (lf 9463472261)) (node (lf 34637770743823) (lf 122607358115888) (lf 34637770743823) (lf 34637770743823)) (lf 1827019) (lf 954870333050617872)) (node (node (lf 43433863553039) (lf 900812289283031080) (lf 43433863553039) (lf 43433863553039)) (node (lf 66524279119897) (lf 7010528436916257636364) (lf 66524279119897) (lf 66524279119897)) (lf 13282128667113555558440) (lf 116559171977268)) (node (node (lf 12282159251) (lf 1144030862041055276) (lf 12282159251) (lf 12282159251)) (node (lf 99135164195684672269221896) (lf 90170691780644) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16712130793) (lf 79169132593168)) (node (node (lf 1026913085091496068) (lf 1117005965339246656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1990867) (lf 801734199408476202) (lf 1990867) (lf 1990867)) (lf 3424567) (lf 819738699360550936))) (node (node (node (lf 11208302727) (lf 1117015860944044060) (lf 11208302727) (lf 11208302727)) (node (lf 26941055115281) (lf 747685508200841224) (lf 26941055115281) (lf 26941055115281)) (lf 1826975) (lf 10939121692)) (node (node (lf 10035389090457605750796) (lf 9371765736944066543656) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35738356211743) (lf 936825695555420172) (lf 35738356211743) (lf 35738356211743)) (lf 7449960491) (lf 136352529055808)) (node (node (lf 972861642219094152) (lf 139646432968750) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14027415749) (lf 1044931881311469616) (lf 14027415749) (lf 14027415749)) (lf 3514795) (lf 9150593946049359642640)) (node (node (lf 57727112241189) (lf 9371954909019137376334) (lf 57727112241189) (lf 57727112241189)) (node (lf 581655) (lf 936846584397103154) (lf 581655) (lf 581655)) (lf 3424585) (lf 9150593950447406153752))) (node (node (node (lf 79791760605869320014209028) (lf 954849988058660894) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1387139475112869908) (lf 7674701293364533772296) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1990887) (lf 954852741804097566)) (node (node (lf 97317584773257) (lf 123151745138732) (lf 97317584773257) (lf 97317584773257)) (node (lf 4362543153) (lf 87970863218708) (lf 4362543153) (lf 4362543153)) (lf 16040927441) (lf 9371630615761105649680)) (node (node (lf 10551960965571011592206) (lf 123151745286196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 131405532684431) (lf 7674611236765148987428) (lf 131405532684431) (lf 131405532684431)) (lf 3473689) (lf 711652308303462424)) (node (node (lf 128104447385737) (lf 116007872856076) (lf 128104447385737) (lf 128104447385737)) (lf 9076798002143725928598) (lf 3318163) (lf 92363272028188)))) (node (node (node (node (lf 1335443) (lf 139646432821276) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1004399484933111844) (lf 26941055082509) (lf 26941055082509)) (lf 14564270233) (lf 3449251)) (node (node (lf 11476787339) (lf 1144001175226941470) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 6493992581253686394892) (lf 66524279136309) (lf 66524279136309)) (lf 7449927719) (lf 123158389325868)) (node (node (lf 954846693886673028) (lf 136347495432236) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13490512007) (lf 81371108671508) (lf 13490512007) (lf 13490512007)) (lf 16712130803) (lf 79168327221264)) (node (node (lf 352291) (lf 9150512902146787754038) (lf 352291) (lf 352291)) (node (lf 1712329) (lf 765703199876530214) (lf 1712329) (lf 1712329)) (lf 3326247) (lf 1143997876691894296))) (node (node (node (lf 10000375941) (lf 136347495432220) (lf 10000375941) (lf 10000375941)) (node (lf 61027123585063) (lf 122607358541872) (lf 61027123585063) (lf 61027123585063)) (lf 1663131) (lf 1144021517400522768)) (node (node (lf 87420906365063) (lf 1144006672784916520) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524279021593) (lf 8781415867995595816972) (lf 66524279021593) (lf 66524279021593)) (lf 16712016103) (lf 139651063988276)) (node (node (lf 1253401) (lf 4295393326) (lf 1253401) (lf 1253401)) (node (lf 8560262142083443769540) (lf 801732003874881574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 115457101795695841518534718) (lf 8264961079325340647440)) (node (node (lf 88859811084653856798556166) (lf 1144030862041055296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762089264516544363790356) (lf 93465736577066) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3375425) (lf 954846689523925016))) (node (node (node (lf 11208417415) (lf 756691603112132638) (lf 11208417415) (lf 11208417415)) (node (lf 11879645328) (lf 1044923083607834632) (lf 11879645328) (lf 11879645328)) (lf 123709958062288) (lf 10939269148)) (node (node (lf 88520417992845) (lf 1144006672785080360) (lf 88520417992845) (lf 88520417992845)) (node (lf 69823350956063) (lf 738678309348737038) (lf 69823350956063) (lf 69823350956063)) (lf 130857655943338) (lf 1008922875703066708)) (node (node (lf 2080612379) (lf 1144030862041055278) (lf 2080612379) (lf 2080612379)) (node (lf 13960298692) (lf 104464342564920) (lf 13960298692) (lf 13960298692)) (lf 3293449) (lf 83565836730392)) (node (node (lf 57727112241161) (lf 9372062998708729348180) (lf 57727112241161) (lf 57727112241161)) (node (lf 1827033) (lf 127550597431352) (lf 1827033) (lf 1827033)) (lf 3408207) (lf 86864505847836))) (node (node (node (lf 92919001325701) (lf 86865713987614) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339772796967) (lf 8781587002582412951560) (lf 31339772796967) (lf 31339772796967)) (lf 1925283) (lf 1144003926154002462)) (node (node (lf 7674638256168252850312) (lf 109955995041836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1630403) (lf 7674584206371291693076) (lf 1630403) (lf 1630403)) (lf 15973810352) (lf 79169132396560)) (node (node (lf 86441664369572064459407374) (lf 1144024264971190324) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8781650092566125265038) (lf 6567833613938326896676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3391773) (lf 9371657641756916432920)) (node (node (lf 1044931881915957384) (lf 116009215361044) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8120901717) (lf 3473761) (lf 3087368220))))) (node (node (node (node (node (lf 1106053) (lf 113254932512796) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 116009483894820) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 8120901705) (lf 3211625)) (node (node (lf 7379382255801213173892) (lf 1116979577059967006) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617327796375) (lf 7010429357724455305228) (lf 100617327796375) (lf 100617327796375)) (lf 7047258149) (lf 10939170860)) (node (node (lf 12013707411) (lf 139646432870444) (lf 12013707411) (lf 12013707411)) (node (lf 11953940565910645915652) (lf 6567806583544469602324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2040051) (lf 1143993478645252112)) (node (node (lf 8191210140077751713934) (lf 1144030862041055284) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 53331750363153) (lf 801730900873592868) (lf 53331750363153) (lf 53331750363153)) (lf 3408159) (lf 9150341748868272947224))) (node (node (node (lf 1409359877) (lf 136347495333916) (lf 1409359877) (lf 1409359877)) (node (lf 34637904994347) (lf 950356289538883622) (lf 34637904994347) (lf 34637904994347)) (lf 1007709) (lf 3416479)) (node (node (lf 9887580933094851559428) (lf 9150593953745941037086) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524279136297) (lf 8560027917512914272268) (lf 66524279136297) (lf 66524279136297)) (lf 16040911047) (lf 10939269166)) (node (node (lf 3691192343) (lf 1144024264971190316) (lf 3691192343) (lf 3691192343)) (node (lf 57729259987013) (lf 792723705108496420) (lf 57729259987013) (lf 57729259987013)) (lf 17114783975) (lf 1008885487811002384)) (node (node (lf 1351717) (lf 9371954895824997842998) (lf 1351717) (lf 1351717)) (node (lf 15101206729) (lf 91266713321510) (lf 15101206729) (lf 15101206729)) (lf 3440943) (lf 819738698689445912))) (node (node (node (lf 13221798021) (lf 954876376337989660) (lf 13221798021) (lf 13221798021)) (node (lf 26941189365801) (lf 14966161464) (lf 26941189365801) (lf 26941189365801)) (lf 794719) (lf 1008895936929988632)) (node (node (lf 927828394321764490) (lf 954855485616848936) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1466539) (lf 8560081960708442816524) (lf 1466539) (lf 1466539)) (lf 16712016073) (lf 1116992774085738550)) (node (node (lf 84628054252196339615170568) (lf 100059853537326) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8560262142083443753096) (lf 801734202898137130) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8523817057) (lf 954842291477413904)) (node (node (lf 1035927981128999074) (lf 9150539933640156676168) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14295802005) (lf 801737497943359536) (lf 14295802005) (lf 14295802005)) (lf 3547567) (lf 8265042148516679974936))) (node (node (node (lf 40134926016521) (lf 86865713922078) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388627) (lf 765686707202113544) (lf 12282388627) (lf 12282388627)) (lf 843877) (lf 139648916504604)) (node (node (lf 97317584773263) (lf 9372062974519473537064) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819292319) (lf 765690005736996878) (lf 12819292319) (lf 12819292319)) (lf 13503516619794991923246) (lf 1144037461594194016)) (node (node (lf 1269899) (lf 954863182198259764) (lf 1269899) (lf 1269899)) (node (lf 61028331806735) (lf 127554087125096) (lf 61028331806735) (lf 61028331806735)) (lf 3408145) (lf 927825091356753944)) (node (node (lf 57728185999369) (lf 122606285062156) (lf 57728185999369) (lf 57728185999369)) (lf 2023635) (lf 3375445) (lf 927828389891653660)))) (node (node (node (node (lf 1597573) (lf 139646432804892) (lf 1597573) (lf 1597573)) (node (lf 128654337392778) (lf 116010289201200) (lf 128654337392778) (lf 128654337392778)) (lf 14564368585) (lf 3285391)) (node (node (lf 1006739467) (lf 8264961087021922041886) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220161174) (lf 765699906978791436) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15638241477) (lf 10939269164)) (node (node (lf 29139004497941) (lf 1008906378532012076) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111478853765) (lf 792714902036152340) (lf 117111478853765) (lf 117111478853765)) (lf 1876181) (lf 8264852992934283558928)) (node (node (lf 123705863905425) (lf 954863182198341686) (lf 123705863905425) (lf 123705863905425)) (node (lf 14027448465) (lf 1044925280483213348) (lf 14027448465) (lf 14027448465)) (lf 3522847) (lf 819738698689380376))) (node (node (node (lf 2483200005) (lf 1008906378532012060) (lf 2483200005) (lf 2483200005)) (node (lf 34637904994319) (lf 950357389721616432) (lf 34637904994319) (lf 34637904994319)) (lf 1007691) (lf 89619861864464)) (node (node (lf 1171471) (lf 92362466754600) (lf 1171471) (lf 1171471)) (node (lf 66524816023605) (lf 6494019602851450667020) (lf 66524816023605) (lf 66524816023605)) (lf 9076870068535266164902) (lf 100066497314868)) (node (node (lf 10268893319) (lf 1144027563506122796) (lf 10268893319) (lf 10268893319)) (node (lf 44535120437257) (lf 882795697656070180) (lf 44535120437257) (lf 44535120437257)) (lf 2039929) (lf 1008885487811018768)) (node (node (lf 88255274414891845003001860) (lf 1117002666804314176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 696403) (lf 792727000153718826) (lf 696403) (lf 696403)) (lf 3506485) (lf 1008889885857579032))) (node (node (node (lf 2617319431) (lf 1008922871206674460) (lf 2617319431) (lf 2617319431)) (node (lf 26941189333009) (lf 7674485120582419595272) (lf 26941189333009) (lf 26941189333009)) (lf 1843423) (lf 89620801110044)) (node (node (lf 9346855575561) (lf 819747495453573160) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465551409306) (lf 1044912086343680012) (lf 104465551409306) (lf 104465551409306)) (lf 9150634525732254580904) (lf 116561319460928)) (node (node (lf 720660063086346376) (lf 116553870213166) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663115) (lf 1044928582776586282) (lf 1663115) (lf 1663115)) (lf 3162371) (lf 8265096187314162008080)) (node (node (lf 1384489) (lf 9372062992111659581512) (lf 1384489) (lf 1384489)) (node (lf 974937) (lf 855780693471903792) (lf 974937) (lf 974937)) (lf 3293509) (lf 8265096191712208519192))) (node (node (node (lf 79791760605864921497911300) (lf 1008893184392396830) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 7674638242969750470664) (lf 29140480991253) (lf 29140480991253)) (lf 1925349) (lf 89620801388574)) (node (node (lf 97317584773261) (lf 109955994992684) (lf 97317584773261) (lf 97317584773261)) (node (lf 139650796011678) (lf 801728704534691860) (lf 139650796011678) (lf 139650796011678)) (lf 16040911055) (lf 684626311150501904)) (node (node (lf 1279072873654468620) (lf 109955995140148) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100949364644900102929432590) (lf 6567806592340562624548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3375385) (lf 711652306961285144)) (node (node (lf 128104984289447) (lf 950356287794053132) (lf 128104984289447) (lf 128104984289447)) (lf 2023623) (lf 3539285) (lf 1144001175226662940)))) (node (node (node (node (lf 1204363) (lf 116553870065692) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 14966587500) (lf 24741897609229) (lf 24741897609229)) (lf 16711950553) (lf 3375481)) (node (node (lf 10403029131) (lf 954849988058808350) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558581) (lf 1044923083876270092) (lf 35737953558581) (lf 35737953558581)) (lf 15369543845) (lf 116559171977260)) (node (node (lf 117108257235091) (lf 113254932676652) (lf 117108257235091) (lf 117108257235091)) (node (lf 5302198343) (lf 801722104780570644) (lf 5302198343) (lf 5302198343)) (lf 8523817079) (lf 8264898028930557345808)) (node (node (lf 123156108083344) (lf 7600959378354602573878) (lf 123156108083344) (lf 123156108083344)) (node (lf 123709085573265) (lf 936838889694953508) (lf 123709085573265) (lf 123709085573265)) (lf 3309861) (lf 954846689523761176))) (node (node (node (lf 10000343173) (lf 113254932676636) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585067) (lf 950363986791481392) (lf 61027123585067) (lf 61027123585067)) (lf 1826971) (lf 1008895936393117712)) (node (node (lf 43433863667727) (lf 954855485616783400) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953443865) (lf 7674611223571009454092) (lf 35737953443865) (lf 35737953443865)) (lf 108807751456828358694338600) (lf 123156241842228)) (node (node (lf 10671546503) (lf 1117015860944044076) (lf 10671546503) (lf 10671546503)) (node (lf 99135754527527676485877768) (lf 1071946882005975076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905708339416) (lf 1116971880478572560)) (node (node (lf 125355399856260) (lf 1144027563506122816) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728659) (lf 855777391849963562) (lf 1728659) (lf 1728659)) (lf 3211577) (lf 8264961083723387158552))) (node (node (node (lf 13355786375) (lf 1144037459110920220) (lf 13355786375) (lf 13355786375)) (node (lf 35737416605713) (lf 765699906710355976) (lf 35737416605713) (lf 35737416605713)) (lf 1843297) (lf 10939170844)) (node (node (lf 10035389090457605750792) (lf 954855485616947240) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 69823350956087) (lf 1044912086612508684) (lf 69823350956087) (lf 69823350956087)) (lf 16040943819) (lf 139648916504640)) (node (node (lf 972865490711134344) (lf 1144027563506122798) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14027415693) (lf 96767761547312) (lf 14027415693) (lf 14027415693)) (lf 3547567) (lf 9371954874934276915216)) (node (node (lf 26940786663433) (lf 9372062995410194464846) (lf 26940786663433) (lf 26940786663433)) (node (lf 974871) (lf 97863783088178) (lf 974871) (lf 974871)) (lf 3457353) (lf 9371954879332323426328))) (node (node (node (lf 84122371432583) (lf 1008893184392413214) (lf 84122371432583) (lf 84122371432583)) (node (lf 1387137825643986964) (lf 7674728314962298044424) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1892547) (lf 1008895937332641822)) (node (node (lf 114910844559497) (lf 136347495284780) (lf 114910844559497) (lf 114910844559497)) (node (lf 1441187619047669808) (lf 6272631656766815633428) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040927409) (lf 711647907975233552)) (node (node (lf 10551960982613777399830) (lf 136347495432244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8781650092566125297862) (lf 8560054952304818077732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3490073) (lf 7822131139562495524888)) (node (node (lf 128104984289417) (lf 122604942622732) (lf 128104984289417) (lf 128104984289417)) (lf 1777753) (lf 3375457) (lf 1008898681950502940)))) (node (node (node (node (lf 1597587) (lf 100059182432284) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 116009483042852) (lf 59926672416805) (lf 59926672416805)) (lf 16711884953) (lf 3506553)) (node (node (lf 13624500363) (lf 8265042151815214858270) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 6567779557548658819084) (lf 35737953558569) (lf 35737953558569)) (lf 16040927463) (lf 136350381572140)) (node (node (lf 116558434312338) (lf 139646432968748) (lf 116558434312338) (lf 116558434312338)) (node (lf 15503843527) (lf 7674701299961603538964) (lf 15503843527) (lf 15503843527)) (lf 17114800375) (lf 819734300642869264)) (node (node (lf 1351843) (lf 8265096208204882935862) (lf 1351843) (lf 1351843)) (node (lf 14027399313) (lf 792724797640802342) (lf 14027399313) (lf 14027399313)) (lf 3162411) (lf 83566373748760))) (node (node (node (lf 11074117765) (lf 139646432968732) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1071972721602969648) (lf 61026049777679) (lf 61026049777679)) (lf 122059885199514) (lf 89620398571544)) (node (node (lf 113809185431687) (lf 92363272077352) (lf 113809185431687) (lf 113809185431687)) (node (lf 94300641436780481776779288) (lf 6567833600744187363340) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 15638257865) (lf 100066497396790)) (node (node (lf 31337759285257) (lf 116553870114862) (lf 31337759285257) (lf 31337759285257)) (node (lf 7969930299079227113608) (lf 91270202982438) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140204243271902) (lf 9150404794865009737744)) (node (node (lf 88859811120682653817520134) (lf 1117015860944044096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12544200349672429731860) (lf 855777394937020458) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3408193) (lf 1008889885857677336))) (node (node (node (lf 7305658333200028598407) (lf 8264898036627138740254) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 87970057912328) (lf 1466419) (lf 1466419)) (lf 1013431976446263456) (lf 113260637044764)) (node (node (lf 97316511015053) (lf 8265096200508301541416) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307647519) (lf 747685508603494414) (lf 34638307647519) (lf 34638307647519)) (lf 200118431989860) (lf 1008922877850550356)) (node (node (lf 10671579283) (lf 1117015860944044078) (lf 10671579283) (lf 10671579283)) (node (lf 114362766885004) (lf 114359947362360) (lf 114362766885004) (lf 114362766885004)) (lf 3326217) (lf 83565970948120)) (node (node (lf 31339370061861) (lf 9372063005305799114848) (lf 31339370061861) (lf 31339370061861)) (lf 1777863) (lf 3440975) (lf 86864908501020))) (node (node (node (lf 92919001391241) (lf 900806791724957726) (lf 92919001391241) (lf 92919001391241)) (node (lf 65425170178103) (lf 720657313635139596) (lf 65425170178103) (lf 65425170178103)) (lf 1990851) (lf 1144021518340046878)) (node (node (lf 7674638256168252833928) (lf 113254932578348) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1663171) (lf 738671709997269012) (lf 1663171) (lf 1663171)) (lf 15973613744) (lf 900799095143366672)) (node (node (lf 105014166282383) (lf 1117005965339246644) (lf 105014166282383) (lf 105014166282383)) (node (lf 1712209) (lf 792723698129174564) (lf 1712209) (lf 1712209)) (lf 3440925) (lf 756688303235072024)) (node (node (lf 1044931881915941000) (lf 122606285127700) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5973385241) (lf 3490145) (lf 3490021404))))))
set_option maxRecDepth 524288 in
private def p19910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45c0104c778a12120263ac115051b1114431428b85160fcc1464c73888a0444638c12514c929d62948c3e94d304c42098152917704541df471388aa29d21cdc713073622ec2a48a68917322cc1cd88bb0a9a22e2637c08117f931b62278c64917b12e430c48b780f601dc01048b58c5616ca458c41908c117c631585f107b122b6292852709010e9e22783a7082a11722e2c5c70b89216e30985e08fe30e941b0477f80ca0522389c8bd0fe222c44598c6d116e216c458839b117622cc151854d1172105420c818d116a022c3bf871304ba22b40328a6a98db0e6c45d88b30a9a22e4630c44f189922f63f888b118c2216c45e88b3116f0fdc094839b11760a8c5f585850c5615bc2a688b9083210343bf88b718d704440a24c63889e118245ec8bd1165317e278831906960dda45ec39b1176318c45e84530a9a317a631c39b0a9222ea630c7f1073622ec4588c6318c222e420c840d0efe22dc09382a918d31114633c11114c931961d6846298c7115462f8c61873622ec2a688b298bf118445c4c5d88aa0bac5f44c5b876a10fa62cc09700410df61cc837c836712440d94c5788020e1c22d458f8b8e163a22fc3a308bd315630e85b498a717ec628c61d0ae5313e290851d090131361d0845c987330e42c24c4b8c0217fa624c16d188f16642b8459182ba04942c88176811b2fcc0a2408b8116001c04648ad84a222b2622c4b10a6d30f628f84530a0e142c61e4c438222218e1d788629883147c61fc4530a8130f629f84ed89d213b42404c3b883e054a61cc62b0bed16de20f85b682c3058405d818098530ab46144a6587fe0ebc5324c37949e0efa61ac5ff185718042e14c29875e0ffc0928113028a15bc2b8862b0c4e16142f4817708520efa604c41b098e14da314c62b0c5129f6263850294f3033c0b54a7585ce04e45f4439b8736143445b4a69917a278e17481ac93c30c641a248af8bd2189c2e945eb8c3a17aa1cdc9e1117a1fc445989e310b6115445989e1117a1fc41cd88b105ae29a21cdc7f113c222f445989e310b60b9c09c8be90fe2278445e89e310b60e6c45749e385ba278a1cdc115088a0ebc2a588b9082e11740c5818d0efe1c4c15683ff077e17a43138571029601941cd88b494d3278c42d8a690a9622e2534c417088a0ebc23088af0316045414b877f07fe049c532c3bf028a293e2f486270ae1278e2258445075e0574457811502da15f42bf86270c3a161c2f5817707a20efa4f0c7f1088a114c28f88b30a820bac174885b1162164c08a88ae90c70efc2f5861d0afe05b22dbc13102a5167e283850b09011666313857c8b2b161431585bc8b2705745f5859182da13562c2862b0af512ae0968be8890f101422d428786120f2211ec2bb08160522104c06f0b32188c2ac41df895a12ac1fa41ad8a5215020d5c1a305963024107403381be02b2001cc2b058229d40018a6f044e000c5378c2114c6084453881df033200cc0d581ad0b22188c2cf8c2914f506ae61081ab14c5000e16080031842298c1638a69043229ea02dc41f02a9000e0018a7514e206946108a63058e29a417888b303a607945328a79180e293c11a88ec800729d40d28c2114c606640e782c714d2016c532823d0006188c2c88033035a06ae2458a7a80b7073c0f78c2114c629e424382c714d229d4538819913c2278c0d5827b04ce0a1c14482f111f623b41388235046e29445278a7d0066016c0d685930c4a16dc29882bf027a047a0d5ca7514e206946108a630332218c0e684a914fa135411b820911da23ac2d082970c2a16540d5486394ea278c02c805d149e08d447688eb05aa218c1648186980f12940f78c2c94ef0f84603430785f20c1a1acc359087d173e2fa85ce88d3041c18ec03d0235081e18e8020806730845318023006600bc53b8a51078e041c09040038b3e1664104820708d2000c0de4c33808a0f1c09046098c2a18220b3c16702ca00822a7c54f000930c630a860c97c7067c5f145578aae15e2617c19f007e06c2616c05903910f160cf81b286eb188c2cc405b878a0f1c1fa834105fa016c1ba84a7064530ae1638a689853134c10441b7833e125428281b7001609a2613c1e91827067c24a81b2847b08c4534823d0476304a612c495183f067c60f4c23833e06da610c495033e06dc01f804706c9307e01f81b6983b010c60ac19f1829306e1f1829298330d3c1b045618ac218542e64c178c2a165260ac495036d304e5278a7d013a13641074c11833a014411981bc981f18ac2c240c987b2162430e85f2818f031c00880c8981b14142884c0b809e126c0de4c09813e10fa603c44f0a7d301630985d69807113c600c41708c10e2e227838b06960de21a3c09901590d061a383df0681135e26b843e97ff10740aa4bfd883a055a25dc5f90973189c2f444678976119c25c4bfb8afa189c2fc45e3855e0bda2aac5550bc52fe6228831906960e241bc4bf786960d725fac44d0816049415d817b02922fce2c2862b0add2fc620f815682b3136c21f414f82b20f8c0a74bef8266057c0c34bed85a609445e44beb889a05742104be982c6060a210c2d517c90f2e1d783cb08420efa5f3cbe917ce264c14d897697d31f043dc82970f612f9e15682a112d52f960948176812f025c04d843e97c7010c0db4be1820e09a25efc1990359) (ReplayFast.packedGroup 6 0x18e031814b889e022e20b8c4c80c7052c1cd806305720aac4824063846e022c0a582e9031a15dc12e8063089e1ca40d685b280c70e6c12c80628b6715243954577873617fc12e8bc900c61c7c169871a85d3113c5f483e308c1022e1cd814b046e0b4417582e705d206342ff825d05ee16f431585b30aee018e1d3839b011629ac03180670f2515e601a80ac8aef1bbc394871f0e361cac28b812707a50ba6227839b08c60eb42ff825d16a5052e227839b05d22474600818b0f22052c15888fa8297113c174891d1802062c3c8839b031a1c8403185768283052c1e881408aef143447d8919021e0ebc22283ff0a0330dc0a542e982c6113c1cd82370f22102c15e82e90a02247c2a08543035a0f841f983e709c6242422e8187087e049c1bf8373015e0d2464089170af211241b685c70bc9140611b879111f6043c15e840b0a02187c1d38601122a15dc034814a8b5b12cc1d389148a03145c1d38915095712cc29943d385c22fca174c2370f220af420582d105d60b9c48f890911da145c09381bb190508de227818b1161000e001886f046e219c1748c4109550ba6001886f046e219c1e982e90957152c43943d38cd619a461e82ee846f325c4334003800608dc1e989030956310425344ab85d6129e2a5890687a7000c0b1845507360aac28083d30f3216b46208939095631f438981390a46065c06080e701c623d4495824d05b613945368a3717a201a4253841b124512ae1cd87990b5a310449c890f05ae12aa2d6c2d105d60b9c49c890f095723d428d8127037627ec14288b50b790f4e280800302c6115409683d30956061c0c485ac884f10cc213816c94df045428689308b5b0e6c20f812d0d360aac22a85ad0a462fb41494a39873a0d922d6c90f0d36321c5d043d38a020e6c00182ab05d60b9c49c890f11ea146c4fd85bd0b7e18ac31385b30bd22b941e883d30a1a2e6c49845018736000c0b184550b5a0b9c63e87130272148c6208bd3032e03a406080e701c6152c3ce88f9125e093453e8a3914de01a4493841b098e129c2804a7d870229f44934bd385ce148c09c8c7d051e0a4c0d28bd297db0e6c12e85ff185a28cc0ef4bd3883e14dc25e8c2c8b5b000c1cd85ad0556152c5f68c4117a52fb615582eb17a71e7448988f9080a043c09389fb1677051451fcc510b8117fe12c824d0e3516b6096844307360aac0b184550a9616b462084ab030e323c0c486a31226321c64845ad8a96111c0b1839b05a20bac4898c8f11f20bdc0dd85bd0b8618ac30085b30bfe16b40c4872b04ba315c49384c7147e116c1e883cf050928fe1bf85028b5b0e6c48988f903761a8c20f812d167508de11b845500060b9c2d68a3f126d2e8e1d783fd1737045422283be850f0ec41434a3f8a9206b449c45ad85ce11542a6854b035a24ea11bc003073608dc2d682ab147e243c49b87990816043c09381450ae618742e089fb11e92b961688285037623d251fc2ab0a9a24443cd8405021e049c0a285730c3a1704514c8f713f7093416982f6846f000c11b85ad920a15344814237800611541cd82ab046e243c49b85ad0956062439388f504ba2fb22d6c2eb04e7152449c423788aa08dc25581890a9a2444394825d17da23da11bc2eb0a9a07862a5893a8007115448d800305d606b447d839b05d6310448e82b30806110c223868f0d22115448481e10f22043c0938c810ae215cc313861d0a8615042be85fb09d213c44568171090e245c051837f07022454185836483c30bac0b18455025a12ac0c481870e422424347839b11da09740dd824f190e2e7a001c91b088623ec347869102c60e6c48f89fb05ce31f43898139046e1e440cb810f018202ec05e80e701d203740718547123a148c64682cf04ce0084476891f122e139447d816308aa09cc00181e100d22f4c51c89150836129a139c381122a0c341b241e184be0ac42238487000617e40f086270b5a09ca11bc71302720b9c63e84550312151c48e841f0a460a3c14982c70e421a3c1cd88ed04ba30b412781df095228dc5148237147d27ee48f891b11f60e6c484829913f62b94645879095cb1154255818902c604b457281868977110c223850d12320ebc1fc8c9b0976116a572c9090d1e321c64449fb91f60e6c4848299123e146c0b182d1058623b40dd89fb190a1e424fdcc931932247420f812d0736242447681bb11f61a3c22a8c9d02fe062412e8c9f15ca071c0ef89fb147e08e45144ae597362b9411c8ba2993f0e6c48488ed03760a643478b9f0952071a64ec41f025a0e6c48488ed03761a3c59dc45503022cec12e80e502ad324e096839b121223b40dd88fb05321a3c22a824f0e4206240c080bd1925129e1fa84a709ae13ca64dc50d1176246264cc547123d325e2a6887097430e6c3938259174223d264ac1bb173d324e0e28b3e9923247c1cd88f9174309741698ba0991f093447c4ba183762e82635c3ff18d53226390839b11da09741708c88991b027409c85230d1e083c2398c2d0525322e476851b05c206ec6424c898376093c5d04b3b88aa060459d8c8780b20712642c127080a320e14285b30c5615bc640c14518ff043c47d4bf383760a122d4c6130b5122e65f98176916704440b642ed8a520bb42a0439b916622e4227839a98fb115409c8163030d31ee1a5843e98f3)) (q (ReplayFast.packedGroup 6 0x17d62268c2886fb11441be45f3888e315a2e3c489060d14f60ee8c0a82f311340bc41bd833606f2105c19d04150c1617c830486070be418143c1875e0f021b5c44906d50efe1d783be87770ebc1dd417d889a05f20bac44d02e905ee226817a86e3112c29e436f88920dc21b6c44906dd0da62248368835f11241b64199833206ba2d8c5c70b61156e30a855a8b9718942e5456b8c2615aa1ecc61d07b1174630e861a8b4b18ac2d245bb8b7618422dcc5bb0ba115962fa85648abb17d42ae45538c1e16e22a7c6230a9d11ae302846a87b317cc1ec40058aa600120dfc19b037d23fe0948177889a05da47ec40508b7111c22d4421889a108222fc44f08bd0bb620f82ec88c3114c23048f3834230b245ec49518190c4e17d831282170edc08541b5833e06d20d8c19f0361072e0d081ca839b06840e64463889e118a22ec44f08b907260d081c8838f06840e341c5834207121e4c3b107910de6228837888cb113c232432385fa0c8a107c1a3041d0dee228837a86ef11441bb453f88a614fa2a1c4530a8522ee6108a6284d3069413448b9834a2f82459c13117e1060622a8180830711540c1418588aa06122a2c4530a8922c61738c7c90c70684603478d88aa2fba0c3c455030d0e4e18c839306891a5e1a583608d1b0584010466b824e0a12313c50f0a1213b22f4c15302ae045c45b416188aa05822ebc2e702720a3a152c2a5024e29922eac51f0a6d173661885cc8b6b04c40aa458d917a14ca2c2c12d18b9160e226812502ed06ce0cf81b28afb18742ea454185ee28fc0a444bb8b1a30ac17b42738b8e160a0f0c27303c224da139c54d04e5129e14f89fa877b15fc628814085db148c29b423d889e063463240f181e20d720ebc45505d9022e055802080cf0ebc1de4003800605cc033844f0976175c1cd857d0976000c033844f02e60e9c2d683e107ee103434681d70d2e022c16882d90a8208f4474408b8cd6022c3c6890711fa23a429f806909e22fd405b88fe8117057422685e30b7a16fc31586270b0a17a40bb808b024a1e5a0ebc24d0d2e23a40eb82d10a8208f63ce8935024a043c2228a6483af1a5c335815d089a075c25389e30f3a30a449a41d782ba113421081290a3216142c4862b0c3a15bc2f385b501160a143cb81d704791a36033800302e612ec34685ac8cd719ac48245ad889e16b42304699875a064234bc2b9056e1e6a346c067081a12ec001857d0d1a1524482468d85ba1524335c44d0f3624cc08784450b21176e2cc85be8afb019c227800302e60e6c25d857d123a175e60084170b5b06441d6845c8afb1e440ae81730816176c2b885750c4e184c2be85d70f22102c2d6866b081a2464345c445116519ae3c8844f08c211740c8837f07520e5c48a891700d2187e18b8336897715dc033408b888a022a253c44d12161e3c03482b7024a22e40a44067800612ec03384a7120605742268a6f0a1a187c49883d1088a05b42c9857d121e189c255858712720b740bb461f8a1a0a3449844a780ce129c1fc80030976187c28689008c3f152c30f84ab0a1a24d22f0c50d11e5129e0338003097619ac25585e1094d1a2629b84a307e91786221815d0a9614342f089348cd7187c34386890a9630f4483461f8886152c286861f0b26045449a86698d321a5c61e461f8d161a3461e89128c0304540b644bb91f6000c25d80668bff0b9447644bb92360574221850d0976246422c85e1822a218a033c39b0006057403385e1126e0ae422685491272114c4f188f5121e0b640dd84210a3204a42f6c58918aa0a122a8c0050bea15422f0c5e10006019c0ae844d073617b449d845313c6244414f84210b0a18ac2de8a288bdb152c03345e18a9a019a243c1250289019e00181731236019c0c98487032915ce22682e317c912ae22989e2890f247464c839b00062474201844302ba113422989e30ae624242c285890b160a9c28c81290c56187430986170bee17cc2f0845b06fe121c48a8081083a14cc258834507de0c5418c853f07b2245c271842b11da02dc1b84487880612aa033c91b123a121c001839b0bda1c84201844302ba019c48a8c99089a278c48484cf0b0a18ac2fb845b06fe0e1462f891680cf100c22684b300ce315c1c385f70bf618ac30e85850baa0cdc1ea8175016223b2243c4871235176e09282bd1901121e48e80030bda100c0ae839b090e1e4409282bd190215bc31585850a8e247c2b9c9e31212133e2b388ec890f121c48e8403000605742678081029d133e040841d0756110c3478691021a218c48c8309022e04641b2833f0152081a243c91d000617b41cd8915090e1e441d284ce890f100c221815d089a049415e8c810ade15cc315861d0b0a17ec0bb848705a2151c1c0891f122e13c42a144cf923a17b41cd84cf054e151c2ed89088bdb114c64c44cf96be24543488381122e0d2c1b0835d0156124c26780df01da0c4c1bc8413078e018a267c50309fe13bc26745db93c6247a2b3c44d05be2f92045c3af1175018e1f881508007000c227808b00c514062cc856680c7000c031844f0aee14040c883a108c51406001806310e215dc3b7886707360ae428045b38c0217b2280c40b089e0e9c1d6886908ba01a4206886d075e111408885008aef113c20c8c4c8adb171c2b642e998a215a20d6c62b0bb5) (ReplayFast.packedGroup 6 0xf8c1f88342817f0c8405f837897ff087c5b94bf7891a140a5f4c47b0a2128de0af8a36845b08b41b84621824e2fa2046c11107fe0574046461787fa101c3e245af824e04943f0458d87fa16341df44e1888a049c63343cb82ba160a0a4c40b00ca05221e0c4e102f90236094808d11fd0cae1df85af04e90c9e2208c70828f0ebc19385e70bde12e42f885570c32051c1958532865304940468582864f0ebc1e583c10652051c2b785570be21884193432986520cc42f886170a65128625184a107e92fbe22083be8f8f0fe41ff83fb0f8d2fb6093814497d3049444845b3850a08fc1b845af8b6616ba5f2c31907220d1256dc10f15b52f86180862497bf138c27e41239872246a08fc1230016047a53cc4a5039905d6092815d07fe044422288bb077e179c2f78c0f04e629e40ba40058b7200125e9c4d9041d1386270836c9737044c56dc29b0289247e04c820e923b02dc0ba4327864e14ca48dc44108b5242616f80b102f511ae23585cf0609219e26685368f2f219c3cb84051261219e1ff83f90f31133e28c829d0a65047608e8577099d1a4629f8c3f09c60b44348836c8ae705742b9480382ba05da191c32307e91a462f2858f02f11a3e60781788afb104c31387910a7d133e2be891b0d1e1a4440184430a1a24742a3891f15b60434313853f0a8614a448482eb10ce057448c84d5099d2b6e48d86910d1e04742be850d123a151c48f84130792124c313853f0a8622b416184dd869a137253ec04d000929ee04a80ac945305842f4491982ba05b248bc3a50a05245620f87210f230fcc0a9457d8afa246c48a891908820fe440187910bf2116c1bf8381122e0d2c312836111f70104476c49306251e4622083f909720efc08a88fa8e43107c315c4c90a6d18961c68bf68c2b30e422d46118a3e14fa2fec07f02ad15f648d89191006000c2be8611023a02140a7457d9006000c265811d010a246c48c857d0bfa184608684cb023a021420e844107f20e741a2834106320c0448b8067097217e422d838515ca1c822fec11d010a2ffa2bec41d07e204b41a283ab0329103e42d85fc861b04b40ab41438602019a08ec11d028605ae1d08462828705ac390891b061a24640a183870c22103c48a414391da2474401891b0f2210140b587210c5617ec2be8c510c4a28a448a8065028605041ea8614945305ac1868919050f103c1ce828706122e6a476c30d14f9188e629862a861b246c0b587210c460dfc1c38385122a245c5fc834b06c20d7404a830d015918460b587210c220dfc1c38385122a245c2658309067922ee51483be823b05ac08e83a1032d183661f853f05a2138c0bd81af09c3216c2c5411d82d623b45e9845d07be278c48c87910e420e9c48a80650c22073c401811109c2047413fc03b006a0d9208ec9190f22200c088816b0e42021c0098053023a0e2c56d827f122d138645d8a5114f6122c270860d182e2f7c011812297a711741ef83a7122a1c841c1891706960e2c1b08bd186ba025402080ac97430bac61f4b9b86ba0d941a78b5f807a02b25a9c35109d60dda4fdc163030d23b60b581968bff22b429f435f869e0d7a0a4c1270552052213fc0b511d904ee1a6843e826b04ec09a416b82d609fc1bf846304fe0dfc0b58447123a27ec0b5818d10ce17fc401416b8c22096c5a9891d123609fc1bf879116be24541c0891706962e84401816b06c2036c5cd416b888603fc07e80a3015e0304433812502ba05d42c3859918fe05aa5d0c27f12362d7c48a8381122e0d2c5a9891d06fe064c0608b9b86f613c464c4b5f8c22096c13f837f0996140a5a9c27f06fe184458fc4c915cb096c2814a6d881a318a532c105030109fe1d2827e94c7058c0c0427f84fe118c3c88a6514da298c48e4a6d94da29f6286891894db246c311ca6d0882188c3c8461d8c3a116a537c34b06ed29b63c88111100529ae218836a94cb09fc5af4a378266042a457c8af066909fe13f83a3146d15462a8846a8c2b14c419b427f900609fc48e8a37031a219c4fd85ff8f2204940ae840b088a044430a8c6b055224242ff85830c36161a2ffc2d10bfe29d448f4415882a117230ac15d0ade303c30a4a378f2209fc48e8a3714c70ad447d4a37946e24641d887911006246c31585f7035a064c53183d5024e242422a8163116210fc05780c106920dac48b4a638f22200c48d862b0bf6314413f891d0816320251bc7911006246c31585f9097209fc48e8ba311f528a6527814293f724644f1c40d08b924ae2078286892f011c24b8c22920313c429f462b888623f2312c79118fe200a13fc50d04fd184e1a5837884ff184c074827f10061e4448c8111088a0ffc1d1891b032623f42fd8c510286049c45889088c27184c401879112320444222862387fe23f430ec5f90c3712e41df461582ee23b416f82e5121212ac48f427f874a09fc309c91b088f105c22e427f80c2200c3c88919022211141ff83af0c22111c22b88fd032617dc2fc85fb0972314403383010c2624541948615015603744588909024e31ac2f8827f0a36247c175878d023a2c7a30ac8030f2204441ff844511fa17e425c806706020d92309c4cd06810cf618c833c8c23000c401460f806e00ec1e4405780ae0fd209ac135004117a620985e88b2311342c84605888a310a1e9c51b07a5))) (q (q (ReplayFast.packedGroup 6 0x33245f34d1f8a360a125f9c10f0b210a9e28c82a717e50de606083789a3b10b40be4d1b8b3634662e583049a2f00942418d1586620c12689c51f0e41136e26d820e9a2304441944d0f82221642686c1310a461962685c29705ed342626382ec87770e7426384fa86f306341bc410b82ca042a06dc3f90775020e1d5808280eb036c03a4cb5883a32d20a3c409028d30a61d88c2891770ffc45d460d85aa0b644a543cd85aa0b744d143c1987e0b44059838506320f441e6860d08620f02228c4f108a1341e200892494d70e145354d05873a0d82681c1130c393406290853699ff099c1474cfd876e0ed41344cfb85b20b744a24bef87f22fba66ac4eb08a129ae0d68c0f016605ec0bc83d514d529be092817a88a311441a5838d19aa29ba190c0850641330e66187a9053a1ed267cc2af05761eca25fc4c3097d0c8620e832102a912fe25f848086d3138c1b449ab8e860e144d54745870e0e043a24cf7876a1442085c2670215327e0928c9e877711041dd4c7b86960e341b04c5b84ae09641cd4c21876210962288c7a86230c441e4435786ae10fa207c58b181e216c2fb842506d50ce6228833918b50c6629f8c3f09c60b446108179085210c422d840f035d0c2e1c6834b0672114418c8b5318b60c2c3124c5b98b61202610c58b181e216c2fb8c20863f0c7c1be432782260c9a57ec38115f9050e25c814298b30fa40978c5885bf0b7c0ae88fe99eb04441df4cf38a1e32ce6598c3e857b0af43c282b30f510af615a82bd118933c646c854711b933be3c281a90f5133b6014848b033133ae15182bb0f6d32760228c9c8b77088c5ab459d8b761672674c2af05720aec3c04ce782520b540bd4049883a04640244295834a068414a4ce5874a13fa230c46107c230fa671c15d021e0ca2670c8290226214a66fc0430361337605f816699b720fc255882a97e704a416f8bf28bdb04a416f8567037617b2041c3ef07c2132c0414613871e184a07fc07f04b603fa66ccca3043608845d54cd7874a0d92307c34b071e0d82187c0a502dd0126187860f1802305c0244cd587ca10fa669c2bb06511a3e34785bc99a317142f74ccf8756140a666c3fd1997057463a4cc985460abc15d87a6998f183c0aa42fd872a278a103c2fd040d33161ca892e99870ad4154896494ef13c41ca8a7708b932ee294853e8413066c02782088a5b2304124839a88ff0b7416c896087eb0b6416a89488107020c1a241df89e232ea0e5c1df03950ba623b847f0a5a0fd20e2c1310525035e17480d680bb07140e3805d03bd33061f083e3051d32fe5b18af5027e297a58bc26b162d32f61ee843e99770e641bd4cb9981e242260dc3e1183532de15a814097d311bc5f44791816205e21fac2fd07660fd2085c12b0215196e1f087908cb306940d0829080c70f7c031407580a600d404440738cb61964010400180e6000403a45fd826217f265ac12f00f205421cbc5290a4a09a21bcc39708ca0f7c1f18379087a060256dc12715b532061728c808c3b110430e49098252242248cc443123132762498c9c96df00e45b746178816185a659c52509da150a1b4c381062e0da2658c16308aa10fa653c189025a055c0b088b680370fac21f400f801e006c05683a5194d0b36166843e995f32b45de821f175532b61088219179932ae1fd8c7499530dfc653c2fb05fe0d7236ac6d50a9a152c37646d58daa151c36c4ca585f60bfc1b14ca395822b4410a8ab297f711045fd891a836b07cc0da4123824605da650c115088a164a64fc2bb02890cf61c8833c993b0f1c189460587fe181264dc09d17a532664de89b9192f151c4dd4a3d800e00240654a2b938613944da453d943a28f410c8a2a8337066c29e4c9381de0652516c7d90a961f520dac491007e06d24fbc44f07da11541ee8c8902a527b651689ed043227da516c217044628b2648c9eb1432086c5124c8f946a088452340c781ce031a646c54b11c507d624881f5007206d2645c83b107a151c41f4c89832a03ac0aa4c8792a225542a38952990b12a40e34c8380b20712640c2dd05c6251a63fc0370111015602a81c898fb12940e44c71880226b2635c7f70a961fea0dec04f037d0146028823f093a06f248dc3f91235319e2a5885e98cb12a44794561883e14da053c02d060a15840534bd580de2e1e2dc855e88bf10640c7845e970b0c5c1c0836a96fb14141344afd95fa2c6c5c6826f17a92c56138826d16f92bf657e8b1504e22e1257ec26b04da2bf21bbc37704e209b45c34377972209bc5eb433989de0c7c1bb403b8672123c01d831298c701642a24c5f882601ec08c815098af003400c80ac8c3b0fe430e4c4d8ada180a091c3f90245310e04b8b5e97f72fec0b74c39974604542f785b104f130de14c8c3183762cfa5b7c1f103612a7e5b78a9f0432085c5654a9f970e086c54f4b6f976a2dbc1118ab0985730ac6188bc704222e1a618c21504322df2616c017024130ae5da8ba9043e2dba614c097180202b20b8c03d024105a60b4842902e130860d78425884a116a5f2c4cb17c910ae21583d8982f010c02383c88a8b073429384a90a890d0e1c68342981b189c27f4c0b873a140a0a2c40b0289301e10784d909fd300601e80410791188e04a80c487e3188c635434389e20d2c1bb83ef0a7d06160b181848643) (ReplayFast.packedGroup 6 0x3b4529802b009a22ec2dc855f00de079c595405980e20972018c09501be01640628c65071a13ea011c35b0436134c10a819d0052126c011803114a6077423283c31822080c11881bc8063008c014835b04362a2c0768b2b04362a2c01a849b03b611946088a7b15b9008e24d802906b6086c5458489004600ac0188a5315d603b40568a7b002e2b742ac81db04c901c6244835b043600a40e78071004600ac01881f103da126c60a8a8b14a62bac07680ad14f6005c56e82659822166c2e58303077204820f8c215182a2c9a038c35b0436085401481f106ea126c1ad821b00e207a46128a8c80e300a41ad821509a6086c1ba8265093607b40268093039e12240ce8a8b0ab20c1417c85c90b72153c2af810100e204f409f831d15d5099624c849b091207c40f6826515162b745918b3701be0164311837316620c945964265893607a4546826515bd07c65938c25152107b60f68a5503d2294a0f6c1ed03e22c8a232c4891a350dd60e784891a3212d2132c03f006506f60de86070b9622ea0dec04f09120be425b8693117611ac2e485b90a2a0dd42a7855f037a01c4037812704ca0aa406a828318aa15a21e1c331005615121adc02902062c920f1c6070b9606620dfc04f093607740df4199805622ea035c491183d012e01c81b0802303b401a8011015900a610f8219168a088c547802914ae03b401a8a0d141600be04b80ac805308641118a8f043e2d1424581a700c200a40258a150ab2078c0178aed007a06645a6832f00d60d06056834f06b9066601e80f3015a005c090811b0772104c18381570b9e04c42cb8b7d033209ac5a343258b9a137a035c0cd01be03cc5708b4d009a2f54596404b8432088c5478061005e2bb402083c7193a048408f812b17f900ce04a8032805f069c2ac813f04e2078c0868061029e1e0467685970aba173c017821904462a3c10f8b450916012c5a7848d03de2ce4027807100d60c9450a8b2d09f22d32192c32500820c4c1ad83c308ca2d341c387ae80970434030814f005e12c40258331066634d41ad8b4c8097018403880010f56012c02680cd15c229ec311804107120d0250acd35165d156659582191691040e6098c1d092a305460f81cf0046011c01c8a151a3a297c0f981e915262d4457a8b651a662d9c65f8b43033a024417c849b009e01c42ac83750a9e06f4081827b036e2d6a549c21b15da2d2c5a78b4916720cc468b813f009e29fe2dc855f00e128560e78a7f1a2a2a6454a8a4903e607a42448a97151a2a4c198804f027e2e1c0384a0b9416086450a4d3596ca08645a54a5f94be086c52b4d199a32181a699cb6706622d9268ecd1d0442086c5a24d1d96a2084c5ab4d1595222a6410a8a8e97e301fc5f84c8d831a1c4a473cc8d11cd219e20d852310cd31fe02c80c480af015c63f4c59832e065409689fa811b0b54150808c988b0c5c1c1836c970b0d245c24c058a9a2612517c54b0a922622513c54712ed09f65198a2f04fa289a475c24b11d52fb612482f696db04440334a65888a33d2266c4cd0689298e280816891f3303c401418382c604b40c4818291eb04b40c48a6291e3107c65348ef87f231d2475c0a501b123a603f81548f230b643c8434588360d120e8cb89174a07445e448bb890a345234ac30906b910ae2c5885b0b12113418b80b708560dba127c24f0d291ff60d281a3059d1e2e30d85dc8e3716e42af806c814f0cc40534057825e015a2f0c21b16d910b60958c58866f23d419b85770f150cde47a87fd066e10b447b84170aeb0e8c22e4337823a10b447b84170e36178409388eb0a46111c1bf83a711de019447482ad021e05042ba8c05188a0cda2f0c71b085a23dc1d388ef00ca17840888445117510b6205811d0a9223e41d388ef14ee23c42248317095623ac28c87fd11d2108e0938adb021e15bc2b885f10b3210b4211816c8ea70e844f1475181de037c0c0474f825a055c65380e514c907ce0f981b28c031114300458583121612305c41f10cd05fe2218592818f05fc06345538aa6182a01bc5b7116600dc09047478c661d1a386c2e317e518d609081548c671c343a786350c66152c2a68753187a1d42386cd330e1a2fb40b543d9889a177c2f283d90b1e3472699c14b0ea215243a98d3185d630fc1f08c609a5f04ec2404d2d85d631020bdc2d305ee16540bd4bed82e615dc0c848ff852e12ec47f446b85f211aa247c48f06252cb6197830492af2b74596823516491dfe1b3853b12ad168e4c689790a9a262a008c011001202222b2c0b90aca168a2ffc2dd0b2110561508bec82f702dc094817a875313c42ff433f87521052103c4090efd01e620e8207004201e419f40bd825e062405e818086bf020420e830912560e7c024833f022e081c054835e996b004c00b80c49937001c00981211969313662680d48a5b14b4126825311e9061e1758163187e150c1f98c9b030d2e1e5c383049a570edc1d8812098ef143c63b46938906126c19984b48a8b121468d819a8a3b2e8c08a85ef092709cc0b4408780a6021c1c8c00901890cde1e883d5066d04de2a28c63026e061a17dc3e107de1474290851f0d26131c19e839105f62d4c24984810d471a8c694c54b02391a560dd82428d270fbc34986951a4e0e345a94d278a42167a692c4f10c21348e00881c89a43)) (q (ReplayFast.packedGroup 6 0xc941ed83e10a7e13a419b80b7045221b43b781110356047c584430780520cfc22f8a77012616b430b83db07c214fc2718325065a0c1c18b843102ba0dbc436876f0bbe04442558c51082a2192196c8690f26040449043258f2a21ac0808928860f0c9418b8306864b17742f285990b1e05e4436868b0edd0c1e61f844f06de0d24162843e83e30bd4179802903e21c24183840d083218cc0fa86ee860f318401441f18052115c0f0c251066d057e014880d03c221c40af8c6083c300a453b892d074e249422b823d046e075c394879b12220cdc1c18127054201aa0afc02907c2103420c8c3f12661e6c168810081ab0a5c0bd4071829600a2037c2a109c100be0ae8604805307c40f0806f00521434038815f120e1cac49a81150c3a00bc1c2838701aa24ba0afcd2900dd003e0078ca480e301bc014815f00e234a4352415f80de00a4351407183c201c420f815f0607040c2cf415f869a057a17dc15d123213540bb415f80de34a4014806f03e2241c0f0850d126a0c0c08a8bef0bde09cc17d843f03e20784037807100522464439815f11e10bee014806f03e201c40f0841f076e329c17d4303822a2fbc2f7827308aa0bee48c887284cb02ac24741f180de00a4694880e83c300a40f0811c80df099448780290d3a1a6c038811d03c201bc49881f10e42349c481880b194221bc0b1827587d60f9c09d415982b20b3a132c02900e204740f082ed099207c20fbc1b90485019e5f0806683cb141445c41af9682079459141038a4212f429b40d585f63022038c029023a0784037879700e21e64498880b02222994481811f0bde0ab457885b109c2064c13a890f04be148c2eb4071823a00a42a5879d00de24d40f0880f00060444264861d06fe241c08f82ad15e22b940cb406f805214340f04031870e1872017c72b070e249a014c11d00de1534014807109c613c4017892d11ee040c3948385016a094448d85f70c0606b42b6836d035e035418b834901463414492402f805e344c00181f6805f34b401483b900de00c40c9811f005e18745788ca9055a1a1c61e402f8772044401741038a9a23dc255891105a620341dc8905052e328408a887105d6161408f8b1880e301bc2a680290c2232ec2a1807104ca0dfc27f825b020509962a6891111ee0fe4175880d047221c2038c06f00521534308872900e20dfc1c384ff09f62494265825c80e318442a68729123618442a688f70a8632ec48885f7181e24241758870805301bc01480711266153408e42398886057430a856680e31424287806f023a153434f86a1120a13b46798cbb05a2244440682eb088621c40388bf30f350896086865b02aa01fc0ca406f895608943cc880b0006099419b8239040e240c437811d121e000c34e869b194201bc6798930840f0fcc0c3816305d616144fd8543059e13c41034239866e12ac5d08239187d099640584ab121e0474696850d10de240c6508930844b12ac487811d054204f434e869b066e0b4c4058003187a08945ae82eb047301bc48142258956064c0cb818702c60bac12d8bb7026e082e5e482251749081e65a839684070bdc2ca8bea83ef19443298c3c83eb05741ff8d1083e3000c40541ed898e302a017c02f0ffd079e2028ada83b3071c64285270a7d06f608a84450b1906d634782f68207000c4064101888a343a06bc15d0651024e536869913c5020e17b8c35123501c648286a10d3e0474168880d08860bac438817f02ba2fac650810d11fe303c499857d048a17dc0ca8c0d06fe0eac683845a80df24dc487869b0d3a0474168886f101605745f58ca111fe1624498824504a2174439386270a7e020c27e89230962101c267406b80ca081c12880b501ad00c6320863f023a1e642a58c3d0f3900be089810f101100a628686688047105c2d6400586f61dfa000c02906b6086c0118a8b000a2cbc2ac821500022c9a013c54b0f6500060208a09140e134c019801115ba033407680f314a62cc4026806b166e00c41ac8add009a01ac59b809302ca0b144ab820b0b42156c017806f0002009c09e811b15d501ae049823906ce1594105402f866600ba018c1e7005f13dc5994023800a0d6c10d8497184a2a52008c041005d0016008802306b608540148031164e1564599800515d604fc0358b2310c62b7403884f9166101c6026802b09120cbc59680d10e3501ae575813f042a2c9c0158489009e076427c8b31065e29fc5964059859210fa002c02900620d6c10d8a8b042a2c9c008803d00662b740268005141200ac2448059027a04841dc841300d616e42af8c29019a03cc036832f166101ae01585c6800b00ac24482f9033a005c08080ad01be03cc56e8b31012601340028b2c80b300f401582f9033a047c08d83b9002e040418380ad0b72037c56e809314f900c6011835b043600c46128a9680630d6c10d806b03e63452008c02306b6086c10a80110062296452481b514b900c60fa8b6f16a900460148a530052008c599835b042a2c9c10d8a8b00220cec01a80ed06020d02008c1f70021008e014835b0436040c54580230662294c01a832d042a2c9c0188a09140e00ba018c0ed01e6296a011c35b04360854014807100462c9c6178a90804701c40118301185e0d941d2825c80470d6c01484b100e2086c5458023164600c456e8059019a) (q (ReplayFast.packedGroup 6 0x1a1e0098007024119a62dd809908c5194e25881bc8bbf177c5bf461b8826021a303c6070c3516ee00086530b762d5a329c00116a116ee1088b3488c716ec2318b35043a2a622ddcb270b762a42328c93f102204443cf45d98a8a1762320c115021e1f4a2f0c221175115662ac821304362c4a2acca85042a2a222a7c5590a9d17662ec864104461782320ca9d04322aba30dc61b170118fe6578b71042a2e42315c48f042a2bfa311c6230c5627aa319cb17012518ae315821f148609ac523462b946a09ac5184623991e188c51282211439188e13582231485185608786148c3f187c3118b0f04de2f12311c27104d62c3230fcb7f162a2be200bc017001602b230dcbcf04322eb230bc009185917c61108a328403080410885f0897b12f42cf461585622bea303c607172a08445df4607842a2ffa301c1eb036517fe1d8843e8be3177c1388b050bcb086458945df995a2eaa02ccb7f14362be450e80591629123e5858b05043e2bda0edcb0f163a085458441d58082123a0e9c0a50a3906be0e981af167d074e0ea8b6103a62cca0eac1d503b62caa20ec43d02ca30cc1b14393883a0e4a0f8ccb503e117760aa814f025a06522ecc54517062ebc10b8ac88ba7174c2ec8b7304362a8a2ecc22304322ad22e9cad3172a085c5df4489865a086c1118b70860b000c3ff402d891200b418240c5813a0312104c0250411173e06f86228b9b254443b894112b2252465088188b97000454c8b51042e2cd204dc2ad013517265e08ad5042e2e5a2e3ca7b000e188a2d0c57b07a223e22cec1c10525166e08184808b2f045408787bc8b1f02f4346458d870a18722b6c1131071051615a81448113002c0444567888617ca0a8c8b702a1159608784b68abb14dc2b084170325139e01e8d2a893b0f6c65e4051893a01442ce84e68ab708545f18a828ab3336465182131779153e66c8bcc8a8b151410e822104262de22a2c5271552084455d4527842a087c54d4515843a088451144ed856e232a26fc19103290dce1b98b7f04262dc21b9c21d042e2eaa070c09501c20dcc63f44db888a2fca26ac00f1879134e1ff8a64813f027c26d424b84a2092c08e44b78816334a24cc405090d0af667482bc89171484252856088d71ecc088882888cb0b2426b4463843e08845454461978e2e0c1378b1286b709bc1ad441996462cf41358b3e80b701fc02d4179816e0b640bc419188c6117420c8190889f0fcc5d044238a32049c2f8440f98b206121e1c15d02f10ece0008b56875b0fcc390439b822210521bcc17306f10e56092815d12390e460c4812d18dd0de622b819286eb0c5c1c0840e86b709c45ac4341831a300a035c18900d50cee0ae8c49090d0cde20983c885ff0bfc1d98cb0866b0e044c0432f91e60a4a196caa1156608645684307989a116a17ec00116c50bd61118b7e846306a45bf420b841608c41138b9e83e3048400383908317143408f40c78536026e0878af080e301fc038409386ee2c72038c1f914f207fa035c12d17e101a6291862a806b044c0a34029806a01c4014806900d60e9c4934069806a01ac08e8549101e00a401a806b023a01a42a4892f072a11741ed82fd126a026c15d81f108ae031c395837910e6024c19b40c7827a03340fa8190813701a401a806b013600d403580290832117408e8549198901a608e80c7070601a418b8035080e062c03283350bb2155c03585490576203c0a0810f120d031e03580c70e56203c0c58069006a101c01483ad13c624d4222811116da17bc2ab811d193e08f4439418b806a01ac17a809a80d300a43a98068818f01c401a4069806a01ac17a806900e2203a034c03500d601a404dc0710f3901a601a806b00d224d4038c549023901a61808445022201c4032832f00d20e6c08e803500d600a42a482bb0e560eb412d823d179621cc179859080e300d4035807106fe04742a48365120e028c28e4071806a0444222840700e2187c2988141149e33d2038c61b0ba500d601480c700e207c40c5818d0f36203439483a7124a019463083a107b61034499811103ea24b41c1831704520c041b2835d013602b401a803d14a108a62228409115e2db20fac34b196107c60b58028818f01c4063415f855a044c24340c7805221c406387531265031e035893b0052047440680c70aee1e6a063c445022217fa049c2d903e901ae035811c810f305c60a406b805201c40af8087012615dc53b8807074e201437c838308ae1d7415d8065018e075c4008337024e01aa063c75d0df206443ed846101660b445fa4093810e00a411e845f012616b43ed875d10120f8461f82d10bea1ffa043c07102be00a422b83a714ee07c411e823703ae0cdc1148251010e1e543c78793070602d415182d302d60e845e58ae9018e2f62043c07102be00a40f8823d046e075c1148a77074e0aec183832d010e24a4270890c810f01940148457066e0e0c05a83a115d2021c538432d8576242c2708920845300a453b83a70e461c9438f86ef080e112418b851908461c720f8c07102be07c411480290aee00a4192c19102d50c1e3a9802883f706840cf81fa85eb15dc01442298052115c22f85ad07c20cdc61f82d10126000c12d8a77064a0c1c05b886d0ede0aec088811f161d07c6014844f08ae0bcc17a81f108be29dc04985ad060e) (ReplayFast.packedGroup 6 0x216c3a384e306fe0dbc63683490fe203bc0ea41d1829205140e8854d12b222840ae82d90aca260a0e8c40b028a0aec0a481d1048612ac17f802917da16f42e08c0f18a21be434242ff85a60b64446424390ea05742d683e1187e0b4425b85650ca1074615d82430a92229437c82d90dde00a20a4c14502921f444ad845d03a234c44ee41d1847a0e9c3a389330496271c052840900ca15044d088b1015e15a44c24149828a05241e585491a621f4a0a4c163028a0aec0a482ff05d61ff41ca854d089e12ac5d086df133e065c09b83f319660b4c4fd80e701d2140c262849103a2237a1cac14502920e5217fc14505fe0526698823d074e1d1c01480a504ae090c2a489c900ca05244d188b1015e261c2b4c0d3021e298a0a4c2d3013628fc0a4445d80ae27621e5c54d0f9d0e562a68958828b26ec4a7845d112e051427787bd024a102c53b84ab1366263c1ca851914ee26cc1d38c61135a0f8421584e30a7d05163de8897024a253c4de82e50796162462889730ada051222ec45d09df015c4dc445d929e26ec3de8163074e08f44d6874700ca11742b48c5112e615b465b445d823a13bc47580b506fe26cc22e83db084913be08e824b09dd166e1568ce28a83049c15082d70a810bfe2a482ff13b515564ec854b13b9140612b88fe881f0bac20744cd8ada2c6a217cc8d12b10c6e18d84f287ab02cc18b83830d210756281835d03aa0d8206cc1690a020362003c291000e004c0e441b39a1a003c0d943cd8fe213fc345834d09e5090e2a4895c81370a845f6405780ae026a118c54b10a508960c487128367148c6048303044a0bb204dc8390a96214c330854d09aa214202bc09b036608c438e84570486148c20f813100ae0cbe08182658e4222c4173832e8487148c098889705ce175c1498267000f107c0818721000d08c611882430e12081c2a688a28487225c64b89bd040f081c5d04085873a02142664231879a141c285800f04ca090c20f82310e42152c45286e102c609d42cd42318e8e09740018c1318b6152c4d1898711c20a7c1184265848609941e6cd2d0cea1352132c3a5163e107c08181c704ca152c45289a312ba23840c48c3684cb220c49f8967118e062414f8c3084871b34367898f129e225c4b981631a5a26f408e824304ca0f0639082e184ea0c0a132c94f0e8e092c08e897311ae097460982990461090e28d82e100d623d446b80af01820a640dd82471366139412185ab0b4e16a42aa8c550c5a0f4c1b883d5085e0dba0d9c1b3013508961a68264836706cc11283c109561c221e0c1b31376151c25583c0844b06cc0ae8225180a153401489a112b61834391422582ba110c4c7894f12e626ec14e82df080614642f685870b1208e446b85990ba20dfc29984b1023a140c187825b0e8d06ce112817308ae06cc02bc5231a1a107c0078c0905da0c0c390834d000609943a3819504ba095c45985b7141e284402b41b3844a148c686817308ae1b3c4a789731812047417683030e4206cc1a688d70352091c132819504ba2c9a132c3a50fe209941ae4007839201540038634844b00a40ae86a9188208944b9854b130d089620f815d02e6115c1e6854b19021ad44c7872102520fcc11282fa879b26f44d1895d079a1c8a35ac54b131e253c46b851b053217b2354c17305a20bbc26a86cd0d821aa435a8723849223fa0bfc5870b320c3a04dc17f013620e42a5871f8956214a04dc09b02fe1c7625582ff85fe1c262a583c085ff26ec2a389bc81371c240bf852308ae026c14ac13905fe1c4c45882e7052a12f60cb80e701d2037425e471b821e0ab458c409b88ae064c255811f0e3626f404d89868e371c6c2a5894e8e37110c2a58973112e0b945f947098e1205fa25ec7f10a060d3425e470d981e1e42384c4ab0fa6152c3de46f9824a0b64401408b8152022a342c88d15b6220a0bfc17f0df2115c0cb8193074a1a145d08d2d05d60fcc29289fb0a22039c24689168d0b00a408f83c10fa6214c4c38b1f0d0a238237cc45702fe065c2a585470f7a20e44dd83a5163e00a408f897311ae1a16609861583521852320cc47123105fe0bf8708878326f42a689dc82ff0f040bf844f00521f4c4d18853130e101456d86410d0a15c43a385990db702940b443c18a961ef441c898f023e1c320bfc6f90e1205fc30884e30a3e1a143a384d51a4a19d41e086da82ff268c4528853130e26f4320817e8e13047c384854d0f7a20e44c7870d818e25ca384c11f13421f4442880c713091a161d28b1f0e1213540ec86c10d521a1461b86b48e13047c3e989a310a6031c4c346f98a961ef441c898f112e25cc221870c889f113c62e439381020e4a1bdc35106f51bbe2ca8bec8b2f33fc01b44ef814a034a1b5c0b506d5009e01387ae863f13bc18f456d8b2e15b43b2469f8d3e13b2352c21b14e51a8e35182ad052e1e0a351c8cf05361e12350c34b017d1a7e15e82ad05561e1a347c68f11cd1a7634e854d0a96258a34ec9610a92257a2d1c5a3145e289c4ba44898a961534375432d89122ef41968217172113b615e87b109da25da34cccf111b51a3e2a6854911c9080661585df04da080209fca85149604fc560459b8b361442346c46300511a2e27f849f0a05080624782010c5718ac57c463f801a007409045df8c7e177a181c41f0605))))) (q (q (q (ReplayFast.packedGroup 6 0x3024072815d04ea1f2c1fd849284eb108446682b718e5039612c83b90efa218408882b70296047c0c98af0811b0234072845707a909661dc84c9023e112c12c85230aba2bc41788af305862bd4132c0010051096612c808d811a16b43dd408d884202344b642598efa01bc44941fb8222121a072c14b1151021616b82dd111d000e07d8003052901661f7808480070394041805903f6152c11b863f04b2000c121c24311a20aac4b4425985b60b5c4a441fb8a961c840418163046e07ec36186c505c107ee11b872102c607ec14b86b90d6e0b820fdc0cd03571c841f38163046e11540078cb104ea06ac1a78d27001a067c34d80ad0659036e12b81e08107107c081812d04c901660728163046e020c02c80db03f623544b682ab000507ee0fd829f052e23320fdc0db00070334001825d014a2f2456082c3185e177a06dc25904a2230a02cc23701ca058c04180cd025a0ee416889fb0ffa0bcc06d86cb11aa25b41818cd5069a304c001825d03e206a402c40db81ca0334179816305a21ff420f8103046e020c0e3800f06060d34658825d19fa09f2041c32f09921c841f383ef078207ec04180db022a0a5c30e8387070a0214212899681b71c8435e86bb05c1020e04182f7070e16fc25c8bef01b6043408a8301064225f20fdc4c9048a07ec1c843c185a21ff41c8c721001e0b82197c9611316269c12882d3022a188468540e581ca01d4096841f02060cbc132c52304c90cbe0b18237083e040c19781c70a960974397873d0e2e14b41218c94865f152c39086390c6e09d4693430d85e2174a072c12d083e058c03a873901ca148c19740e58e820a5c3a08733083e040c0728719038e06ec126825d173d039631e863b078101d647a806b031204b420f839102a60c3466f80e500ea1a32323c29f03762e9231fc25904a2230219ac33513150a560a58294897b09145ef449388960a3221dc5ef0146124a14ac0fb0c7e0a542a586490c8e12f43cc87b705ae146c21d87af022a11143d1824917da07542de85bf086618a425c8371077e138c1dd87c6852b03ec31f854b052a03ec31f811100de134c4b4890f0bde0ab42e285b104e609e40b4821d12920b6c17b463f8c7e1f5c325864d097a1ecc22587bb052e0fe4222879d077e18742f7837f0b6209cc13c8169035202943c48b1f0de918fe31f82958a460a5231fc63f089601bc4b682ad1a06134c1bf85ef0926244c051836506c2125c330c09f065918fe37386e90c7e12f645884bd0e2518fe03789a68c6b030447a462d85ce1c6a116c2ad02220b6c28d8305024e15bc2b88c51116a18a42cc85c11a3e109c1168d0a8c4316fc2cc85408c270b6416988928c2328fc68545db85ae342a2eac111060a311c2a0448782ba11140b6857f18a20ffc2c882f1090d16b665087b28b2f262c4548ca1134d15a6097807702ad150636d802888970454235442182ba0ffc2b4439b8262148c2cb40c98a36112c2b9812901910c161ff839a81f715042bb85ad022a03ec1828611095610840ae8ca112321cfc4a5870d0af5108618285db0c2216b408a84ab07f221e444882d3052e10822d6c5db060a221c0ae898901f61cdc2ea894281f703ec30883f9060a176c25585ad199622422d6c3050bb6184407d811507f2328414b887905a610862228029077e33445f640fb8bb60c14443815d095625ac2108c0f0b7a161c2cc861112860fe411c837f0a8211141dc816f094e028c2d6807f04b603ec12d834306ca132c51e88ec8c230c144c485db114e328425589a48bb7081c2a044cb8996333a2eac5d5068625fa2eac3f9088a0e1405a845b17f617dc2fc80a3035a12e406d830114720d8c5c2897a8b5b0c144658ca111a516ae0ae817f17d50bfe12982fe8b4f092449b45a18b42094412b88f68b431cc412487288ad3057c62386008a8312ac2a083050ad21ec43dc8ca11a621dea2b4c3051a4215a43108c688ad334c42a0c4ab0772047c1828d210a821ec43dc811519421dec3d282d305d62c622a0c3051a420ee408f811115e2064c28f83050772047c6908111161e0ee408f8d2115e2064c17585408acb0b4c5e4455582221ec22a0c2f31631147e227819709eb039c24844e985d6150a25bc4dd115912465d082eb07e627ea18cc2eb02c60b3a182c14b060a0c62127c0b5049d0c1630884e918820b44689851f0772158427b84f5092212dc0cf81a3072a0c1434086af053e177a27ac00f1a1a0c0a25bc00f06051246308851f0ac213d460484f1001e13a45d08303034a067c33b863f0cda19c457e86728647004c0958322888f176401443198632184420b85d509ea111a18cc49118820b44080861109e2147c60487c7072a1ebc3cf87ad0f5602dc1c08318892312ac69683d488771ebc14b87b687ab0ee408f819307aa1dcc3b88115052e2bc21eac11115e20ab4150887a86eb02dc1ba81788797094c17b439582ba18042d08c7485ff0a7c17b4243853e0a5c4644181887606020eac6010bb6342a0e8c0c10c2505261568884828b09342df82f6813707440a487d1028a256c45182d90df2303c2de81d50956268404d893283ab07443e8814512b6052445182d90aaa16b41fb859b130907460a4814503a21ddc3d0815d0a921f4c2a687cf14ee0e9c3e685ad0f8a05e405b83e1062e162c1ea853f0d22) (ReplayFast.packedGroup 6 0xc04d84550762058c21f80290d3a027c07581970eb21c4c05289a902d2311c0f340eb8492058c001800701360ec422a843f01d60bdc2e08c51074a0d3420a8c7713521a2c38980e7116103ae16989a90e2622c406e80e70a9d0366003817913be1a7416d85a3021e0ab40b1802917da0364003817913be0b6c001809b17da03ac2728c2113a505e62558178832310c41b7417982f2071c0c980070006026c0c88be716ba0b0c1328b62838f001c001809b0357003c17581630ffa33ca0c8c2d105a61b243638cf282f3001c001809b02f206ac00781910886071a0c8c2d10321071e3d2887917e6250a0d5c003000e026c00786ad035506be39f82d50e2106ae1758cf283231ab46794179800e05e445387d512be0b640ae819102da26220c8c0070b4e257a0bcc1d7000e26944af82d30faa0a84175851f17920566124802882a704b40c481528293065c22740078296001a071c2d511fd01860ac8480800f14340018061000d036e3208178800f015c06d8983114206444ed82dd01c6001c3e740e382ba043c156832902da102412281ed1389036e02b89831142267c14b815d05aa04a45f588ff0b12303c62a85bd0322276c68f81b90292036c07188de81b7091426480db03fa01fc3a34149933e260c0c9811f0291064636e84d482f30ab424c416d8b060ab425d4149818e1f3a0a2c2d5040503ee263814481070464188406182960182033ccb50f19018603080670006143407d81490a96020c4cf40fb8a1a152c36e86df02c603ec4e8830b0c4a0e3447d869681f71d1c0a4895904a20b5c4c18d0b0b7a169414b80fb0356237a0a4c50d0292065c389854b133d052628687470a96256412887cf05420b5c17b85bf0b32260c0878169014a24c207dc4e5049d0186001806080ef04ec6274067868201dc001850d00cd03ae2de85bf0c521664213837081b30f5c1e78b3a80cf015c4c18067133e089421787cf023e0b6c316406780ae260c13d80d900ce01ac0c488f511be320c61b895881b3015c4c1813d023e00a41d28b1f1826185446f40d3825a02860c48a2880ef000c1a080619a5a1434030406780ae1f3a030c05713b5000e030857701a6018400183a10321000e030833f000601dc3e483fb01a61dec0ae8067051901de069800303f621e406c83ff022201dc22280290492028417b8cd1077d0366069800301f622ac0fd87d881a7058c069806100061114630823707ee03640148067077e17bc2e282730a821cc4379873705b60ab45f640d980c2000c07d87d90eb2258c12883a7139e31841ed83a101b210944eb40d980ca044418b83830452036418080a306c9034e11e80608143221c156877a80df04340b44067822a1552030c0610a96019c03083f9000603ec4c68ccb1155019e030854b02c6018400180fb0dda1bac4c6811500ce01bc4d482250eb218741c38385139e0c2c4eb406f81f6000c49d80fb0006263414b806101420b4c08a8bed0b7e12e45f7406781f6000c4c6811501420ee43ec811f00de26a438988b1032e03a405d80e701ba000c07d893b180e09242ac8b0480c3028400180fb088a26244ef811505b60184453815d0c0215ec2bf8c0f0bd605e440189d307a2019a030c0a1000603ac1dc8989022a03ec4ef82db0e260b9c4588149044a1d5412880af088a24dc05281690afe16042cc85eb0ad616fc06980e500c2238c0b683bf07ee0fec5f289ca82db07c42e38a868293047c0cb80e70b4e2c42075c003134a00a400180a101f6277c4c4822d0faa0a5c28d82db022a09245f681d50b7a16fc21986290b320dc40b484e5014a274c31a8754814302842a5800312bd039615583ca8143000c07d8962810b0e141b5407b85ae0b74448407785b60b7443c402782ba1b8c37283c302f202bc4e98399063e1204275837a804716ac49d4003829601dc07d80030046152c04282dd072a0ee401380078a461c84003826700f600da013c08502ba25a45f581290b0e16242cc8c5512d211141dc816d021a009c464824307a61732042c3b90142073c04285231812001c12f854b088a221444f811505560fec1954007883e040c0988523000d0216050854b039e107c22283b9110a0214447811501ca15841f983e707d60fbc07583fb113e05140ca81531936337c0e581ae828b02041d5834481d7146c08a8445077e31d42f385ef086618a42e28371097a176a072c88f0772131c44f83fb077e17bc2e280e3894e1732050c0a10a461c8463340a198ce02840ca854b110a0214447829705de2d72050c72107e6107c08184c90772096c03f81ff03fa055402181210026073203bc023000603ec03b407b8366065203bc14b028a148c60480e502ba05241fc81311a1a107c63a828d0d7a043418185b7021605540ca807701c603ac03d88b702ce08341a980a08293262c65589cc81cb039445441458b2e03940ae841f02060bbc0a481c704b2328430088d5129a16641558613028909664b688cd19f6191c4a2414982ba0fe439083ef00b231d44b686bb0d7a25144be8d2704720cd41bf8b5281cb19f433f88890606045430e834d06fe0d8421d8bee811b01fc2da4027875a107c47481951875008e00180fb011a008c07282dd02020b741ca802681cb008c1dc811f032603942a5877881cb0444578854b0291023612c808d0a46)) (q (ReplayFast.packedGroup 6 0x284007807901b625a4361816103c2267a06dc25b001e01e406d802904921aac0f085cc83ab01e439e872f02b2036a0c7c00f00f20fd4001818f08a605740f689690d8625244688161049a267c0da83b10a1e33cc05b82c51336075421f41ed80f214b406d41e782fe01e400389a701b61a740ecc249127105fe03d80a100f222a43878079014221dc0bf824910dd05fe03c80a1111e076403c80a1110a21dc169800303ce22845d185ef0b8a05fa0f3c25b0cf219dc0f0c62719c9076603c80a1111e21dc16980030546217c0dd81d9174a21bc5d381e105862e720f0c21904362da46178aac828b101c215407b814201e403d81e104a205120f0c079000607340ae814505b202c40da82af0956262a0a2c4ab12c101ee066807900f605140f0407b814201e40f3800300f2063c05081ed111e05741fa807a83db000c0508079019a065406c80db05a619dc33c88a9110a0bdc2df859909722e8c450857d021a15020f3c87701b625220e6c4ab11510286001854902a6028410380d8828b092412b872e814300a406c80a100f2258412481450312060c12d82c30765051603c898b0eae02940a289db08260ec400182af02c611540438c290cc210fa050c00300f2239415c86e90dce04b44c581a91872276c05080790006239415c898b035230e44ed841312c2092422a875704ba02940438c291539063e15782a312d1051628e800281b3000c2a4815300f21f5c0a284ab01b10516001854900f205140c741c789ea113a0c7c02900f2000c0a987d719d6147c17587b70f4609242b2414582a6075c3eb40d980f21e643db87a30ef2024e12480da80f3000c2a4818f00521d4c003807901b2117c04d84450126051406d8593049219420c7c753000e01e406c845f03f6026a0a2c7b309561e9a06cc0030a92036206dc0030546051203cc07901b231b40c7823d038e29dc3a9800701360ebc1d3809300061dc443f88810956112418b887b01b615bc18241c781b208f40e340d98aee03620e3c0931111036606c81c709560e9c04980030f661ce42358cf912fa150403283bc838f071c6988324838f036404987b312da175439c40d98ea6001c06c40938aee000c3a9800701360ff42228115055e0cac12f8c39034e047c28e80290446024a0d7c24902f505fe2f18002804f02a4013417984b6132a0b6c2210a4d059e0ee869282c3333400140838826020a0a9c54d0005001e297800682a313c4274410b801e167a075c0251a3503961f6842c81b7102c211405186ce08fc02840798a92000a011c1170215000e0118007000601e406cc577013501ee05881b480f31d4c011406f873a01e434a4049946e036a013c3a51831008e06c800701d6008c02484ab0052009c06680a5032a01ec453815d0d3a1e442c3859900de29a203dc049004e03340758007004612ac01480a50886152c455815d02de16642fc8567050e273a013c0eb000e008c255804901b21a74013854b091222ac3ac815d02a20d7c4e7840106e9009e0758007004612ac014869d0492036420980870a1e14242d180490dca1b8c3aa88a713be11fc013858b181e16a42de80e511c601ec03f825b13a607e427280b703ed054601180eb000e12ac00786eb13ae01ee1cc8697184202ac35081668093036401180eb08260ec4003845502c6089417380490a7210fc043802918521a7404f82db0ba5012601182e701b208940b1845501d6104c1d88007095610fc49d80871852027c186832c8047001c01185390092054403d854b0b4626943aa88a70052057428041518092008c29c80eb0762001c0b1854b0b4626943aa82d70052095c68585bd035a1a740a8842513a50546003875509ca02d46228287139501260118539000e012403d854b0b462694453893702ba23fc124895e8093008c29c80d901d6104c0038455025a058c0c4816102a60ba405e8c5f022e008424486e28047001c0a8804902da277c45589a90eb2110c011416d82a201240ca800701b203ac20984530a1e021c2d08c2902da110c014817911221cfc4a5815d02fe1e420bcc00f000e05e42d5867b19660b0c2e54179800e1c440d7873702ba23fa0b6c007009205444c489a50eaa229c16a815d11fe09444af404982a2036407583b1000e11540b1816d0dda1bac4ef898d13521d6421f896305a6094468585c31896159c4e7804900f30d3c4958309073a045c03c416d835603aa0a8c0d901d6104c0038151088605b40bc88ab13520b540148087038d05e60e6817883ab0d441d441cd800e18340ae800f0886036407584130052021c0e386c712960d7c6798999058a100422883751339071e0ae800717d6161c60785990b7a05bc05181c68397092468541c785fe0e941b0809f0a8a1764685825b119505e6007845301d60ec4003867b19e6143c162843f0c4e14fc1a688ac82db104c22a812d02c606242c2816102a60ba405e8c5f0dd631e20a8c0d9000e277c4c489a50b0a0a5c4538beb05aa303c2de895f17da24da075c0070006117206dc12d031205840a840d9800e05e451680db0a96036c06c8003000e026c37286e31312229c156810f02ba0b7406b816d081209144e58287122e0e7434a8509069a12fa06dc0d902f2001c4ef88ab131a043c06d40d982f2001c516800702f2036424486d50a9610142d1810f055a) (q (ReplayFast.packedGroup 6 0x113c0d58cb301d2026c28183f109860e044b741119a5a0306221800301820444202821d021e058c110821715b615c462885990bf623f41bf822d02d2028c0e88365017e0c241c081ec845b1014116422182220874202850d044208b656d85710972134c02b42218182044410e850d023e000c1d28b1f023a304c30a88ce843b0444060844308ae000c2d1896500f614344b983a5163e0a9446241118182000c10487b500061ea406183a501ba2c7c2f7811d0f0a16c4677829904f10376001850d01862fbc3de40c191621c4c07480c101ba039c1e6407b8006044403d41d183a20f9421240c7823e031a10bc9950a8e264a104c7c10a8e1f0a0bfc1cf02fd01be007806e82db08840b64203855208b20fcccc91985074e690824280ef0f9c03b408383121d3a037c08300dd072e1db832282db156c0b641bd8a421a220d3c1dd041106361a5838917f22f4434b416b8262196205fc9b70a8e26d2045c34b071e183c05f808a82bf2644001882e82971fbc001889c828f226400187ea82830fe4638404192e2010439a4125997215ea01dc03b121104062bf85eb09a5035e1718100818714342b640b58816043c15a80d680cb148c09882908077165468540358aee00ec2ba8417006a01943b580030f81019601a803b0aea105c636818d0746278c032800301361dd466687a880cb00d43b28761055e15243b6803b0aea0f8461f8c6d006a1d940c6875b07b612ac16280290ec61d7c212824902f61d9a01ac03b0aea105c1fb8c6d031a0e8c4f1803500ca02d400184450222226c19d859117ce0b4453a89c305ca254a05ac575082e0fdc636818d104e20f43f6815f18a2170401480b510b212ac418881b0c1a072a05ac2dd0be900d601d8575082e0e8c4f1811f006a026c2ba841707ee31b40c68029005e0444222800310fa07e428e8c39043a088c19581a70352097c42e825b08c100d601d83a313c615d420b83e107b631b40c683a7005200d410188210fc620d408982b5089a04940a385170a32336a01ac2bb016a12ac61f82d1058a109401a80c30bea20b440b81af108d030e40f8811035e208a01ac5af049a1f7c12887e1006a1f9a05ac0b50186152442940c38a9220a42fa82d9103902d62a487ee80cb026c42840358a32112401a403b829600ea020c0b5127900ee63083a102d60f7c26f803b0c4a31ec1c58041018602b201dc16b0742137c630840d07c20e9c01d806504062e8408e811f02821bc43e081d30f51050608884d30bde155c1398169014a092c3a5874d047a1cd428b8141187206f419982231641019641a87650dfa20f441b838300ca0ad44104065823e1334410403b874e000c01d88430e0a1dac425838300ca0ab4413406580061dac630840d10a20e8408f882702262c6a01dc00302d60e8426f8c61081a0f841ed83a719622e841a7803b00ca15243b640658006085c08f80030a922114670884d00ca0e0c528403b8af20d8413f8365069a00ec18984fb08da13ca12acbcd05ea2b02128c89700061fa2127c70b00061bda126c89500061f92125c74300061bfa11ec23d0de1090e6618be6847b1cd415a874a83f3226c15a887c83ef07dc0fc4237947614544fa422d8a3219aa114c00305ba0b5c3f042178a921c1a105c20b1499084616e87dc84171a945334203813620e20fdca2b12a507de0fb8219042e2b620fccbc3157a088c5bd41f79732086c55541ed9362151c4d741e78cc6000c36841b5836a0786001815683b712a46918bd283b30e9458f41d5896e14fa0e6c72d00061bea0dac74b0e9a151c3a4418f88360d144f0831a830f2544001881882ff0af434f82b10f8105de3478698814f023c06780a682c331ac3fa40658eda019442241579916055c2a6854b10b1055e42a854910ad04d634e8c8681a3316c1258255117d011e09a8290807f00fc02383628173013406880b8814f120c05340b387fe057a058c0b10e0202dc37d40b1816202cc40a41538c56123c10885e4826f0d941ae8439188504be0008af481b7012c0d88043029d03660d482b304f102ee1c7834b19ba1092054c60b04b9024e0838170811b02a42f4812b025e022a03dc50d12e501e616282c9051d001e07281568007054c03d8007024a000c20582bb00f2024c0468529005230fc168859b1006303c2de8bed12810236003807902e611fc046409380f6001c0148003081601e41fa859b12d2024c4a040a18a561672003c1530052000c2a4807b057604f403c8007001e250443b86ab12c2043c0c382eb19e6147c08f81da800f00a4001807b08160aec09e8079000e092405080bb05a62fb42e08c51060a2b6c04d81ab110902ee255888f030e0bac0b1851f175604dc10540a180520924001854900f6102c15d813d00f2001c2d188a9021e02844d388b10e26065c07380bb01d20374603854e814310541698610811b000c03d840b00f2001c2a485a30b3622a203dc1530006152406d84ab00f2028403d89db02c2262a03dc07b00f21d5c06c80db014205dc12d847f12c2000c209898b011a0abc08681d900f20bdc5e485bf0b320b0c0b48939010e0dca0bbc07911ca000c15c80790eae05744b0847f049a06d417b80b70b7a17044ea8c0f0ba205dc1e883d70a6612c425983931399028606d80a100f2073206dc07b02fe079c0c781d504b6) (ReplayFast.packedGroup 6 0x1607a8a6101de00a42b18609065a0b44057837f013e02f45c98543000902f612d84f703b62e3c5c8816716d102d611d824116d2076c5c940a981de2caa04dc09b015209b40b68b0481531784558409b8ab2085410d826d157d02162a7809b04da021204dcbc71596084c5da40858ab22c2a039cc8f13e500ce57b8aff04362a0200eca19144a085450e4019803209bc138837704322eca00cc63304322c241358b06802b286c28a89e8801b005400686bf00321b4c358809b0cba00c43378129003a1b3408a80330dae310416882fa8067197408a80310cde009e09482e305f5007600a80190a1a1b4a006c01500321b4c358809b08ae067c00e800d034a343432184050cba046c0618031088619bc0c98aef15d609ac19d4019802a026c2a386d70956026c00c8015004e19bc1bc86430d620ad40cf81a1034a1afc20c8b59050202a2013c015004e026a00cc01501360064013c0310cb9006600a866f0cba057404d84430a8e1b5c35881a3033e00cc35f8519053a1a9c01482df0bda161c341859902de0c3c05180850c5d005600a800302b2195200ac09b0a9a152c00186670cca009c00186551a4a197c0d181a5002a0c643274015800600740068019002a035425580728153190c358865d015202d436940a98cba1ac432184db0a1a1b3204dc03503cd018e4ba80031049017e0ca85ca808f049c5cd40338a5205aa013c6b10006195a011c195029d0086054802300420972011c52b0262070414882c101410086098847908ee02a420983b1008e018c25084a3094a10d401180270fe2008445b803300bd018e09880630952026a031c063004602f2031c0bf0152018c27d40bf8262045c05e84ad013502f6295847908ee011c25781c3004e0082031c0f701f2018a054c0a90952129427e40a98262026e295808985260b0414840478262011a042c25b0bb102064f68c9080f70aac15787f880ef204c41f82e50fc501be50489e70446285a023c413008d01ae04f843e80cf125c1d28cd70a06131460f40478232331a00fc00b003e041c023405d8982340202cc68702a9015e4568c3e80a720bc3f582a710310126594826d1655004e0098088808303b40a7403180a606ac0b180530082000c0188c21136d00c6024800300a6058c22a85ff0692010401889c3080601ec36b8443070a116c2fb81ad00ae01bc4d8404980a6010403d8003001e06ac024405380f604b422b8059019a0174175840f09562e8427483e10a4a13c403381f104d20c64062805302a9017602c80cd0082000c4de8979022a18741c38385136206344db405980f6081c001807b008200c402c8403137a25e43a68ba3022a08942f784b9132a16c430c84cf0962245c08e825b01b2237202cc9c30b0a1d2a02bc317010a2552024c6d701b900c6020807b000601240668d2d0a1a25e44de811500b200c44d8404980f6107c020812d000634b436c86d70e9a031c0c4822500d601744ca8955009223740dd8057010226c202bc8dd12f226dc1c083a5023a337c0d48b6a808301ec00185470082015c03b86d300dd01de286804080af000c03d85390a8e010402b8413076204b422a84430a1a07b436a86d302c6143c2f9843f023a17dc2fc8349035a166436d810d079214240748d2f06aa02fc250836909f5015e2868457036a1b5436980d28083010405480cd0a72115c001805700ee06342d180bf022a163203bc0410152033403d8059898e302c02c825c8083000c0a080a90a72110c22b8057008207b42f985f9023a168c2cc81108083003c2858003023a02940668077033e068c62b854518f6010203bc0a502c601ec22a80770e420344020834b071a335419c4041819a110c001809b0c3a0c1c08a8040815302f429c807b025a115c05481b5031231ba054c1630a7201ec22a8003098e020431786311816142c03b80a88103058c22a808101f60f9408040bd8006050422b807b0a72151c2218057017a06d40f688f50c6a02bc0fd80bf0b460e0418b81150f160db205ec05700f614e40b1812d000602f423c800d08fa18bc4768635074a335c279875109fd02f603d850b00060474007814102c6115422180bd00ee1cd439081150e2a0efc0d485ef0b6209e413b829904be175c39d4111822a1b6a074c3b103e902f603d8635001e012447a8163017a107c22a83a50a163274074836500ee173c34581ca8203131c1cf83bb09ae063a074c0e902e2011466b4049883e060c160804881d304b40c4858e81bb034c3a640c78c6a1d3202cc0590c15026e3a289aa80bb1154641818100b901ee03d84570136052203dc07b08ae026c00180c701ba101408780e9036a085c56d85710b321b6c08e40dd818e000c10440c780f6026c07480dd018e1434087800300ae047408086da818f115c00181970e76143406340dd80f6026c00186f10186037408e85ef04e61b6a074c457013603060cb871280f7115c04d8197089e000c3d4809b0e6a115c0cb85a300f6058c286811f12e627f4212858d12e1026e060811103ae03a469682eb0922071c63181ab03a6043c001811f01362c3c58c8b01045613844a340e98182075c08880030c86191469682eb187e12440e3844f03a61f0428980e91966143c28186530f79044606080030d661ea4358811103ae074c4b28151024e25c41758491038e)))) (q (q (ReplayFast.packedGroup 6 0xd414581f9019620ac30d888b199a263a07dc073184a007c60e8495013606dc1608c1b0072021c45e4039982a304c01c84c903f900fe60a809f007d03b600182971061036641e8031137d01ce612854f00e603b406c806a81db27c42f88a4481c7132406dcbd309f903661658c250a9d035e08a8c9880af127c02b40d5803e035454e85d9158209ac1638abe81ab3074542801f01aa141455f826d1581035660a803914963074542800b1826073c24a8497158a007c560813f04da2afc0db82c104f62b0c17880d5158e180c60d8087021a15b206ac53106620afc2a9846681a70abc14e80cb932200c441540c98e9200c437e40bb80060abc156876a815305fc05440b799be012c0aa40b38a96052a058c8fd18a6011a057c00309dd022e01d883a80f728244ff826f142501e60148001123e11bc60f8029003e0004163804880cf019c5bb82231571019e10c821b154d018e5dd8bdd04362b3a029c00300f500ee01d84ab00ce014c01d80630a4604c403c8089083e0bb42458003003e003401a8029021601a430187f7055606a450f8a210275018e029803b0262000c00f800d0a9615342558063083e148c176808900f2123425280290a0e01a430187fb055606a450f8a2101d1018e0018858807700ec031803502be000c006854b09aa20ca031c03b000600d40af854d1061014e01d8053011615340018063095614344184063806a018a045c053007600d40af84ab00c714340f0405380a605cc001801f006a064c3b4884f023e0ab40898af080a700ec001800d0a961534029883309aa20c2029c0030076152c029801f09561db4156832680a71c7c416403b8052018c08d801f052e014c2a5803b000620740d7808b1099018e0318067806a0782031c0530a9a007c14b800300c6019c124817b1095019e001881a80c700ec16a801f09e20e6429f83ef06fa02bc6738c0f0b7a342c12284fe8077014c2a6801f00c6019c058803b0006046c40d40b180ce014c16a801f00c6342c2de8c0f19ce153400187051a4a02c2033c0530a96000c383805305aa007c0318d0b0b7a303c67380af0b86312c07184290a9629ac2f9806700062132033c00317f22112031c25704920732029c063000600d4033885700a6310400f829702520b540b98003006a061c0ca88550492035428c8d0b01c621242de815b181e22d46738283015e097c167809f03bd014e00f829702520b5413d8173000600d417782c3030e065412480d51a1621242de8c0f116a339c69288550a32014c14287f7046608fc12d84f11761019e13d8173001a02ec17782c309aa00d40c380b30006092400f803b0e060a5c03387f701b606a400285de80cf00340b980350006061c124801f00761c0c42a8519016604a416a806700fe05e442084070192032c32d89010a7e21242718145016e0c5c0be83d90321032e3438617074a0d0c06580fc8193036467240b38492007c14b82d5000600d43b48d0b0b7a170460788b518a229bc059884f0a1a21545a48233040502ee00f829705aa2d72033c2450006007c01a81870076096c3814063806a061c28d801f052e04a416a82490bb6038c2de8433181e22d431485b319cd007e01a8063006a046400f8735029202ec0a0844302ba019c2d184ab12ca00a4052893d024a05ba033c149017605040ae84430232007c39a8029014a05bc2bd8599181e17e42b3896f00ce25e42b989650a1a34244b981750f51019e255893d1212259200fc119003e25dc0a080310176057422180350052168c2558965127a0b7c2c385890b3231540b782a7014623143f8825b00ce047200fc50d023225cc1fc83af023625e401a81410062007c0c980bb03662594064831501f625bc18b8150803f007c08c80d3023625da069c11901a625cc1fc801f028200c405d815d088600bc3d484ab12ca24f416f82390b0e16241bf859918aa05bc15380a301fe2312069c01f001a143c06982c301b203b200fc1270a1a04644b983f9075e25e40a080310176057400f896502520b8c06b80c902461ea418a80fb12de0e040a8c08b12e1007e08c814112e600c405d815d003e18143d4401f8a46003420f85b7006e17f417685690c2e31f400f41498062050608c8820824f00d42d1411d813e176208cc0030a9a209c08c811b801a135208cc54b105102ee01a8885001a21f42a5854d1112135444340ab8906126c0ee84b4811700341a587f1011602ac1db80ba822f08c441c411196be139c04b403b85a600ea086cc2304d200e42da4101835203de0008b3481e70bf40008b3504e204ba02bc4d9018d003e00780568117003c04540ed801e075205dc00f01750236007808c81d3003c6974061801e0182072c00f01c9020e007808281bb003c63b40d9801e189a069c00f19e5033600788b6818f003c24040c585860b041004007801e03b40558006817f0d8c079835c817b0a64159899281731a8c14c82ab05621ed205ac78d11622df2024c0b506b6012205acaef15e209ac57540a9857a1a7c46d408f811e1fd414c882a811f0aac14b87f2800b00a4054832d011e2e240028b8d01f22caa002c00515c6039c595408f943e288404f82cc800b096c04780051655023e11a80b516e100160778aa1011e03d4530802904b6033400280b906ce2e4c27b8b8f065a0ccc0ed81a716d1) (ReplayFast.packedGroup 6 0x10601a883b08820ffc00f841b10ce20ac02380b10ae2050c027402f806a005c001802d005e00a41238812805f001c01a801f002e000c054802d0562010c08f856d161d000e01a8007023e000c00d802f0082058400f82ad0226010c58782530051010e00f8c1300da00a2020c01f006a001c01782ad0006006c089803b823e2bc400384c9006a065c019c25b122d00be00187690a961db200dc117109d005e2868017000e047c01a8193003e006c2b6802900e604bc1618af28037010c0454017806a001c0c98007003e000c014850d0186047c4fe89ff00d604ba008c0030f7e0ac414d8011132201a420889b9005e22640ec80c08017097400380350016039c45881928017002c6098007003e062c024400b9826001c00f80290a1a0b1c08f80f2800f107c00d800b026202dc0208007006a143400b82c70582111c1cd80931911005e00d850d083e002c09882ed0a46022412e803300ed002e02080070036107c0f28b7d058e0b04005812b188206c42868017005201dc00f80350c0e054c01d8045022a02ba020c0750036143400380ab025a107c01a80170a460bb404482e7005202d401982c704ba01442ee85790bb100ce3438c7c802f2df4163825d002e111a003c00d09aa00a4025801b083e007c609850d0a16141c019800700aa01042738058808301041004055801a247c035820d07d20edc27380cd02a9001e019804b0a0e142c2868055083e11541f5843713ee0bbc2b08007059e015c6724033809600cc04f87f08067107c00d804b18260154006801f088e0cb454f826d04d600cc04182ef083a0b3a02cc41f001a05c40958105037a03a202ac01b083e148c17681310522129402a8c7d0a1a016202dc4471856177c621826b0039012e00d8035083e012c2ee8cdf023600ac081801f0a1a00a4343861704ba03440e48b5f01aa095403280a5011d012e00d825d0036012c08d801f005200ac068861f029a007c042861e807700ec114814a808b20fc41582e30fc5010e01d80b28037017439083e707d6006c1f9805b006a24540ca800d02c604ec085401b8086107c2868007083a010c286841f000e0174006810b069a0d8c64e80450c1634ac00d404380ba003439083e707d601f429a850d021607fc02180bc80fb1c8402e807d07d60f9c006850d021602f609081050275022e01a808b028d02ee02184468157107c09680b681531d9401887be812b007c01a81e101b20ad406982250129029e04e801f02a609b461582c90a0a0d6419b85108143064c2dd409d876233da038c68700e2047a04dc10705820e5c61f409584121efa048c3e700d50216231866916bd010612e80ef008101e605d883d056a1d9203bc15501ea30ea003c617001a2d7c0778006804f172403b8223004d019e2e9844703de009445884ab05e2111c0738013006a065c176815701b20294298806715ad01de5528ad504322ada028c09d012a111a026c50f0a120084063401191b2000c3fb4005800a09740e7805117222e3c0e780051442287c01a808515c601ac19680110222025c5c580790af2065c530813d009a01da028c4f909ee07bc5c68b9316d22e44268805115c602160028a21143e0214196806b859601aa042c5c700221892036c25d0352001202ec41f00b9018e1f983e10af22d7c0aa404f870e0e1441a833d106d00e62098c28806f00dc15582af052e234a01bc0bd11b60a74467402d80722362009c0130e9900ae009874d00061c1a013cb7504362a92012c32d00c6153c0128b6f0415009601280270a9e0cb40158331006e013c10d802d173a16e40f4855f003e337c1e28b0908da23cc57380cf009a029c087806c809f309c5564037804a009c19881e30155009e19680270436125c5dc4027865a125c56640258a9e0cb45de8ad10122007c5b7849704162f6c198802505f2121460981e9174e03ac027849b033a06fc0cd827b040a06dc5eb826104c61542009c0350026000c2a587028027026c3a380850e6a00d43a48539036a03240ca86fd049e045400980270e75004e20f8d09116601a40098036813700d429c850d0369021601a8539036a143401a80c90de21d1c385802f0df901de1988199005629fa039c07300ed011e1ff804680af068c02b4073800601cc108881c80e70b6416d814a807f02a4276403980621fd2007c00f184a007c60e80730072027c042403980e610f421a8439007e141c6098495033e06dc01c81c101d101ce01f800f00e630946098c1d013606dc16480390a4612740f585368137007c042809b059610fc521826d1409026e520826d140500fe0078073184a007c01a8c1d007e021407e80cb01da074c4df80d9107a226c30d815d11de26ea01fcc13092a067c28281b705920b0445e83b1010e0f741f180a101d1003e0398c251826007c60e8495033e003c04d80fb0a0a06dc16481c101b622f41d8803f010d036e24a8073183a007c612800f013614140cf80fb182606dc0e081eb05120b2429b83db007f0f74074400f801e305400480e31825003e161807301fa032c60a8009007e007c01a8c1d092a067c0e9861b17d2003c06d80ed107a180c4c989bb01b2270c08a889b05c62c0a07ecc1500120b1c1618cc1041e021c5f440cb982a002460980cb03d6036a01fc1b9007e03ea065c2c700e60b0c00f82af053a)) (q (ReplayFast.packedGroup 5 0x1c006803d01260794072850f078e013400b834d09ba04d41f5853d06ba089c117808901c227e200dc011000a002400f82c1058a177c22380c51856139c02d826b122e123400e8017801a0d5c34580e8802300140048447002211ec1da84750016001c0028009001a007c00b801b08a612ac1ac835701ba177c062813700e200da00dc011002e0b041da842508f611d40028009003e031402d84f319c9005e0048505059d004623d847508e2002c00380050012003421b816501ba177c2238015014d002e00280090bbe002c01a80a108aa0044234811f02220c6428680948023001400480350142177c00f80c502a6181c00882f100f2043c054400b8012111c002c009006a001419680170016096c0cb85ca802f001c00b8163001200141968081001a007c01a820702ae078404a81b50062036412e80a51382034c38982e700ce174c16781c50a3a14ec1f38c9903ee11940264017801200141968081001a007c01a8017000e017c12d803700a612ac0ab8177026a0acc4df889b1386057417285cb0ba603e4162802708b231d464c83b10a1e142401080e880330b045be8c3f02120f840aa40178012001401a81930b95001600d8035005a058c0178005032e005a002c01b005a058c0178009003e1d4406f80ef038e04e40c280030582074c00c8004805f115418e811102661d42016c01b0012007c01a8193000203dc17e801704d611a45ad401b8012007c01a8007003600b46498017005e096c0808176805f00240888001142d00b601a8007003607840ab80a3003e11540b1812d01b21d4428e80391931006e10384ab08a6001c004801f006a324c00b811104b600dc17e400b803e002c01f4017801203cc00f400b801602e200ac00902e202ec090400980520b2c161809f002a305424a800917a6083c2a1847b0006144424e8086802b027c16582c3058e0054006801f0022127400d8017123e11bc239847b17d202740308c01068e02fc07783c700f5006e1618453012230fa00bc2c30022027c165801f006a006c2ff806b17d2083c30b801702ae078406b401b813e00d422a806f0fe2065200bc9e51406088c5004015801e005c00d8237002a088c10f89ee80370b1c0078017003e188c0354017802e0b0c0088be9123d005e1d8850f0a12005c60083dd00d5005e04c80ad19ca015c48b40138a3a0362008cc410007143401a8007002e000c0098031003e004400d8035005a010c00f80070ada047c4a88029048e2c3a00dc003006a005c0098031000e007c008856d0075004e01784c9006600d401784c90036000c41d8007002e02a400f856d0026010441a83871a05) (q (ReplayFast.packedGroup 3 0x2401a84ab184a00940e98207183a008a001c11b0003001461280050052307400480350006055c01580a5000e065c0004007800a00a40158003006a055c05281e116de007c30d814f1932004c0ca400180022a62002c0290036002c00380050012007c01a85df088e181c178800d07ce0ec42738c3f1932054c08a8156801b002400284470bbe002c006801f002210f41648165185609b40a9805b18660054078808c8023002400284470bbe006c0058007003e0b3c00884530956026c61f8097006e006403f80628023002400284470022002c00e89f706ae2fdc00b401d806a002400d82cf000a181c22380110016) (ReplayFast.packedGroup 0 0x290002003c0024001800a304c12d80030002001401481f316de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19910 : (runProg 6 (evenMask 217) (s19910,get4 s19910 0) p19910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  intro h16 h64 h78 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u122 := (R (R u126 (R (R (R Z3205 u110 110) u118 118) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3208 u110 110) u118 118) u125 125) 126) u128 128)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u126 (R u94 (R u93 Z1549 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1554 93) 94) 126)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s19910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5090 u78 78) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,Z6174,Z1042,Z1042⟩,(R u43 Z2247 43),Z3763⟩,⟨⟨Z185,(R Z5240 u90 90),Z185,Z185⟩,⟨Z1371,Z6902,Z1371,Z1371⟩,(R u113 Z2521 113),(R Z4262 u90 90)⟩,⟨⟨Z406,(R (R Z5437 u86 86) u90 90),Z406,Z406⟩,⟨Z1731,(R Z7205 u92 92),Z1731,Z1731⟩,(R (R u120 Z2891 120) u128 128),(R Z4761 u78 78)⟩,⟨⟨Z772,(R Z5637 u90 90),Z772,Z772⟩,⟨Z2054,Z7426,Z2054,Z2054⟩,Z3455,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,(R Z6312 u92 92),Z1111,Z1111⟩,(R u45 Z2297 45),Z3864⟩,⟨⟨Z244,Z5298,Z244,Z244⟩,⟨Z1419,(R Z6936 u92 92),Z1419,Z1419⟩,(R u113 Z2603 113),(R Z4360 u86 86)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5475 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u107 Z1828 107),(R Z7279 u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u107 Z3033 107),(R (R Z4803 u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5695,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u120 (R u102 Z2089 102) 120),Z7504,(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,Z3521,(R Z4973 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5160 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R Z6518 u118 118),Z1168,Z1168⟩,(R u45 Z2330 45),(R Z4064 u86 86)⟩,⟨⟨Z335,(R Z5335 u87 87),Z335,Z335⟩,⟨(R u94 (R u93 Z1493 93) 94),(R Z6972 u92 92),(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,Z2663,Z4490⟩,⟨⟨(R Z586 u16 16),(R (R Z5516 u87 87) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1886,(R Z7315 u16 16),Z1886,Z1886⟩,(R (R Z3260 u125 125) u128 128),Z4848⟩,⟨⟨Z971,(R Z5782 u96 96),Z971,Z971⟩,⟨(R Z2179 u58 58),(R Z7619 u118 118),(R Z2179 u58 58),(R Z2179 u58 58)⟩,Z3616,(R Z5018 u96 96)⟩⟩,⟨⟨⟨Z141,Z5207,Z141,Z141⟩,⟨Z1257,(R Z6783 u92 92),Z1257,Z1257⟩,(R (R Z2484 u110 110) u128 128),(R Z4166 u78 78)⟩,⟨⟨Z383,Z5407,Z383,Z383⟩,⟨Z1590,(R Z7055 u16 16),Z1590,Z1590⟩,(R (R (R Z2760 u38 38) u56 56) u62 62),Z4690⟩,⟨⟨(R u109 Z659 109),(R Z5580 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R Z7357 u16 16) u92 92),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,Z3375,(R (R Z4908 u78 78) u90 90)⟩,⟨⟨Z1001,Z6006,Z1001,Z1001⟩,(R u107 Z2229 107),Z3684,(R Z5061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5096 u78 78) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1064 u29 29),(R Z6236 u16 16),(R Z1064 u29 29),(R Z1064 u29 29)⟩,(R u43 Z2251 43),Z3795⟩,⟨⟨Z190,(R Z5246 u90 90),Z190,Z190⟩,⟨Z1401,(R Z6913 u118 118),Z1401,Z1401⟩,(R u49 Z2528 49),(R (R Z4320 u86 86) u90 90)⟩,⟨⟨(R u65 Z446 65),(R (R Z5444 u86 86) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u102 Z1768 102),(R Z7217 u92 92),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u126 (R u122 Z2978 122) 126),(R Z4769 u86 86)⟩,⟨⟨Z808,(R Z5644 u90 90),Z808,Z808⟩,⟨(R u102 Z2076 102),(R Z7445 u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z3463,Z4951⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5126 u78 78) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1151,Z6402,Z1151,Z1151⟩,(R u45 Z2301 45),Z3880⟩,⟨⟨(R u102 Z277 102),Z5306,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1423,(R Z6942 u118 118),Z1423,Z1423⟩,(R u113 Z2614 113),(R Z4398 u87 87)⟩,⟨⟨(R u43 Z531 43),(R Z5488 u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1841,(R Z7296 u16 16),Z1841,Z1841⟩,(R u107 Z3044 107),(R Z4810 u86 86)⟩,⟨⟨Z894,Z5706,Z894,Z894⟩,⟨Z2093,Z7567,Z2093,Z2093⟩,Z3540,(R (R Z4981 u90 90) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z5173 u78 78),Z87,Z87⟩,⟨Z1203,(R Z6715 u16 16),Z1203,Z1203⟩,(R u45 (R u43 Z2393 43) 45),Z4104⟩,⟨⟨(R Z351 u87 87),(R Z5347 u90 90),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u94 (R u93 Z1498 93) 94),(R Z6978 u118 118),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,(R u120 Z2672 120),Z4504⟩,⟨⟨(R Z590 u16 16),(R Z5527 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1890,(R (R Z7322 u16 16) u92 92),Z1890,Z1890⟩,(R u64 Z3271 64),(R Z4863 u96 96)⟩,⟨⟨(R Z985 u87 87),Z5806,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z2203 u110 110),(R Z7644 u92 92),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3632,Z5026⟩⟩,⟨⟨⟨Z161,(R Z5213 u86 86),Z161,Z161⟩,⟨(R Z1304 u90 90),Z6812,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u49 Z2495 49),(R Z4194 u86 86)⟩,⟨⟨Z388,(R (R (R Z5418 u86 86) u87 87) u90 90),Z388,Z388⟩,⟨(R u93 Z1611 93),(R Z7131 u92 92),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u120 Z2815 120),Z4708⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5593 u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2017,(R Z7401 u92 92),Z2017,Z2017⟩,Z3394,(R Z4916 u78 78)⟩,⟨⟨Z1016,Z6042,Z1016,Z1016⟩,(R u107 Z2234 107),Z3708,(R Z5067 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5102 u78 78) u87 87) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z6248 u16 16),Z1096,Z1096⟩,(R u107 Z2271 107),Z3825⟩,⟨⟨(R u1 Z200 1),Z5255,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1410 u92 92),(R Z6920 u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2552 113),(R (R Z4332 u86 86) u96 96)⟩,⟨⟨Z472,(R Z5451 u86 86),Z472,Z472⟩,⟨(R u102 Z1775 102),Z7230,(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R u122 (R Z2996 u90 90) 122),Z4781⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5667 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u120 Z2081 120),(R (R Z7449 u92 92) u118 118),(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3488,(R (R Z4956 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5135 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1159,Z6452,Z1159,Z1159⟩,(R u45 Z2310 45),(R Z4012 u96 96)⟩,⟨⟨Z308,(R Z5315 u86 86),Z308,Z308⟩,⟨Z1427,Z6960,Z1427,Z1427⟩,Z2628,(R (R Z4430 u90 90) u96 96)⟩,⟨⟨(R u107 Z548 107),(R Z5494 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1853,(R Z7301 u16 16),Z1853,Z1853⟩,(R u64 Z3070 64),(R Z4823 u87 87)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z5760 u96 96),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7575,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3570,(R Z4988 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5180 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1209,Z6758,Z1209,Z1209⟩,(R u109 (R u107 Z2419 107) 109),(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z360,Z5358,Z360,Z360⟩,⟨Z1572,(R (R Z6997 u92 92) u118 118),Z1572,Z1572⟩,(R u49 Z2682 49),(R Z4570 u96 96)⟩,⟨⟨Z613,(R (R Z5546 u87 87) u96 96),Z613,Z613⟩,⟨(R u109 Z1930 109),(R (R Z7328 u16 16) u118 118),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z3325,Z4891⟩,⟨⟨Z990,Z5838,Z990,Z990⟩,⟨(R u43 Z2214 43),Z7664,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3641,Z5044⟩⟩,⟨⟨⟨Z165,(R Z5219 u86 86),Z165,Z165⟩,⟨Z1321,(R Z6842 u92 92),Z1321,Z1321⟩,(R u113 Z2508 113),Z4218⟩,⟨⟨Z394,(R (R Z5424 u86 86) u87 87),Z394,Z394⟩,⟨(R u64 Z1632 64),(R (R Z7178 u16 16) u92 92),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u120 Z2821 120),(R Z4741 u96 96)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5610 u90 90) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2022,(R Z7413 u92 92),Z2022,Z2022⟩,Z3433,(R Z4924 u90 90)⟩,⟨⟨Z1027,(R Z6062 u92 92),Z1027,Z1027⟩,(R u107 Z2239 107),Z3716,(R (R Z5073 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5110 u78 78) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,Z6300,Z1102,Z1102⟩,(R u107 Z2275 107),Z3859⟩,⟨⟨(R u65 Z226 65),(R Z5272 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1415,(R (R Z6928 u16 16) u118 118),Z1415,Z1415⟩,(R u49 Z2576 49),(R Z4348 u86 86)⟩,⟨⟨Z500,(R (R Z5467 u86 86) u96 96),Z500,Z500⟩,⟨(R u107 Z1815 107),(R Z7249 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u43 Z3009 43),Z4798⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5677,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u120 Z2085 120),(R Z7483 u118 118),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3498,(R Z4961 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5151 u78 78) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1164,Z6470,Z1164,Z1164⟩,(R u109 Z2322 109),Z4032⟩,⟨⟨Z323,(R Z5322 u86 86),Z323,Z323⟩,⟨Z1431,Z6966,Z1431,Z1431⟩,(R Z2653 u56 56),(R Z4452 u90 90)⟩,⟨⟨(R u107 Z557 107),(R Z5502 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1879,(R Z7307 u16 16),Z1879,Z1879⟩,Z3211,(R Z4837 u90 90)⟩,⟨⟨Z936,(R Z5774 u96 96),Z936,Z936⟩,⟨Z2155,(R Z7590 u92 92),Z2155,Z2155⟩,Z3585,Z4999⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5191 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1218,(R Z6767 u16 16),Z1218,Z1218⟩,(R u64 Z2452 64),(R Z4142 u78 78)⟩,⟨⟨(R Z379 u16 16),(R Z5377 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1580,(R Z7031 u118 118),Z1580,Z1580⟩,(R u113 Z2720 113),(R Z4588 u96 96)⟩,⟨⟨(R Z617 u92 92),(R Z5572 u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u102 Z1976 102),(R (R Z7343 u16 16) u92 92),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z3351,Z4902⟩,⟨⟨Z997,Z5854,Z997,Z997⟩,⟨(R u43 Z2225 43),(R Z7742 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3660,Z5055⟩⟩,⟨⟨⟨Z176,(R Z5232 u87 87),Z176,Z176⟩,⟨(R (R Z1333 u30 30) u58 58),Z6869,(R (R Z1333 u30 30) u58 58),(R (R Z1333 u30 30) u58 58)⟩,(R u113 Z2514 113),Z4236⟩,⟨⟨Z399,(R (R Z5430 u86 86) u87 87),Z399,Z399⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7190,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2885 120),(R (R Z4753 u78 78) u86 86)⟩,⟨⟨(R Z748 u16 16),(R (R Z5616 u90 90) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2044,(R Z7419 u118 118),Z2044,Z2044⟩,Z3439,Z4932⟩,⟨⟨(R Z1036 u92 92),Z6120,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u43 Z2243 43),Z3759,(R Z5085 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5092 u78 78) u86 86) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1045,(R Z6218 u118 118),Z1045,Z1045⟩,(R u43 Z2248 43),Z3764⟩,⟨⟨Z186,(R Z5241 u90 90),Z186,Z186⟩,⟨Z1383,Z6904,Z1383,Z1383⟩,(R u49 Z2523 49),(R Z4274 u96 96)⟩,⟨⟨(R u1 Z414 1),(R (R Z5438 u86 86) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1752 u38 38),Z7207,(R Z1752 u38 38),(R Z1752 u38 38)⟩,(R (R u120 (R Z2892 u118 118) 120) u128 128),(R Z4763 u78 78)⟩,⟨⟨Z773,(R Z5638 u90 90),Z773,Z773⟩,⟨Z2056,(R Z7430 u118 118),Z2056,Z2056⟩,Z3458,Z4940⟩⟩,⟨⟨⟨Z35,(R (R Z5120 u78 78) u90 90),Z35,Z35⟩,⟨Z1114,(R Z6334 u118 118),Z1114,Z1114⟩,(R u45 Z2298 45),Z3866⟩,⟨⟨Z247,Z5300,Z247,Z247⟩,⟨Z1420,Z6938,Z1420,Z1420⟩,(R u113 Z2604 113),(R Z4366 u86 86)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5476 u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1833,(R Z7293 u16 16),Z1833,Z1833⟩,(R u107 Z3035 107),(R Z4804 u86 86)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5697,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z2090 102),Z7509,(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z3524,(R Z4974 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5162 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,(R Z6520 u118 118),Z1173,Z1173⟩,(R u45 Z2333 45),(R Z4082 u96 96)⟩,⟨⟨Z341,(R Z5339 u87 87),Z341,Z341⟩,⟨(R u94 (R u93 Z1494 93) 94),Z6974,(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,(R u120 Z2666 120),Z4494⟩,⟨⟨(R Z587 u16 16),(R (R Z5518 u87 87) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1887,(R (R Z7316 u16 16) u118 118),Z1887,Z1887⟩,(R (R Z3261 u125 125) u128 128),(R Z4859 u96 96)⟩,⟨⟨Z982,(R Z5787 u96 96),Z982,Z982⟩,⟨(R u122 Z2195 122),(R Z7627 u118 118),(R u122 Z2195 122),(R u122 Z2195 122)⟩,Z3618,(R Z5020 u96 96)⟩⟩,⟨⟨⟨Z158,(R (R Z5208 u86 86) u87 87),Z158,Z158⟩,⟨Z1258,Z6787,Z1258,Z1258⟩,(R (R Z2485 u110 110) u128 128),(R Z4170 u78 78)⟩,⟨⟨Z384,Z5409,Z384,Z384⟩,⟨Z1591,(R Z7072 u92 92),Z1591,Z1591⟩,Z2787,Z4698⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5585 u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R Z7358 u16 16) u92 92) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,Z3385,(R Z4909 u78 78)⟩,⟨⟨Z1003,Z6008,Z1003,Z1003⟩,(R u107 Z2230 107),Z3686,(R (R Z5063 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5097 u78 78) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1068 u29 29),(R Z6242 u16 16),(R Z1068 u29 29),(R Z1068 u29 29)⟩,(R u43 Z2252 43),Z3797⟩,⟨⟨Z192,(R Z5248 u96 96),Z192,Z192⟩,⟨(R Z1407 u92 92),(R Z6917 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2529 49),(R Z4322 u86 86)⟩,⟨⟨Z455,(R Z5445 u86 86),Z455,Z455⟩,⟨(R u102 Z1769 102),(R Z7223 u118 118),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u126 (R u122 Z2983 122) 126),(R Z4774 u96 96)⟩,⟨⟨Z810,(R Z5646 u90 90),Z810,Z810⟩,⟨(R u102 Z2077 102),(R Z7446 u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3464,(R (R Z4952 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5128 u78 78) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1153,Z6404,Z1153,Z1153⟩,(R u45 Z2306 45),Z3881⟩,⟨⟨(R u102 Z286 102),Z5311,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1424,Z6943,Z1424,Z1424⟩,(R u113 Z2616 113),(R Z4402 u87 87)⟩,⟨⟨(R u107 Z542 107),(R Z5489 u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1847,(R (R Z7297 u16 16) u92 92),Z1847,Z1847⟩,(R u107 Z3045 107),(R Z4812 u86 86)⟩,⟨⟨Z905,(R Z5754 u96 96),Z905,Z905⟩,⟨(R u120 Z2094 120),(R Z7568 u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3542,(R Z4982 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5175 u78 78),Z88,Z88⟩,⟨Z1204,Z6719,Z1204,Z1204⟩,(R u45 (R u43 Z2394 43) 45),Z4118⟩,⟨⟨(R Z352 u87 87),(R Z5349 u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 (R u93 Z1500 93) 94),(R Z6988 u118 118),(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,(R u120 Z2673 120),Z4512⟩,⟨⟨(R Z591 u16 16),(R Z5529 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7325 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u64 Z3274 64),(R Z4865 u96 96)⟩,⟨⟨Z986,Z5808,Z986,Z986⟩,⟨(R u43 Z2211 43),(R Z7646 u92 92),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3633,Z5028⟩⟩,⟨⟨⟨Z162,(R Z5215 u86 86),Z162,Z162⟩,⟨Z1309,(R Z6819 u92 92),Z1309,Z1309⟩,(R u49 Z2505 49),(R Z4196 u86 86)⟩,⟨⟨Z390,(R (R Z5419 u86 86) u87 87),Z390,Z390⟩,⟨(R u93 Z1614 93),(R Z7173 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u120 Z2816 120),Z4726⟩,⟨⟨(R Z693 u16 16),(R Z5595 u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2018,Z7405,Z2018,Z2018⟩,Z3395,(R Z4918 u78 78)⟩,⟨⟨Z1019,Z6044,Z1019,Z1019⟩,(R u107 Z2236 107),Z3710,(R Z5068 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5105 u78 78) u87 87) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R Z6252 u16 16),Z1098,Z1098⟩,(R u107 Z2272 107),Z3830⟩,⟨⟨(R u1 Z206 1),Z5257,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1411 u92 92),(R (R Z6922 u16 16) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u122 (R u113 Z2556 113) 122),(R Z4334 u86 86)⟩,⟨⟨Z475,(R Z5453 u86 86),Z475,Z475⟩,⟨Z1781,(R Z7234 u118 118),Z1781,Z1781⟩,Z2999,(R Z4784 u86 86)⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5669 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2082,(R Z7450 u92 92),Z2082,Z2082⟩,Z3489,(R Z4957 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5137 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R Z6454 u92 92),Z1160,Z1160⟩,(R u45 Z2311 45),Z4026⟩,⟨⟨Z309,(R (R Z5317 u86 86) u96 96),Z309,Z309⟩,⟨Z1428,(R Z6961 u92 92),Z1428,Z1428⟩,Z2648,(R (R Z4432 u90 90) u96 96)⟩,⟨⟨(R u107 Z551 107),(R Z5496 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1856,(R Z7302 u16 16),Z1856,Z1856⟩,(R Z3076 u58 58),(R Z4825 u87 87)⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5768 u96 96),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7578 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3572,(R Z4990 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5182 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1212,(R Z6764 u16 16),Z1212,Z1212⟩,(R u109 (R u107 Z2420 107) 109),(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R Z374 u16 16),Z5360,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1577,(R Z7012 u118 118),Z1577,Z1577⟩,(R u49 Z2688 49),(R Z4578 u96 96)⟩,⟨⟨(R Z614 u92 92),(R (R Z5548 u87 87) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u109 Z1936 109),(R (R Z7333 u16 16) u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z3327,Z4893⟩,⟨⟨Z991,Z5844,Z991,Z991⟩,⟨(R u43 Z2218 43),Z7675,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3653,Z5046⟩⟩,⟨⟨⟨Z166,(R Z5221 u86 86),Z166,Z166⟩,⟨(R Z1328 u30 30),(R (R Z6844 u92 92) u118 118),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u113 Z2511 113),Z4226⟩,⟨⟨Z395,(R (R Z5425 u86 86) u87 87),Z395,Z395⟩,⟨(R u64 Z1634 64),(R Z7180 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R Z2839 u87 87),Z4748⟩,⟨⟨Z724,(R (R Z5611 u90 90) u96 96),Z724,Z724⟩,⟨Z2032,Z7415,Z2032,Z2032⟩,Z3434,Z4925⟩,⟨⟨Z1028,(R Z6064 u92 92),Z1028,Z1028⟩,(R u107 Z2240 107),Z3719,(R Z5076 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5112 u78 78) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z6302,Z1105,Z1105⟩,(R u107 Z2276 107),Z3860⟩,⟨⟨(R u65 Z227 65),(R Z5274 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1416,Z6933,Z1416,Z1416⟩,(R u49 Z2579 49),(R Z4350 u86 86)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5468 u86 86) u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u107 Z1818 107),(R Z7251 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u43 Z3018 43),(R (R Z4799 u86 86) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5688,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z2086 102),Z7489,(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z3500,(R Z4963 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5152 u78 78) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,(R Z6478 u118 118),Z1165,Z1165⟩,(R u109 Z2324 109),Z4046⟩,⟨⟨Z328,(R Z5324 u86 86),Z328,Z328⟩,⟨Z1432,(R Z6967 u118 118),Z1432,Z1432⟩,(R Z2654 u56 56),(R Z4466 u90 90)⟩,⟨⟨(R u107 Z558 107),(R Z5507 u86 86),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1882,(R Z7308 u16 16),Z1882,Z1882⟩,(R u64 Z3220 64),(R Z4839 u96 96)⟩,⟨⟨Z941,(R Z5776 u96 96),Z941,Z941⟩,⟨(R Z2176 u58 58),(R Z7592 u92 92),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3613,Z5001⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5193 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u120 Z1246 120),(R Z6773 u16 16),(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R Z2457 u16 16),(R Z4144 u78 78)⟩,⟨⟨Z380,(R Z5379 u96 96),Z380,Z380⟩,⟨Z1581,Z7047,Z1581,Z1581⟩,(R u113 Z2726 113),Z4650⟩,⟨⟨Z618,(R Z5574 u87 87),Z618,Z618⟩,⟨(R u102 Z1982 102),(R (R Z7349 u16 16) u118 118),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z3353,(R Z4904 u78 78)⟩,⟨⟨Z998,Z5856,Z998,Z998⟩,⟨(R u107 Z2226 107),(R (R Z7750 u92 92) u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3680,(R (R Z5058 u78 78) u86 86)⟩⟩,⟨⟨⟨Z178,(R Z5235 u90 90),Z178,Z178⟩,⟨Z1360,(R Z6870 u118 118),Z1360,Z1360⟩,(R u113 Z2515 113),Z4242⟩,⟨⟨Z402,(R (R (R Z5433 u86 86) u90 90) u96 96),Z402,Z402⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7192 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R Z749 u16 16),(R Z5622 u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2046,Z7420,Z2046,Z2046⟩,Z3451,Z4934⟩,⟨⟨(R Z1037 u92 92),Z6122,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u43 Z2244 43),Z3760,(R Z5087 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5093 u78 78) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z6220 u118 118),Z1046,Z1046⟩,(R u43 Z2249 43),Z3773⟩,⟨⟨Z187,(R Z5242 u90 90),Z187,Z187⟩,⟨Z1385,Z6905,Z1385,Z1385⟩,(R u49 Z2525 49),Z4290⟩,⟨⟨(R u65 Z437 65),(R (R Z5440 u86 86) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1754 u38 38),Z7215,(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u122 (R u113 Z2928 113) 122),(R Z4765 u78 78)⟩,⟨⟨Z774,(R Z5640 u90 90),Z774,Z774⟩,⟨Z2058,Z7438,Z2058,Z2058⟩,Z3460,(R Z4942 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5122 u78 78) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1149,(R Z6336 u118 118),Z1149,Z1149⟩,(R u45 Z2299 45),Z3868⟩,⟨⟨Z261,Z5302,Z261,Z261⟩,⟨Z1421,Z6940,Z1421,Z1421⟩,(R u113 Z2605 113),(R Z4368 u86 86)⟩,⟨⟨(R u43 Z519 43),(R Z5478 u86 86),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1837,(R Z7294 u16 16),Z1837,Z1837⟩,(R u107 Z3037 107),(R Z4806 u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5699,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u120 (R u102 Z2091 102) 120),(R Z7523 u92 92),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,Z3536,(R Z4976 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5164 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R (R Z6554 u92 92) u118 118),Z1201,Z1201⟩,(R u45 Z2336 45),(R Z4084 u96 96)⟩,⟨⟨(R Z349 u87 87),(R (R Z5342 u90 90) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u93 Z1495 93) 94),Z6975,(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,(R u120 Z2667 120),Z4496⟩,⟨⟨(R Z588 u16 16),(R (R Z5520 u87 87) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1888,(R Z7320 u16 16),Z1888,Z1888⟩,(R Z3262 u128 128),(R Z4861 u96 96)⟩,⟨⟨(R Z983 u87 87),Z5802,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u122 Z2197 122),(R Z7633 u92 92),(R u122 Z2197 122),(R u122 Z2197 122)⟩,Z3619,Z5023⟩⟩,⟨⟨⟨Z159,(R Z5210 u86 86),Z159,Z159⟩,⟨Z1270,Z6800,Z1270,Z1270⟩,(R Z2486 u128 128),(R Z4178 u78 78)⟩,⟨⟨Z385,Z5411,Z385,Z385⟩,⟨Z1592,Z7083,Z1592,Z1592⟩,Z2807,Z4700⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5588 u90 90) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R Z7379 u16 16) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,Z3388,(R (R Z4911 u78 78) u96 96)⟩,⟨⟨Z1004,Z6034,Z1004,Z1004⟩,(R u107 Z2232 107),Z3688,(R Z5064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5099 u78 78) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1088 93),(R Z6244 u16 16),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u107 Z2269 107),Z3813⟩,⟨⟨Z193,Z5252,Z193,Z193⟩,⟨(R Z1408 u92 92),(R Z6918 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u122 (R u113 Z2550 113) 122),(R Z4324 u86 86)⟩,⟨⟨Z459,(R Z5447 u86 86),Z459,Z459⟩,⟨(R u102 Z1770 102),Z7227,(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u126 (R u122 Z2984 122) 126),Z4778⟩,⟨⟨Z812,(R Z5651 u90 90),Z812,Z812⟩,⟨(R u120 (R u102 Z2078 102) 120),(R Z7447 u92 92),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,Z3465,(R (R Z4953 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5132 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R Z6436 u118 118),Z1155,Z1155⟩,(R u45 Z2308 45),Z3884⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5313 u86 86) u87 87),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1425,(R Z6949 u92 92),Z1425,Z1425⟩,(R u113 Z2617 113),(R Z4410 u87 87)⟩,⟨⟨(R u107 Z545 107),(R Z5491 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1849,(R Z7299 u16 16),Z1849,Z1849⟩,Z3047,(R (R Z4816 u87 87) u96 96)⟩,⟨⟨Z906,(R Z5755 u96 96),Z906,Z906⟩,⟨(R u120 Z2095 120),Z7570,(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z3564,(R Z4984 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5177 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1206,(R Z6721 u92 92),Z1206,Z1206⟩,(R u45 (R u43 Z2395 43) 45),Z4120⟩,⟨⟨Z353,(R Z5351 u90 90),Z353,Z353⟩,⟨(R u93 Z1506 93),(R Z6994 u92 92),(R u93 Z1506 93),(R u93 Z1506 93)⟩,Z2674,(R Z4566 u96 96)⟩,⟨⟨Z602,(R Z5531 u87 87),Z602,Z602⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7326 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u64 Z3283 64),(R Z4867 u96 96)⟩,⟨⟨(R Z988 u87 87),Z5810,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z2212 43),(R (R Z7648 u92 92) u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3635,Z5036⟩⟩,⟨⟨⟨Z163,(R Z5216 u86 86),Z163,Z163⟩,⟨Z1310,Z6821,Z1310,Z1310⟩,(R u113 Z2506 113),(R Z4202 u90 90)⟩,⟨⟨Z391,(R (R (R Z5421 u86 86) u87 87) u96 96),Z391,Z391⟩,⟨Z1617,(R Z7175 u16 16),Z1617,Z1617⟩,(R u120 Z2818 120),Z4728⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5597 u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2020,Z7411,Z2020,Z2020⟩,Z3399,(R Z4920 u78 78)⟩,⟨⟨Z1021,Z6052,Z1021,Z1021⟩,(R u107 Z2237 107),Z3713,(R Z5070 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5108 u78 78) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,(R (R Z6278 u16 16) u118 118),Z1099,Z1099⟩,(R u107 Z2273 107),Z3854⟩,⟨⟨(R u65 Z221 65),(R Z5268 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z6925 u16 16),Z1412,Z1412⟩,(R u122 (R u113 Z2557 113) 122),(R Z4336 u86 86)⟩,⟨⟨Z478,(R (R Z5464 u86 86) u96 96),Z478,Z478⟩,⟨Z1784,Z7242,Z1784,Z1784⟩,(R u43 Z3002 43),(R Z4789 u96 96)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5671 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u120 Z2083 120),(R Z7464 u118 118),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z3491,(R Z4959 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5148 u78 78) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1162,(R Z6456 u92 92),Z1162,Z1162⟩,(R u109 Z2319 109),Z4028⟩,⟨⟨Z310,(R Z5318 u86 86),Z310,Z310⟩,⟨Z1429,Z6963,Z1429,Z1429⟩,(R Z2651 u56 56),(R Z4446 u90 90)⟩,⟨⟨(R u107 Z554 107),(R Z5498 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1859,(R (R Z7303 u16 16) u118 118),Z1859,Z1859⟩,(R u122 Z3080 122),(R (R Z4828 u90 90) u96 96)⟩,⟨⟨(R Z932 u86 86),(R Z5771 u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7584 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3575,(R Z4992 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5184 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1213,(R Z6765 u16 16),Z1213,Z1213⟩,(R u109 (R u107 Z2421 107) 109),(R (R Z4134 u78 78) u87 87)⟩,⟨⟨(R Z377 u16 16),Z5362,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1578,(R Z7023 u118 118),Z1578,Z1578⟩,(R u49 Z2694 49),(R Z4580 u96 96)⟩,⟨⟨(R Z615 u92 92),(R (R Z5550 u87 87) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u102 Z1970 102),(R Z7338 u16 16),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3337,Z4895⟩,⟨⟨Z993,Z5846,Z993,Z993⟩,⟨(R u43 Z2223 43),(R Z7691 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3654,Z5048⟩⟩,⟨⟨⟨Z167,(R Z5229 u87 87),Z167,Z167⟩,⟨(R (R Z1330 u30 30) u58 58),Z6857,(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,(R u113 Z2512 113),Z4230⟩,⟨⟨Z396,(R (R Z5426 u86 86) u87 87),Z396,Z396⟩,⟨(R u64 Z1643 64),(R (R Z7184 u16 16) u118 118),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u120 Z2872 120),Z4750⟩,⟨⟨(R Z746 u16 16),(R (R Z5612 u90 90) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2041,Z7417,Z2041,Z2041⟩,Z3436,(R Z4927 u96 96)⟩,⟨⟨Z1031,(R Z6086 u118 118),Z1031,Z1031⟩,(R u107 Z2241 107),Z3756,(R (R Z5078 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5114 u78 78) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z6304,Z1107,Z1107⟩,(R u107 Z2277 107),Z3861⟩,⟨⟨(R u65 Z232 65),(R Z5276 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1417,Z6934,Z1417,Z1417⟩,(R u49 Z2588 49),(R Z4352 u86 86)⟩,⟨⟨(R Z507 u78 78),(R (R Z5470 u86 86) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z7253 u92 92) u118 118),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u107 Z3028 107),(R (R Z4800 u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5690,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u120 (R u102 Z2087 102) 120),(R Z7491 u92 92),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,Z3506,(R Z4965 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5154 u78 78) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1166,(R Z6480 u118 118),Z1166,Z1166⟩,(R u109 Z2326 109),Z4048⟩,⟨⟨Z331,(R Z5326 u86 86),Z331,Z331⟩,⟨Z1433,Z6968,Z1433,Z1433⟩,(R u120 Z2659 120),(R Z4468 u90 90)⟩,⟨⟨Z565,(R (R (R Z5511 u87 87) u90 90) u96 96),Z565,Z565⟩,⟨Z1884,(R Z7309 u16 16),Z1884,Z1884⟩,Z3237,Z4844⟩,⟨⟨Z959,(R Z5778 u96 96),Z959,Z959⟩,⟨Z2177,(R (R Z7593 u92 92) u118 118),Z2177,Z2177⟩,Z3614,(R Z5015 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5198 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z6774 u16 16),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,(R (R Z2482 u110 110) u128 128),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z381,(R Z5381 u96 96),Z381,Z381⟩,⟨Z1582,(R Z7053 u16 16),Z1582,Z1582⟩,(R (R Z2731 u118 118) u125 125),Z4674⟩,⟨⟨(R u45 Z622 45),(R Z5576 u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R Z7354 u16 16) u92 92),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,Z3357,(R (R Z4906 u78 78) u86 86)⟩,⟨⟨Z999,Z5861,Z999,Z999⟩,⟨(R u107 Z2227 107),(R (R Z7759 u92 92) u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3682,(R (R Z5059 u78 78) u87 87)⟩⟩,⟨⟨⟨Z181,(R (R Z5237 u90 90) u96 96),Z181,Z181⟩,⟨Z1362,Z6871,Z1362,Z1362⟩,(R u113 Z2517 113),Z4250⟩,⟨⟨Z404,(R (R Z5434 u86 86) u90 90),Z404,Z404⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7196,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R Z4758 u78 78) u96 96)⟩,⟨⟨Z750,(R Z5624 u90 90),Z750,Z750⟩,⟨Z2047,Z7423,Z2047,Z2047⟩,Z3452,Z4936⟩,⟨⟨(R Z1040 u92 92),(R Z6170 u16 16),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u43 Z2245 43),Z3761,(R (R (R Z5088 u78 78) u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5095 u78 78) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1063 u29 29),(R Z6234 u16 16),(R Z1063 u29 29),(R Z1063 u29 29)⟩,(R u43 Z2250 43),Z3794⟩,⟨⟨Z189,(R Z5244 u90 90),Z189,Z189⟩,⟨Z1400,Z6909,Z1400,Z1400⟩,(R u49 Z2526 49),(R (R Z4318 u86 86) u90 90)⟩,⟨⟨(R u65 Z440 65),(R (R Z5442 u86 86) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1756 u38 38),Z7216,(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u126 (R u122 Z2973 122) 126),(R Z4767 u78 78)⟩,⟨⟨Z776,(R Z5642 u90 90),Z776,Z776⟩,⟨Z2067,(R Z7440 u118 118),Z2067,Z2067⟩,Z3462,Z4949⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5124 u78 78) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1150,Z6354,Z1150,Z1150⟩,(R u45 Z2300 45),Z3875⟩,⟨⟨(R Z269 u38 38),Z5304,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1422,Z6941,Z1422,Z1422⟩,(R u113 Z2613 113),(R (R Z4382 u87 87) u96 96)⟩,⟨⟨(R u43 Z522 43),(R Z5480 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1840,(R Z7295 u16 16),Z1840,Z1840⟩,(R u107 Z3042 107),(R Z4808 u86 86)⟩,⟨⟨Z883,Z5701,Z883,Z883⟩,⟨(R u120 Z2092 120),(R (R Z7527 u92 92) u118 118),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3539,(R Z4979 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5172 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1202,(R (R Z6556 u92 92) u118 118),Z1202,Z1202⟩,(R u45 (R u43 Z2383 43) 45),Z4102⟩,⟨⟨(R Z350 u87 87),(R Z5346 u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R u93 Z1497 93) 94),Z6977,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,(R u120 Z2671 120),Z4502⟩,⟨⟨Z589,(R (R Z5522 u87 87) u96 96),Z589,Z589⟩,⟨Z1889,(R Z7321 u16 16),Z1889,Z1889⟩,(R u64 Z3270 64),(R Z4862 u96 96)⟩,⟨⟨(R Z984 u87 87),Z5804,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u122 Z2201 122),(R Z7639 u118 118),(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3620,Z5024⟩⟩,⟨⟨⟨Z160,(R (R Z5212 u86 86) u96 96),Z160,Z160⟩,⟨(R u93 Z1292 93),(R Z6808 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2490 49),(R Z4186 u78 78)⟩,⟨⟨Z387,Z5416,Z387,Z387⟩,⟨(R u93 Z1610 93),(R Z7097 u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R Z2810 u56 56),Z4706⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5592 u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2006,(R (R Z7388 u16 16) u118 118),Z2006,Z2006⟩,Z3393,(R Z4914 u78 78)⟩,⟨⟨Z1009,(R Z6040 u16 16),Z1009,Z1009⟩,(R u107 Z2233 107),Z3707,(R Z5066 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5101 u78 78) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z6246 u16 16),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u107 Z2270 107),Z3823⟩,⟨⟨(R u1 Z195 1),Z5253,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1409 u92 92),(R Z6919 u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2551 113),(R (R Z4330 u86 86) u96 96)⟩,⟨⟨Z471,(R Z5449 u86 86),Z471,Z471⟩,⟨Z1772,(R Z7228 u92 92),Z1772,Z1772⟩,(R u126 (R u122 Z2989 122) 126),Z4779⟩,⟨⟨Z821,(R Z5666 u96 96),Z821,Z821⟩,⟨(R u102 Z2079 102),(R Z7448 u92 92),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z3467,(R Z4954 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5133 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1156,Z6450,Z1156,Z1156⟩,(R u45 Z2309 45),(R Z4010 u96 96)⟩,⟨⟨Z300,(R (R Z5314 u86 86) u90 90),Z300,Z300⟩,⟨Z1426,Z6959,Z1426,Z1426⟩,Z2626,(R Z4422 u90 90)⟩,⟨⟨(R u107 Z547 107),(R Z5493 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1850,(R Z7300 u16 16),Z1850,Z1850⟩,Z3052,(R Z4821 u87 87)⟩,⟨⟨Z907,(R Z5758 u96 96),Z907,Z907⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7574 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3569,(R Z4986 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5178 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1207,Z6742,Z1207,Z1207⟩,(R u109 (R u107 Z2409 107) 109),(R Z4122 u78 78)⟩,⟨⟨Z354,(R Z5353 u96 96),Z354,Z354⟩,⟨(R (R u93 Z1518 93) u125 125),(R Z6996 u92 92),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,Z2678,(R Z4568 u96 96)⟩,⟨⟨(R Z612 u92 92),(R (R Z5545 u87 87) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7327 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z3317,Z4889⟩,⟨⟨Z989,Z5815,Z989,Z989⟩,⟨(R u43 Z2213 43),(R Z7663 u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3639,Z5042⟩⟩,⟨⟨⟨Z164,(R Z5217 u86 86),Z164,Z164⟩,⟨Z1315,Z6823,Z1315,Z1315⟩,(R u113 Z2507 113),(R Z4214 u96 96)⟩,⟨⟨Z393,(R (R Z5422 u86 86) u87 87),Z393,Z393⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z7177 u16 16),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u120 Z2819 120),(R Z4736 u86 86)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5608 u90 90) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2021,Z7412,Z2021,Z2021⟩,Z3432,(R Z4922 u86 86)⟩,⟨⟨Z1022,Z6054,Z1022,Z1022⟩,(R u107 Z2238 107),Z3715,(R Z5072 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5109 u78 78) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R Z6280 u16 16) u118 118),Z1101,Z1101⟩,(R u107 Z2274 107),Z3858⟩,⟨⟨(R u65 Z225 65),(R Z5271 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1414,(R Z6927 u16 16),Z1414,Z1414⟩,(R u113 Z2558 113),(R Z4346 u86 86)⟩,⟨⟨Z489,(R (R Z5466 u86 86) u96 96),Z489,Z489⟩,⟨(R u43 Z1789 43),(R Z7244 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u43 Z3005 43),Z4794⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z5673,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z2084,(R Z7475 u118 118),Z2084,Z2084⟩,Z3495,(R Z4960 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5150 u78 78) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1163,Z6462,Z1163,Z1163⟩,(R u109 Z2321 109),Z4030⟩,⟨⟨Z320,(R Z5321 u86 86),Z320,Z320⟩,⟨Z1430,Z6965,Z1430,Z1430⟩,Z2652,(R Z4450 u90 90)⟩,⟨⟨(R u107 Z556 107),(R Z5500 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1862,(R Z7304 u16 16),Z1862,Z1862⟩,(R (R Z3103 u92 92) u128 128),(R Z4835 u90 90)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5773 u96 96),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7589 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3582,Z4997⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5186 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1215,(R Z6766 u16 16),Z1215,Z1215⟩,Z2435,(R (R Z4138 u78 78) u90 90)⟩,⟨⟨(R Z378 u16 16),(R Z5376 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1579,(R Z7027 u118 118),Z1579,Z1579⟩,(R u113 Z2719 113),(R Z4586 u96 96)⟩,⟨⟨(R Z616 u92 92),(R Z5571 u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u102 Z1973 102),(R (R Z7339 u16 16) u118 118),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z3339,Z4897⟩,⟨⟨Z995,Z5851,Z995,Z995⟩,⟨(R u43 Z2224 43),(R (R Z7693 u92 92) u118 118),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3656,Z5050⟩⟩,⟨⟨⟨Z172,(R Z5230 u87 87),Z172,Z172⟩,⟨(R (R Z1332 u30 30) u58 58),Z6863,(R (R Z1332 u30 30) u58 58),(R (R Z1332 u30 30) u58 58)⟩,(R u113 Z2513 113),Z4234⟩,⟨⟨Z398,(R (R Z5428 u86 86) u87 87),Z398,Z398⟩,⟨(R (R Z1646 u16 16) u30 30),Z7189,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u120 Z2873 120),(R Z4751 u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R Z5614 u90 90) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2043,Z7418,Z2043,Z2043⟩,Z3437,Z4931⟩,⟨⟨Z1034,(R Z6088 u118 118),Z1034,Z1034⟩,Z2242,Z3758,(R Z5083 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5115 u78 78) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z6310 u92 92),Z1108,Z1108⟩,(R u107 Z2278 107),Z3863⟩,⟨⟨(R u65 Z239 65),Z5280,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1418,Z6935,Z1418,Z1418⟩,(R u113 Z2602 113),(R Z4358 u86 86)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5472 u86 86) u96 96),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u107 Z1827 107),Z7266,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u107 Z3031 107),(R Z4801 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5693,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z2088 102),(R Z7502 u92 92),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z3517,(R (R Z4966 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5156 u78 78) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z6482,Z1167,Z1167⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z4062 u86 86)⟩,⟨⟨Z333,(R (R Z5330 u87 87) u96 96),Z333,Z333⟩,⟨Z1438,Z6971,Z1438,Z1438⟩,(R u120 Z2660 120),(R Z4474 u96 96)⟩,⟨⟨Z579,(R (R Z5515 u87 87) u90 90),Z579,Z579⟩,⟨Z1885,(R (R Z7310 u16 16) u92 92),Z1885,Z1885⟩,(R (R Z3258 u125 125) u128 128),Z4846⟩,⟨⟨Z960,(R Z5780 u96 96),Z960,Z960⟩,⟨(R Z2178 u58 58),(R Z7608 u118 118),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3615,(R Z5016 u96 96)⟩⟩,⟨⟨⟨Z139,Z5203,Z139,Z139⟩,⟨Z1254,(R (R Z6775 u16 16) u118 118),Z1254,Z1254⟩,(R Z2483 u110 110),(R Z4162 u78 78)⟩,⟨⟨Z382,Z5403,Z382,Z382⟩,⟨Z1589,(R Z7054 u16 16),Z1589,Z1589⟩,(R (R (R Z2755 u38 38) u56 56) u62 62),Z4676⟩,⟨⟨(R u109 Z657 109),(R Z5578 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R Z7356 u16 16) u92 92),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,Z3359,(R (R Z4907 u78 78) u87 87)⟩,⟨⟨Z1000,Z5867,Z1000,Z1000⟩,(R u107 Z2228 107),Z3683,(R (R Z5060 u78 78) u90 90)⟩⟩,⟨⟨⟨Z184,(R Z5238 u90 90),Z184,Z184⟩,⟨Z1367,(R Z6901 u16 16),Z1367,Z1367⟩,(R u113 Z2518 113),Z4252⟩,⟨⟨Z405,(R (R Z5436 u86 86) u90 90),Z405,Z405⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7198 u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R u120 (R Z2890 u118 118) 120) u128 128),(R Z4759 u78 78)⟩,⟨⟨Z758,(R Z5635 u90 90),Z758,Z758⟩,⟨Z2049,(R Z7424 u92 92),Z2049,Z2049⟩,Z3454,(R Z4937 u86 86)⟩,⟨⟨(R Z1041 u92 92),(R Z6172 u16 16),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u43 Z2246 43),Z3762,(R (R (R Z5089 u78 78) u86 86) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19910 ok19910)
