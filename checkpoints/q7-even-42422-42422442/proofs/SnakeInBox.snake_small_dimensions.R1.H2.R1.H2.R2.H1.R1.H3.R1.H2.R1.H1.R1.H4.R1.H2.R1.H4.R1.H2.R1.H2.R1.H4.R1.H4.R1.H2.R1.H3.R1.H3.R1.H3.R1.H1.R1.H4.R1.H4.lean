import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s28690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 57349) (lf 57349)) (node (lf 2080612369) (lf 105559559266368) (lf 2080612369) (lf 2080612369)) (node (lf 35738221977629) (lf 7822230227550390878248) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007691) (lf 639588116121894924) (lf 1007691) (lf 1007691))) (node (node (lf 110510650499207) (lf 3522871) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 783705508053106704) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 837769594302578742) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 7674593222366639472676) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 3211631) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 7527136356769936703512) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 116556286394452) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 1071960072789655600) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108257235091) (lf 878297595452440606) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058213) (lf 1080969471201902620) (lf 12685058213) (lf 12685058213)) (node (lf 114912724066449) (lf 950363986388828202) (lf 114912724066449) (lf 114912724066449)) (lf 66528306159669))) (node (node (node (lf 1335435) (lf 3522841) (lf 1335435) (lf 1335435)) (node (lf 6509764625) (lf 131954482479200) (lf 6509764625) (lf 6509764625)) (node (lf 34638576148527) (lf 864783495485456424) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241755165) (lf 747675606690611214) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454317793767399558) (lf 3293511) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994520702000933650442) (lf 7527172381168909221904) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503777927) (lf 7600923351756606799930) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 8560136017098110894116) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 3416479) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416572945) (lf 864777994168942620) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854107422429315212) (lf 950357387305697292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 8781532987974186729532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691175955) (lf 810740302842593320) (lf 3691175955) (lf 3691175955)) (node (lf 12282388647) (lf 1080980466318344220) (lf 12282388647) (lf 12282388647)) (node (lf 64327135043605) (lf 1044951124644003900) (lf 64327135043605) (lf 64327135043605)) (lf 7986798647))) (node (node (node (lf 10000343173) (lf 3260709) (lf 10000343173) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 783705503086903312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819325103) (lf 837765196256067630) (lf 12819325103) (lf 12819325103)) (node (lf 106994141370981130044981282) (lf 8781496933888400261134) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3293521) (lf 1155085) (lf 1155085)) (node (lf 12684927117) (lf 864774695634042904) (lf 12684927117) (lf 12684927117)) (node (lf 128107132035269) (lf 7600977398250670227520) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 7010609516003201613862) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5436219409) (lf 107212584484888) (lf 5436219409) (lf 5436219409)) (node (lf 92487031301390908245950482) (lf 810743593928343580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071971074416623758) (lf 950350790772703252) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 62129856946225)) (node (node (lf 10268876937) (lf 878307492533633076) (lf 10268876937) (lf 10268876937)) (node (lf 12953493657) (lf 819742000042917918) (lf 12953493657) (lf 12953493657)) (node (lf 974871) (lf 8559928836122088685576) (lf 974871) (lf 974871)) (lf 16376365244))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 7084261372214724771856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 7600923348458071916596) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1098959680723877908) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 756688308335345688) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893214411) (lf 8855355999663247949896) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 8560136020396645777450) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 107214597963804) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 1080962874132037660) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 1044951123033391140) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107241)) (node (node (lf 1946329101) (lf 878307492936286266) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558541550665770) (lf 7822338308443889827870) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 846751500763267080) (lf 5973385241) (lf 5973385241)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 3260685) (lf 155659) (lf 155659)) (node (lf 4362330137) (lf 105564055994432) (lf 4362330137) (lf 4362330137)) (node (lf 1423172670715232284) (lf 819747497601056808) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 1810635) (lf 6936741460621285212172) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432581) (lf 3178813) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 8855247882485865283600) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 7822284278442500816950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 801730896981262372) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3178869) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 8855301930079440338968) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 950337595827666952) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974509) (lf 1062977062656868400) (lf 1974509) (lf 1974509))) (node (node (lf 117110136316053) (lf 878301993499017246) (lf 117110136316053) (lf 117110136316053)) (node (lf 16443154597) (lf 109957605818396) (lf 16443154597) (lf 16443154597)) (node (lf 941365585509941392) (lf 1062965521945559082) (lf 941365585509941392) (lf 941365585509941392)) (lf 66528305913909))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 13087211616) (lf 303139) (lf 303139)) (node (lf 106115691405471) (lf 8855355982071061905448) (lf 106115691405471) (lf 106115691405471)) (node (lf 794719) (lf 6936741461720796839950) (lf 794719) (lf 794719))) (node (node (lf 2885787659) (lf 3424585) (lf 2885787659) (lf 2885787659)) (node (lf 12550791339) (lf 8855355968876922372112) (lf 12550791339) (lf 12550791339)) (node (lf 40136939708425) (lf 864793391090106426) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 8560226089090658467876) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473615) (lf 107212047613968) (lf 3288473615) (lf 3288473615)) (node (lf 11216124835161333678120) (lf 954849988058529820) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 100948774286038799349235726) (lf 950350790370050062) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194287) (lf 9002947960054632546364) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671562903) (lf 107213658783784) (lf 10671562903) (lf 10671562903)) (node (lf 12282290327) (lf 131949449314332) (lf 12282290327) (lf 12282290327)) (node (lf 102762974708232082422267924) (lf 1071972722542493758) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023607))) (node (node (node (lf 11074117765) (lf 3211559) (lf 11074117765) (lf 11074117765)) (node (lf 11342749829) (lf 864770297587531792) (lf 11342749829) (lf 11342749829)) (node (lf 12819226783) (lf 864786794020339758) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 6936714443421567451156) (lf 1876163) (lf 1876163))) (node (node (lf 9887580933094851559428) (lf 3473749) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103365502861452) (lf 83570937004056) (lf 103365502861452) (lf 103365502861452)) (node (lf 128107668971721) (lf 918839885153534016) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388457) (lf 8707709970787567370278) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114908697043081) (lf 878300893584719896) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816485367955) (lf 918829986595848220) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 950362885400789012) (lf 53331750412365) (lf 53331750412365)) (lf 7584210993)) (node (node (lf 1269787) (lf 107214464090164) (lf 1269787) (lf 1269787)) (node (lf 105565331554456) (lf 7822257243650597011486) (lf 105565331554456) (lf 105565331554456)) (node (lf 2023641) (lf 6125057697579801018376) (lf 2023641) (lf 2023641)) (lf 2015470))) (node (node (node (lf 13355835527) (lf 3162419) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 6420223621556246741008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 864790092555223092) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 7231970434992514236436) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 3342691) (lf 25840603750411) (lf 25840603750411)) (node (lf 25841409253391) (lf 6715425574329711493144) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197963) (lf 109959216627784) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 846774590507466800) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465171) (lf 105557613084700) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325524299813) (lf 100062001020956) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750363153) (lf 950352991003951142) (lf 53331750363153) (lf 53331750363153)) (lf 132507124990184)) (node (node (lf 85837127663780156267462668) (lf 107214866743354) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105016045559979) (lf 8855392005370522796062) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901657) (lf 7010609499510527197192) (lf 8120901657) (lf 8120901657)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3391763) (lf 1204357) (lf 1204357)) (node (lf 6510092319) (lf 112161125564492) (lf 6510092319) (lf 6510092319)) (node (lf 1548475) (lf 8855274917277769089064) (lf 1548475) (lf 1548475)) (node (lf 1663131) (lf 7231970430594467725324) (lf 1663131) (lf 1663131))) (node (node (lf 92919001391241) (lf 3309885) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 837748701971038224) (lf 11342749833) (lf 11342749833)) (node (lf 5302198343) (lf 900819987475267638) (lf 5302198343) (lf 5302198343)) (node (lf 7986815079) (lf 1062939679261065252) (lf 7986815079) (lf 7986815079))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 954846691940007960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629957) (lf 950352988990685192) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941709) (lf 7010609522600271380530) (lf 1941709) (lf 1941709))) (node (node (lf 954862087250813074) (lf 927848736225869854) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857884217955877012) (lf 954875276826345500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 950362887414054962) (lf 1728595) (lf 1728595)) (lf 16443662549))) (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 5829855753602429288464) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1080956277599633448) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 7231925395697705566222) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3440973) (lf 11476770955) (lf 11476770955)) (node (lf 15772115115) (lf 79172891050000) (lf 15772115115) (lf 15772115115)) (node (lf 57729259970569) (lf 927843784262795322) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 6936741474914936373286) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175837705) (lf 864770297587589136) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124835161333628944) (lf 783718697226534940) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 131405666967755) (lf 950363984509779982) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911055) (lf 7674728344649111994430) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546503) (lf 810743594935025710) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 756691606870229022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 1099009165123027054) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8255332411))) (node (node (node (lf 13221798021) (lf 3162411) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 954842291477118992) (lf 15369412773) (lf 15369412773)) (node (lf 4362592305) (lf 95665565466670) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 8560036929110215540756) (lf 1892547) (lf 1892547))) (node (node (lf 9731940491) (lf 3408215) (lf 9731940491) (lf 9731940491)) (node (lf 129754989887628) (lf 6862900447727854010392) (lf 129754989887628) (lf 129754989887628)) (node (lf 8560262142083443769540) (lf 927847084408291392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461608) (lf 8560226090190170095654) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114358941237384) (lf 107212585238552) (lf 114358941237384) (lf 114358941237384)) (node (lf 8929061901273753084066) (lf 95665565057052) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434569) (lf 1071972719723921428) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695729)) (node (node (lf 10671579283) (lf 864791194952532022) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 7379562407478526738462) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 8560027915313891016712) (lf 1728663) (lf 1728663)) (lf 16510730430))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 756683908678221840) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412128261) (lf 918833286473154612) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 7674701299961603538964) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585063) (lf 7600869289869380583448) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388872717) (lf 1080976068271931468) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1062947375842476080) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 113262784528412) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950764785700) (lf 102261024309276) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 101553901350691461164236816) (lf 950367284655325222) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132506990739664)) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295844221098) (lf 1080950780041494558) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 119311240331416) (lf 8707709954294892953608) (lf 119311240331416) (lf 119311240331416)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 4362313745) (lf 116554675683363) (lf 4362313745) (lf 4362313745)) (node (lf 35738356244535) (lf 7600923341861002149928) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 8781496932788888633356) (lf 6510321741) (lf 6510321741))) (node (node (lf 6198790635083801870468) (lf 3227973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 7822284257551779889168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893181639) (lf 1080963973644025910) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 9002812838871671652388) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 783713199668314140) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898132676) (lf 1071972718918615048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 8781505966376422457404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 1080953531370700830) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 113256140750876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 1098994319501459506) (lf 1728707) (lf 1728707)) (lf 16443416757))) (node (node (node (lf 2483200005) (lf 3277089) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 684626314640162832) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 819750796135940142) (lf 105015911309487) (lf 105015911309487)) (node (lf 876647) (lf 7231970431693979353102) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3440975) (lf 13624270987) (lf 13624270987)) (node (lf 15906201765) (lf 783709901133414424) (lf 15906201765) (lf 15906201765)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820840) (lf 882796790993518630) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44533509398541) (lf 89619862126608) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225878454323) (lf 900812289282998300) (lf 63225878454323) (lf 63225878454323)) (node (lf 131405532684431) (lf 1062965520066510862) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 9003074065242245660740) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 107214061436974) (lf 1677893641) (lf 1677893641)) (node (lf 12953510057) (lf 810734800788160542) (lf 12953510057) (lf 12953510057)) (node (lf 974937) (lf 7674476113383164837896) (lf 974937) (lf 974937)) (lf 16443482301))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 6198817656675055681552) (lf 30239724199943) (lf 30239724199943)) (node (lf 532541) (lf 837768493180338228) (lf 532541) (lf 532541)) (node (lf 1990851) (lf 882786895388868628) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787525) (lf 3359067) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189349391) (lf 8855148807692109463576) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769480) (lf 1080969471202164800) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992018976014504) (lf 882798990016774186) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 82814444134824463330082835) (lf 107214061027356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 900818886352863260) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 950357388916310052) (lf 62127843434513) (lf 62127843434513)) (lf 7584161873)) (node (node (lf 12550627467) (lf 100062001127478) (lf 12550627467) (lf 12550627467)) (node (lf 67624059232307) (lf 864777996316704798) (lf 67624059232307) (lf 67624059232307)) (node (lf 1108004269683425430) (lf 8560036922513145774088) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 7584096321))) (node (node (node (lf 79791760605869320014209030) (lf 3359031) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 7084333429808762830864) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 98964100350004) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 9002947938064399990804) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431691) (lf 3244397) (lf 113809185431691) (lf 113809185431691)) (node (lf 96218744414351) (lf 810731503863889944) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 1080977167783559246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177963) (lf 882808885621522480) (lf 16175177963) (lf 16175177963))) (node (node (lf 83417800140907063963435012) (lf 8053350428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170917) (lf 918839882200645660) (lf 12148170917) (lf 12148170917)) (node (lf 132505178595529) (lf 1098994318696153126) (lf 132505178595529) (lf 132505178595529)) (lf 16443662515)) (node (node (lf 104464276209806) (lf 954868679756505152) (lf 104464276209806) (lf 104464276209806)) (node (lf 1548349) (lf 8855220874082240544808) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 8560226073697495678984) (lf 778315) (lf 778315)) (lf 3178761))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 90119) (lf 90119)) (node (lf 4362330141) (lf 107215269396544) (lf 4362330141) (lf 4362330141)) (node (lf 11658630518499585720348) (lf 810740298346299432) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1007643) (lf 6936615359831718608908) (lf 1007643) (lf 1007643))) (node (node (lf 92919001325703) (lf 3359035) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128457) (lf 6862999522521609830416) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 7379562420672666271798) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 7600923333064909127704) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 1080980466855444564) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 1098981670956531760) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136283283) (lf 810737553727979550) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058197) (lf 105561169854492) (lf 12685058197) (lf 12685058197)) (node (lf 132505178579089) (lf 950367284923760682) (lf 132505178579089) (lf 132505178579089)) (lf 64329148440629))) (node (node (node (lf 1597579) (lf 3375389) (lf 1597579) (lf 1597579)) (node (lf 6510092313) (lf 8053850147) (lf 6510092313) (lf 6510092313)) (node (lf 34638576148511) (lf 900812290893873192) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 6567788565847425204238) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454317793767399556) (lf 3342663) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10994736881380318601250) (lf 7600959357463881646096) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8486430125394151096454) (lf 7822284280641524072506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 8707709969688055742500) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973577) (lf 3383707) (lf 1140973577) (lf 1140973577)) (node (lf 62126769446953) (lf 900806791724777500) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854109071898083468) (lf 950362884863918092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 8560226102284798001212) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691241495) (lf 837761900606865448) (lf 3691241495) (lf 3691241495)) (node (lf 12819292327) (lf 116556286296092) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632900) (lf 1062965523153518652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023667))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 810727101253779472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 7822284274044454305838) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 6125057704176870785044) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932939) (lf 3375445) (lf 42333143932939) (lf 42333143932939)) (node (lf 15906349221) (lf 954846689523630104) (lf 15906349221) (lf 15906349221)) (node (lf 114912455598217) (lf 7822338327135587500096) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 7231970444888118886438) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79724190736521) (lf 878288798956634136) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 819750793317302300) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071970524325265550) (lf 950352989795991572) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7584211049)) (node (node (lf 14563877013) (lf 98962489376803) (lf 14563877013) (lf 14563877013)) (node (lf 12148088985) (lf 8855256897381701435422) (lf 12148088985) (lf 12148088985)) (node (lf 103367511432038938879508502) (lf 6567707497755597504520) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 15839494332))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 96218610196615) (lf 7822131135164449013776) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 7822284277342989189172) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 6936777493816350752788) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603766799) (lf 3195235) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123601455) (lf 6641611576436974796824) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772262603) (lf 8855365006862502707272) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8707709972986590625834) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 107214866432028) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 98964099989532) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 1062965521542905892) (lf 53331750395921) (lf 53331750395921)) (lf 132507192107217)) (node (node (lf 4093878293) (lf 102261024309283) (lf 4093878293) (lf 4093878293)) (node (lf 94905178124558541550665754) (lf 918821191845249054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967257) (lf 936823494652854280) (lf 8120967257) (lf 8120967257)) (lf 3195139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509813785) (lf 107215269593152) (lf 6509813785) (lf 6509813785)) (node (lf 12953559227) (lf 819747499211669544) (lf 12953559227) (lf 12953559227)) (node (lf 1810587) (lf 801717702841729036) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454789) (lf 3195197) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 7084369458605781860368) (lf 11342766217) (lf 11342766217)) (node (lf 8412670170696942895236) (lf 864791190456238134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 846766893926055972) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113811198828687) (lf 3228021) (lf 113811198828687) (lf 113811198828687)) (node (lf 855780147877691534) (lf 864774699392434200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 950340894362599432) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 1071984262045827120) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283269) (lf 878304192522305566) (lf 117110136283269) (lf 117110136283269)) (node (lf 16443154581) (lf 1080973869248479260) (lf 16443154581) (lf 16443154581)) (node (lf 1080978823360118928) (lf 1071972721200316458) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 64328208916533))) (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 131952335061104) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 954855486422417448) (lf 12953575611) (lf 12953575611)) (node (lf 778319) (lf 801718802353356814) (lf 778319) (lf 778319))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 11745452171) (lf 8855364976076177129488) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 900822186498523194) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 9003056033251550101540) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 878288798419763216) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 86867861291036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 100949364644900102929465358) (lf 950352989393338382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191861423) (lf 8707908141265799938108) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893319) (lf 1080956280485314600) (lf 10268893319) (lf 10268893319)) (node (lf 16577388711) (lf 7084306415907579953182) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771093) (lf 1098994320306765886) (lf 134704738771093) (lf 134704738771093)) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 3227943) (lf 13221601413) (lf 13221601413)) (node (lf 15369314469) (lf 900799095143366672) (lf 15369314469) (lf 15369314469)) (node (lf 7084410014100092207262) (lf 918829987938271278) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876131) (lf 8560027921910960783380) (lf 1876131) (lf 1876131))) (node (node (lf 9887797105876965343236) (lf 3490133) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129754989936804) (lf 6198817661073102192664) (lf 129754989936804) (lf 129754989936804)) (node (lf 119311039013001) (lf 7822347334334842257472) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108474212521) (lf 8781496947082539794470) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724123619464) (lf 864780748853870616) (lf 79724123619464) (lf 79724123619464)) (node (lf 133603213615283) (lf 927837185984806940) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434573) (lf 950363984912433172) (lf 62127843434573) (lf 62127843434573)) (lf 62129856716849)) (node (node (lf 2080612379) (lf 1080962877555081268) (lf 2080612379) (lf 2080612379)) (node (lf 100067639099544) (lf 837756398552432670) (lf 100067639099544) (lf 100067639099544)) (node (lf 1777815) (lf 738665108900970504) (lf 1777815) (lf 1777815)) (lf 2015422))) (node (node (node (lf 11208417415) (lf 3227955) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 900818887963639860) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 7674692292762348781588) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789794827) (lf 3178857) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049810471) (lf 6862999526919656341528) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 1080973869785677896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 855781789896425520) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 107215269134364) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325524299797) (lf 1080963973643681820) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843385361) (lf 950357389050527782) (lf 62127843385361) (lf 62127843385361)) (lf 1085498367919587536)) (node (node (lf 1302559) (lf 1080966176089964602) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 954849990474891294) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 7231970428395444469768) (lf 14564368585) (lf 14564368585)) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3522835) (lf 1335429) (lf 1335429)) (node (lf 1946361873) (lf 112163273048140) (lf 1946361873) (lf 1946361873)) (node (lf 1581245) (lf 837761897721184296) (lf 1581245) (lf 1581245)) (node (lf 120960373571738) (lf 7674692288364302270476) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749925) (lf 7379562399781945344016) (lf 15637749925) (lf 15637749925)) (node (lf 6912811079) (lf 918834385984782390) (lf 6912811079) (lf 6912811079)) (node (lf 7047274567) (lf 1098968476816900132) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600842271574581174410) (lf 3375481) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1071961176664227982) (lf 1080947480969609240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121509793800333) (lf 950357387037261832) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 8707709977384637136946) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 954870333990141982) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 112156629106716) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 950363986925699122) (lf 696403) (lf 696403)) (lf 16443662517))) (node (node (node (lf 1409392645) (lf 3473695) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 6198790635077291409424) (lf 1368227) (lf 1368227)) (node (lf 106115691307167) (lf 6862999539014284247086) (lf 106115691307167) (lf 106115691307167)) (node (lf 876645) (lf 7674647253467540111374) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 1080943083460100112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729796874249) (lf 954865382027067450) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 7231889380094826070054) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 864780748316999696) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 810740295393411100) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 950367283044712462) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 8560226106682844512324) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282224791) (lf 878300895061114926) (lf 12282224791) (lf 12282224791)) (node (lf 12953510069) (lf 783713203023888414) (lf 12953510069) (lf 12953510069)) (node (lf 9003002018649834406036) (lf 5239505895649074839560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8255266875))) (node (node (node (lf 7231862348606289805445) (lf 3195179) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 79171279880208) (lf 15369281669) (lf 15369281669)) (node (lf 532543) (lf 1080959576134516782) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 6936741465019331723284) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3424599) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 7084261376612771282968) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 954868680561950784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 9003056034351061729318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114358941221000) (lf 89620801110044) (lf 114358941221000) (lf 114358941221000)) (node (lf 8929043885775664726162) (lf 819754091852234780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 1098994317488193556) (lf 44535523123217) (lf 44535523123217)) (lf 7584194641)) (node (node (lf 10671579275) (lf 878307492667850806) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399027) (lf 7527136360068471586846) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 747672308155727880) (lf 2023623) (lf 2023623)) (lf 8121098337))) (node (node (node (lf 79790579942186610048679940) (lf 3424565) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 927840485727911988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8560145015501272629268) (lf 7852564517) (lf 7852564517))) (node (node (lf 81604190059559036492267526) (lf 3342697) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 7822230218754297856024) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 112158239883340) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639371844329750628) (lf 1071954575231434800) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 29139004465157) (lf 10939531292) (lf 29139004465157) (lf 29139004465157)) (node (lf 11363716799950764785684) (lf 1080966172666970140) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858317001) (lf 950373881725190182) (lf 114912858317001) (lf 114912858317001)) (lf 1990771)) (node (node (lf 105014032031887) (lf 927848738507571264) (lf 105014032031887) (lf 105014032031887)) (node (lf 855787295844221082) (lf 6641611585233067819048) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 778333) (lf 8781496930589865377800) (lf 778333) (lf 778333)) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 1335431) (lf 1335431)) (node (lf 6509797393) (lf 116554675683395) (lf 6509797393) (lf 6509797393)) (node (lf 35738356244527) (lf 7822284270745919422504) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321693) (lf 9002857861673805905932) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379382255801213173892) (lf 3260741) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 864770299735310352) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 100063611977782) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 7010609514903689986084) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3539321) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622097) (lf 810734797835190300) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117504253868195217548) (lf 950340894631034892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666798638) (lf 7674728343549600366652) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2080579607) (lf 1080971123556745246) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544503578646) (lf 1080977167783411740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990867) (lf 950363987596787772) (lf 1990867) (lf 1990867)) (lf 1103514964915290292))) (node (node (node (lf 4630683653) (lf 3178789) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902597) (lf 8855121781696298680336) (lf 29139809902597) (lf 29139809902597)) (node (lf 105015911309471) (lf 8855256906177794457646) (lf 105015911309471) (lf 105015911309471)) (node (lf 843843) (lf 7674692289463813898254) (lf 843843) (lf 843843))) (node (node (lf 11476885643) (lf 3457359) (lf 11476885643) (lf 11476885643)) (node (lf 12684976269) (lf 810731499300290584) (lf 12684976269) (lf 12684976269)) (node (lf 128107132035271) (lf 900825485033406528) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 1044926379994775590) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473609) (lf 107212048171024) (lf 3288473609) (lf 3288473609)) (node (lf 63225878470707) (lf 92365419511836) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071971074416656582) (lf 1071972719321268238) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946281) (lf 9003056057440805912656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573011789929414664) (lf 1080959579020197934) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953510041) (lf 8855247890182446678046) (lf 12953510041) (lf 12953510041)) (node (lf 729111) (lf 639585917098639368) (lf 729111) (lf 729111)) (lf 15906611389))) (node (node (node (lf 4764803079) (lf 3326251) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 6641539514444890226704) (lf 56628540203047) (lf 56628540203047)) (node (lf 532529) (lf 8855274923874838855732) (lf 532529) (lf 532529)) (node (lf 1990819) (lf 936830091722620948) (lf 1990819) (lf 1990819))) (node (node (lf 13758505101) (lf 3391835) (lf 13758505101) (lf 13758505101)) (node (lf 61026184060971) (lf 711652312061558808) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443753096) (lf 105561170116672) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 7010609518202224869418) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 98966985670684) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 918833285130780700) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395977) (lf 950362886474530852) (lf 53331750395977) (lf 53331750395977)) (lf 7584161841)) (node (node (lf 837756402512576650) (lf 107214598307894) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576115755) (lf 8855301933377975222302) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 6936741458422261956616) (lf 6510288981) (lf 6510288981)) (lf 211114286383168))) (node (node (node (lf 79791760605869320014209028) (lf 3408183) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 7600842263873569800208) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 1080962874669400116) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 747687701318516772) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3309933) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971431) (lf 819738701508034584) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827885064449117683724) (lf 113257751511118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177963) (lf 936852081955274800) (lf 16175177963) (lf 16175177963))) (node (node (lf 83418980840616371454885892) (lf 10939727900) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16443154611) (lf 927847081589604380) (lf 16443154611) (lf 16443154611)) (node (lf 114912858284177) (lf 116009885630506) (lf 114912858284177) (lf 114912858284177)) (lf 16577880243)) (node (node (lf 104464276177038) (lf 954870336271843392) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738222026805) (lf 783718702192640040) (lf 35738222026805) (lf 35738222026805)) (node (lf 680011) (lf 8707800026287440527368) (lf 680011) (lf 680011)) (lf 3211529))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 6509813789) (lf 1080969474624847936) (lf 6509813789) (lf 6509813789)) (node (lf 1423172670715281436) (lf 8855247895680004816936) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 104576584825608356753915930) (lf 6567707499954620760076) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187370119) (lf 3391803) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766245) (lf 7084360451406527102992) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172896167502018) (lf 7527136373262611120182) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 9002758795676143108132) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198713999) (lf 3342703) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746023) (lf 7822284261949826400280) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 131949449314400) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 1044942872669356080) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516071190661) (lf 878300893987373086) (lf 99516071190661) (lf 99516071190661)) (node (lf 16443220149) (lf 918844280247222300) (lf 16443220149) (lf 16443220149)) (node (lf 132505178546321) (lf 950373881993625642) (lf 132505178546321) (lf 132505178546321)) (lf 66528306045013))) (node (node (node (lf 1335443) (lf 3391773) (lf 1335443) (lf 1335443)) (node (lf 6510092305) (lf 10939727968) (lf 6510092305) (lf 6510092305)) (node (lf 34638307647519) (lf 7822338313941447966760) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810645) (lf 6936723447322287325198) (lf 1810645) (lf 1810645))) (node (node (lf 1138699) (lf 3375433) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 8855337954478412857360) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1646665) (lf 864793389479493690) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8781496945983028166692) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 3244417) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446929) (lf 918821190502694940) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028331806735) (lf 950340894765252622) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058031) (lf 8707800054874742849596) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691175943) (lf 878307491728326696) (lf 3691175943) (lf 3691175943)) (node (lf 12819292311) (lf 131948912312348) (lf 12819292311) (lf 12819292311)) (node (lf 102762089264516544363790356) (lf 1071972722408276028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247))) (node (node (node (lf 13221568645) (lf 3326245) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 819734300642738192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 864786792409727022) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 738671705970737172) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3391829) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906152589) (lf 83569326391320) (lf 15906152589) (lf 15906152589)) (node (lf 128107668906181) (lf 918839883542921280) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 7674692302657953431590) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697059469) (lf 878297595049787416) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619602099) (lf 837765192095219740) (lf 102816619602099) (lf 102816619602099)) (node (lf 1712209) (lf 116008409235476) (lf 1712209) (lf 1712209)) (lf 62129856913457)) (node (node (lf 14563877001) (lf 98966986031156) (lf 14563877001) (lf 14563877001)) (node (lf 12953395353) (lf 819742001653530654) (lf 12953395353) (lf 12953395353)) (node (lf 1777875) (lf 6936642379230459625480) (lf 1777875) (lf 1777875)) (lf 134156258083004))) (node (node (node (lf 10134610055) (lf 3260721) (lf 10134610055) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 711647912404434960) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 864790090944610356) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 7010564470111323176980) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3228003) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026184060943) (lf 783709904489005080) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 954873078608461896) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 8781496949281563050026) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 105557411520540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 837769590141796380) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 1071972720797663268) (lf 62127843418129) (lf 62127843418129)) (lf 132507192074449)) (node (node (lf 4093878285) (lf 102265520914490) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550600218) (lf 927828391100006430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288921) (lf 1044909887320358920) (lf 6510288921) (lf 6510288921)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 1106053) (lf 1106053)) (node (lf 4362330129) (lf 109962102308936) (lf 4362330129) (lf 4362330129)) (node (lf 12685107381) (lf 7379535391378320605224) (lf 12685107381) (lf 12685107381)) (node (lf 1728715) (lf 846753699786522636) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499205) (lf 3244349) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637749927) (lf 819734303461523472) (lf 15637749927) (lf 15637749927)) (node (lf 8412670172895966150788) (lf 8855301946572114755638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 936838887815643172) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 3277173) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071961176664260774) (lf 7822338305145354944536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510062301325) (lf 950349690455752712) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 1099005860212703280) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 864780749256523806) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460773) (lf 109959216431132) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080978823360086160) (lf 1098994318964588586) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 13724918087124272316468))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 106115691372719) (lf 1080956277062631464) (lf 106115691372719) (lf 106115691372719)) (node (lf 778271) (lf 846754799298150414) (lf 778271) (lf 778271))) (node (node (lf 9597722763) (lf 3375437) (lf 9597722763) (lf 9597722763)) (node (lf 15772016811) (lf 954842292282884112) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 8855337977568157040698) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642341) (lf 8781713118765142343716) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 44533509398543) (lf 878294295977984016) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124835161333678096) (lf 1080950779503951900) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100949364644900102929432590) (lf 950357387439915022) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 8781695117560772362300) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 92369916461096) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 756691605259616286) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 1044949469739245648) (lf 134704470204565) (lf 134704470204565)) (lf 8121131113))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 918813493921284112) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 954858784957300782) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9002749779680795328532) (lf 1925351) (lf 1925351))) (node (node (lf 9887797112474035109892) (lf 3539285) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 129753781928076) (lf 6641539518842936737816) (lf 129753781928076) (lf 129753781928076)) (node (lf 128107132035209) (lf 927847082797678656) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 9002857875967457067046) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 936828446616682632) (lf 878307490654584856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133602945163411) (lf 95663954444316) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523155985) (lf 855765299436699668) (lf 44535523155985) (lf 44535523155985)) (lf 7584194665)) (node (node (lf 3959660571) (lf 1080962874132160564) (lf 3959660571) (lf 3959660571)) (node (lf 105565331456152) (lf 8855274911780210950174) (lf 105565331456152) (lf 105565331456152)) (node (lf 1728711) (lf 6936714436824497684488) (lf 1728711) (lf 1728711)) (lf 1949886))) (node (node (node (lf 13356032135) (lf 3309875) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 7527028265980833103888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 8855337974269622157364) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 8560136008302017871892) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750407) (lf 3211625) (lf 25840603750407) (lf 25840603750407)) (node (lf 61027123585067) (lf 7379508360984463310872) (lf 61027123585067) (lf 61027123585067)) (node (lf 1679437) (lf 8855365009061525962828) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 882803388063301680) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004497941) (lf 109964249595932) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 100063611633692) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553901283135817486237712) (lf 950362886608748582) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507124990160)) (node (node (lf 2080563215) (lf 107214866939962) (lf 2080563215) (lf 2080563215)) (node (lf 105015911276715) (lf 1080950779504492574) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 7674692286165279014920) (lf 14564368537) (lf 14564368537)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 4362313753) (lf 113260637192270) (lf 4362313753) (lf 4362313753)) (node (lf 1548469) (lf 7379562412976084877352) (lf 1548469) (lf 1548469)) (node (lf 1810525) (lf 8560136003903971360780) (lf 1810525) (lf 1810525))) (node (node (lf 110512261177481) (lf 3547567) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 7527136352371890192400) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899528711) (lf 927841585239539766) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 6936777502612443775012) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600842271574581174406) (lf 3408249) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 35737416622121) (lf 83570937561112) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886822541) (lf 950362884595482632) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856700463) (lf 9002857882564526833714) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087049461892) (lf 89620801650718) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680295) (lf 1080976068271767580) (lf 34638307680295) (lf 34638307680295)) (node (lf 679955) (lf 1044951123972915250) (lf 679955) (lf 679955)) (lf 16443547861))) (node (node (node (lf 2483134469) (lf 3490079) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 6641512492847125954576) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 810743596881182766) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 8707664921597154050062) (lf 942181) (lf 942181))) (node (node (lf 10403045515) (lf 3359055) (lf 10403045515) (lf 10403045515)) (node (lf 12684976293) (lf 711652306021744664) (lf 12684976293) (lf 12684976293)) (node (lf 99135754527527676485877828) (lf 1080966172667281466) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 846767993437683750) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3288473613) (lf 864770297789153296) (lf 3288473613) (lf 3288473613)) (node (lf 32439284441139) (lf 837761893560287260) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 950373880114577422) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 9003056050843736145988) (lf 16040714415) (lf 16040714415))) (node (node (lf 6715326495144419672198) (lf 878307492130979886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405033) (lf 8855220868584682405918) (lf 12282405033) (lf 12282405033)) (node (lf 9003002017000365523092) (lf 630578717843881992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443613405))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 1080943082922541072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575921) (lf 819754094670823476) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 801722100888240148) (lf 1990891) (lf 1990891))) (node (node (lf 13758472331) (lf 3473751) (lf 13758472331) (lf 13758472331)) (node (lf 26941189349415) (lf 7822131139562495524888) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 8855392024062220468288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 801734195516145706) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 107212987154460) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 837768490630152220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192783) (lf 950350791846445092) (lf 62128917192783) (lf 62128917192783)) (lf 7584194609)) (node (node (lf 12550660251) (lf 100062001020963) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399019) (lf 7600923336363444011038) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 6936723444023752441864) (lf 1630359) (lf 1630359)) (lf 8121098305))) (node (node (node (lf 79791760605864921497911300) (lf 3506485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 756683910288834576) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 954862083492184116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7674728321559367811092) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365067) (lf 3178861) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169870) (lf 810731502253277208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1080976068808933452) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 1098976173398310960) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 46732801187861) (lf 13087014940) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950764670996) (lf 102262634922012) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132505178595533) (lf 1044951123167608870) (lf 132505178595533) (lf 132505178595533)) (lf 7852679219)) (node (node (lf 87421510402190) (lf 954868679756480547) (lf 87421510402190) (lf 87421510402190)) (node (lf 855787295844155546) (lf 7527055300772736909352) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 761931) (lf 7674701293364533772296) (lf 761931) (lf 761931)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 6510092317) (lf 116561319559252) (lf 6510092317) (lf 6510092317)) (node (lf 35738356244511) (lf 864783493874843688) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 6567707501054132387854) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454313395251101828) (lf 3293509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32438747488267) (lf 8855301925681393827856) (lf 32438747488267) (lf 32438747488267)) (node (lf 13490512007) (lf 7379562422871689527354) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 7231970443788607258660) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 62126769446959) (lf 819741997224149020) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707800064226900869260) (lf 950349690724188172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143398363182) (lf 8560172059089269456956) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1677910023) (lf 107212987891742) (lf 1677910023) (lf 1677910023)) (node (lf 11437512784544503480342) (lf 113257751363612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728659) (lf 950367286131720252) (lf 1728659) (lf 1728659)) (lf 2023543))) (node (node (node (lf 4630814725) (lf 3195173) (lf 4630814725) (lf 4630814725)) (node (lf 10773132748219717271556) (lf 711647907975233552) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819325111) (lf 819750797746552878) (lf 12819325111) (lf 12819325111)) (node (lf 942187) (lf 8560136005003482988558) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 3539279) (lf 13624500363) (lf 13624500363)) (node (lf 15906349227) (lf 819738698689249304) (lf 15906349227) (lf 15906349227)) (node (lf 114912455614601) (lf 8855337980866691924032) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 6936777503711955402790) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957257) (lf 83565232750616) (lf 5435957257) (lf 5435957257)) (node (lf 92484965266054652776169490) (lf 1080956277062172700) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 936862535504150670) (lf 1098994317085540366) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211053) (lf 8781713156148537688168) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893333) (lf 95668451344430) (lf 10268893333) (lf 10268893333)) (node (lf 12282306713) (lf 810734802398773278) (lf 12282306713) (lf 12282306713)) (node (lf 974919) (lf 6936615357632695353352) (lf 974919) (lf 974919)) (lf 16376496348))) (node (node (node (lf 2617368583) (lf 3359023) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 6715326490739862650896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575613) (lf 7379562419573154644020) (lf 12953575613) (lf 12953575613)) (node (lf 1597603) (lf 1044916484390125588) (lf 1597603) (lf 1597603))) (node (node (lf 13758472325) (lf 3318163) (lf 13758472325) (lf 13758472325)) (node (lf 34637904994343) (lf 756688306724732952) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231115) (lf 1080969471739166784) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 7231970447087142141994) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 107214463729692) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 954862082686615580) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418185) (lf 950363985986175012) (lf 62127843418185) (lf 62127843418185)) (lf 62129454063665)) (node (node (lf 4093878299) (lf 1080971125167358006) (lf 4093878299) (lf 4093878299)) (node (lf 67623924949035) (lf 864777997927317534) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385289) (lf 7674611221371986198536) (lf 5973385289) (lf 5973385289)) (lf 211113749512256))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786647049) (lf 783705506442493968) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 7084387493895012302902) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 6567788577942053109796) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105904783) (lf 837753100017549336) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 1080977168320561230) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 1044938474622779440) (lf 15906726093) (lf 15906726093))) (node (node (lf 83418980840616371656237060) (lf 8053612572) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996995733) (lf 954868679756480540) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178595473) (lf 950357389318963242) (lf 132505178595473) (lf 132505178595473)) (lf 1108019665060905138)) (node (node (lf 855771350710796430) (lf 105559559241763) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026781) (lf 6862999535715749363752) (lf 35738222026781) (lf 35738222026781)) (node (lf 1007699) (lf 8781587002582412951560) (lf 1007699) (lf 1007699)) (lf 3227913))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 548871) (lf 548871)) (node (lf 2080579601) (lf 1080971125838446656) (lf 2080579601) (lf 2080579601)) (node (lf 1423171021246464028) (lf 810740299956912168) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1810643) (lf 6936723446222775697420) (lf 1810643) (lf 1810643))) (node (node (lf 110512261111943) (lf 3440955) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 810727104206766096) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 7600923349557583544374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 6936741473815424745508) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3482023) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 864774697781821464) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 116009886015530) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 1098992666072973360) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108257235077) (lf 819744752982736926) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148056213) (lf 927851479636181020) (lf 12148056213) (lf 12148056213)) (node (lf 1080978823360118984) (lf 1044951123436044330) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 66528306044981))) (node (node (node (lf 1597587) (lf 3440925) (lf 1597587) (lf 1597587)) (node (lf 10625756967207314882576) (lf 8053850179) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 106115691405495) (lf 918826689403387944) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810637) (lf 6567806580245934718990) (lf 1810637) (lf 1810637))) (node (node (lf 1006739467) (lf 3408201) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 7600977371862391160848) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259987013) (lf 8855301948771138011194) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 9002857874867945439268) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 3277185) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132681310224) (lf 927828389891653660) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100949364644900102929465414) (lf 950349690858405902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 8781587031169715273788) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893331) (lf 92369916264488) (lf 10268893331) (lf 10268893331)) (node (lf 16577454263) (lf 8053850140) (lf 16577454263) (lf 16577454263)) (node (lf 102762974726248130400632852) (lf 1098994320172548156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023655))) (node (node (node (lf 10000375941) (lf 3162407) (lf 10000375941) (lf 10000375941)) (node (lf 12148088997) (lf 837748699420655632) (lf 12148088997) (lf 12148088997)) (node (lf 12819292319) (lf 8855301942174068244526) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 6567779561946705330196) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932933) (lf 3424597) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906349197) (lf 1080947480969052184) (lf 15906349197) (lf 15906349197)) (node (lf 128106595131529) (lf 8855355995265201438784) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 8560136018197622521894) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059465) (lf 810737553325326360) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602945179827) (lf 864786790262095900) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 950357387842568212) (lf 44535523156041) (lf 44535523156041)) (lf 7584211025)) (node (node (lf 972861642219094152) (lf 98962489499700) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565331554472) (lf 7084387480700872769566) (lf 105565331554472) (lf 105565331554472)) (node (lf 1777863) (lf 7674512142180183867400) (lf 1777863) (lf 1777863)) (lf 16577847487))) (node (node (node (lf 11208351879) (lf 3326257) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 711647914015047696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630403) (lf 8855301945472603127860) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 9002812830075578630164) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863553039) (lf 3309923) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770743847) (lf 8855220865286147522584) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772278987) (lf 1080973869248675912) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 9002857878166480322602) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 105564055535644) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 864791188308672540) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192777) (lf 1098994318561935396) (lf 62128917192777) (lf 62128917192777)) (lf 132507057856721)) (node (node (lf 33537050976269) (lf 102261024383034) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559987) (lf 954849988864278558) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901705) (lf 7674647250169005228040) (lf 8120901705) (lf 8120901705)) (lf 3227907)))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1138821) (lf 1138821)) (node (lf 6509813777) (lf 109964249792584) (lf 6509813777) (lf 6509813777)) (node (lf 12685107381) (lf 837761896110571560) (lf 12685107381) (lf 12685107381)) (node (lf 1728667) (lf 936825693676109836) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111941) (lf 3277117) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402121) (lf 7084387473004291375120) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 864791192066850870) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1044925280483147812) (lf 7449944167) (lf 7449944167))) (node (node (lf 7600770206283894702214) (lf 3309941) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071952929991475342) (lf 954846690329395224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323533) (lf 950350789967396872) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 1071986461069115440) (lf 1941733) (lf 1941733))) (node (node (lf 954846693886673028) (lf 878307491057238046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 927853678659469340) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080978823225868432) (lf 116011093688368) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 13724904574675183108148))) (node (node (node (lf 2483101701) (lf 3408159) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 684626310076760080) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 92367030583336) (lf 106115691372703) (lf 106115691372703)) (node (lf 794705) (lf 1044913185855242254) (lf 794705) (lf 794705))) (node (node (lf 10403029131) (lf 3391821) (lf 10403029131) (lf 10403029131)) (node (lf 12550758539) (lf 1080943082923098128) (lf 12550758539) (lf 12550758539)) (node (lf 44535120437257) (lf 918836585008037946) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 765703199339659302) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 878297594512916496) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491159056) (lf 86869471903772) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 100949364644899552838074382) (lf 950362884998135822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 8781713131959281877052) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546515) (lf 107213658980392) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 8855193846986918133790) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 1099005866588143720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543863466164312))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 927820693310242832) (lf 12148056197) (lf 12148056197)) (node (lf 35738356260913) (lf 1080959575597514798) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990887) (lf 6936723450620822208532) (lf 1990887) (lf 1990887))) (node (node (lf 9887797112474236461060) (lf 3359063) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 129754989936780) (lf 6715326495137909162008) (lf 129754989936780) (lf 129754989936780)) (node (lf 128107668906121) (lf 8855365002464456196160) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 8560172046994641551398) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114358941237388) (lf 107212585041944) (lf 114358941237388) (lf 114358941237388)) (node (lf 6863008549520194945170) (lf 1080959575597105180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412361) (lf 1044951121959649300) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695761)) (node (node (lf 3959676955) (lf 98966986227764) (lf 3959676955) (lf 3959676955)) (node (lf 105565197238424) (lf 837756400163045406) (lf 105565197238424) (lf 105565197238424)) (node (lf 2023635) (lf 7674584199774221926408) (lf 2023635) (lf 2023635)) (lf 16510730430))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 7600815242275805528080) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 7822338320538517733428) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693605) (lf 9002857866071852417044) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789794823) (lf 3228009) (lf 43432789794823) (lf 43432789794823)) (node (lf 61026049810447) (lf 7527082313574408159256) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 954875277631717452) (lf 59928820162629) (lf 59928820162629)) (node (lf 1071986469458493610) (lf 936846584397054000) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46731190542357) (lf 112163272884252) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464594523139899412) (lf 864793387331960860) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 101553901350691461298454544) (lf 950363986120392742) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507124957392)) (node (node (lf 4228112399) (lf 900827140743299136) (lf 4228112399) (lf 4228112399)) (node (lf 105015911211163) (lf 86869472444446) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 8560136001704948105224) (lf 14564270233) (lf 14564270233)) (lf 3293443)))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 1138823) (lf 1138823)) (node (lf 6509797401) (lf 113262784675918) (lf 6509797401) (lf 6509797401)) (node (lf 1564735) (lf 7527136365566029725736) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 8707709956493916209164) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749897) (lf 7600923328666862616592) (lf 15637749897) (lf 15637749897)) (node (lf 98531217785703672605851654) (lf 954863183003811894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 8560090981101837107236) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600842271574514024582) (lf 3424633) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189333009) (lf 756691601501437980) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306960629901) (lf 950373879711924232) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503521126143666995246) (lf 8707718990081450033212) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954862087250813060) (lf 107212987695134) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437260579116744491030) (lf 112158239719452) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1745107) (lf 1071972721737187378) (lf 1745107) (lf 1745107)) (lf 16443547829))) (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 7084234350616960499728) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 8855247898978539700270) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 7010609502809062080526) (lf 827459) (lf 827459))) (node (node (lf 11476787339) (lf 3408207) (lf 11476787339) (lf 11476787339)) (node (lf 11476967565) (lf 756688302966538264) (lf 11476967565) (lf 11476967565)) (node (lf 99135754527527676485861384) (lf 102262635233338) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 855775192826642470) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957261) (lf 878307490117713936) (lf 5435957261) (lf 5435957261)) (node (lf 63225610018867) (lf 864783491727163420) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405532717199) (lf 1044951121556996110) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 8781713136357328388164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 95668451147822) (lf 1253401) (lf 1253401)) (node (lf 12282405017) (lf 7084360459103108497438) (lf 12282405017) (lf 12282405017)) (node (lf 778329) (lf 6936606350433440595976) (lf 778329) (lf 778329)) (lf 16443613373))) (node (node (node (lf 1006706695) (lf 3260715) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 79172890492944) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575921) (lf 7084387492795500675124) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 846758097833033748) (lf 1925315) (lf 1925315))) (node (node (lf 9731940485) (lf 3490135) (lf 9731940485) (lf 9731940485)) (node (lf 34637904994347) (lf 711652310450946072) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262138234951729288) (lf 954868682172563520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110232232) (lf 846770192460939306) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3422724115) (lf 107213658325020) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 864790088797028380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 950352990869733412) (lf 53331750412305) (lf 53331750412305)) (lf 62129722499121)) (node (node (lf 12550627475) (lf 100066497658934) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 7822284265248361283614) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 7674593206973476683784) (lf 2023575) (lf 2023575)) (lf 8120967233))) (node (node (node (lf 79791760605869319544422404) (lf 3522869) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 6641611572038928285712) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 1080962874132398132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 8560226080294565445652) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387275) (lf 3195245) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904807) (lf 8855247886883911794712) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947140) (lf 954876377143345230) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639371844329701452) (lf 855787287454646320) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 46732801122309) (lf 131954482479132) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058227) (lf 900825483422728220) (lf 12685058227) (lf 12685058227)) (node (lf 114912858316945) (lf 1062965521677123622) (lf 114912858316945) (lf 114912858316945)) (lf 16577896691)) (node (node (lf 104464276209814) (lf 954868685058244672) (lf 104464276209814) (lf 104464276209814)) (node (lf 846779546229620890) (lf 783718700582027304) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1007709) (lf 7674728314962298044424) (lf 1007709) (lf 1007709)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1204363) (lf 1204363)) (node (lf 4362280977) (lf 131952334995552) (lf 4362280977) (lf 4362280977)) (node (lf 35738356211759) (lf 8855301938875533361192) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820701) (lf 6936714440123032567822) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 58827831894059) (lf 864770301345923088) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893165191) (lf 7527136375461634375738) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 7674692301558441803812) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3219847) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695688721) (lf 837756396002066460) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898132620) (lf 950352989259120652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194347) (lf 8707746011679214305340) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691192343) (lf 783718705078321192) (lf 3691192343) (lf 3691192343)) (node (lf 12819292339) (lf 116554675683356) (lf 12819292339) (lf 12819292339)) (node (lf 1744981) (lf 950373883201585212) (lf 1744981) (lf 1744981)) (lf 8121147447))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927599102173218) (lf 756683904920027152) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 105015911243935) (lf 837765194645454894) (lf 105015911243935) (lf 105015911243935)) (node (lf 876611) (lf 8707709957593427836942) (lf 876611) (lf 876611))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 837753097467166744) (lf 15906201741) (lf 15906201741)) (node (lf 128106595147913) (lf 900825486644019264) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 8560090982201348735014) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 44533509398537) (lf 83567380234264) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406334308386) (lf 92367030124572) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071971074416656526) (lf 950349691261059092) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 62129856946257)) (node (node (lf 10268893321) (lf 864790095440904244) (lf 10268893321) (lf 10268893321)) (node (lf 12953493673) (lf 7084369466302363254814) (lf 12953493673) (lf 12953493673)) (node (lf 581655) (lf 7674485120582419595272) (lf 581655) (lf 581655)) (lf 16376496316))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 6862900443329807499280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953567420) (lf 7527136372163099492404) (lf 12953567420) (lf 12953567420)) (node (lf 8929278100447367282850) (lf 1062930883168043028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918813498284261508) (lf 3514795) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 8855193843688383250456) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181279307) (lf 7600977402648716738632) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 7674692304856976687146) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403111059) (lf 100066497314844) (lf 10403111059) (lf 10403111059)) (node (lf 64325524299827) (lf 98962489376796) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535388905489) (lf 950367284521107492) (lf 44535388905489) (lf 44535388905489)) (lf 7583965233)) (node (node (lf 33537051025421) (lf 864793393975787578) (lf 33537051025421) (lf 33537051025421)) (node (lf 94902964506261946789871642) (lf 900806793335734302) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 801715503818473480) (lf 8120901717) (lf 8120901717)) (lf 3162371))) (node (node (node (lf 92918464454791) (lf 3506487) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128485) (lf 8855220860888101011472) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 837769592691966006) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 6936723459416915230756) (lf 16443613413) (lf 16443613413))) (node (node (lf 113809185431687) (lf 3162479) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458746027) (lf 7379562404179991855128) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114897932) (lf 1080980466318442580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941739) (lf 1062952873400696880) (lf 1941739) (lf 1941739))) (node (node (lf 99516071190675) (lf 13087211548) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 105559559241756) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 950362886877184042) (lf 132505178579145) (lf 132505178579145)) (lf 2007157)) (node (node (lf 2080612377) (lf 105564055797824) (lf 2080612377) (lf 2080612377)) (node (lf 33539064504349) (lf 7379508369780556333096) (lf 33539064504349) (lf 33539064504349)) (node (lf 679963) (lf 9002947931467330224136) (lf 679963) (lf 679963)) (lf 3293449))))))
set_option maxRecDepth 524288 in
private def p28690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd63fa88fc91d33e7415783fb04de0f441ac8de304623ec40ae8dc706d637fc3bc828505260d446eb8df907260e7c4744fb19f3a0abc1fd826f07a20d646f18231069e0e4c1428293073e375c6fc88e99bea1a543a882dd11d20ca27d5c91d108d3e761158dd7050a08b46ee82b917eb03345fa8dfe855f0d641578de304623eac341825505860b1415c8011009a37b46dc8ddd1b8e0dac1ae81e71bfe379c3bc83531f2a3e747cb4fab86b20abc7cd8df708c208c46fd80cd1bfe19ac7a38bf51bba3eac12a802b009201346dc8dc7015213d45528f87054d3eae15780cd1bfe2fd46ee8f471bf619ac1ac8f9b1bee378c11886470cfa37e43a88fab1b720b046f6835f06d6379c6e38f5d1e8623d47ca87e110a23e5a7d5c0a909ea2a841534f9b8462014434482549e8f03346ff8dfb0dbe37745facdfb06b2378c11882b5056e37b46dc835f06d6379c6e3804d02ba0954323867d0d123d0c1aa8df91bee14741d0839f055213d46eb8bf51be903366fd83591bc608c4343825500220054015804900a201346dc8df70a3a371c27a880b019a1b6c36e86df1bfa377415a8ded06ba379c3bc8f8106a6197c1f682a907421a646fa8dd71bf22fd613c82dd17e9202e6fd8de30e721d447a38df90fe31a6436840cd9bf619b427a84610d0e1bd447c88fb0fd21fc444c880b08ee167c0ba80cd0152377415a8ded06ba157c6f342af9f560abc6f3826f1bc60a141498dd71bf21a541248f9b056a0ae415b8ded1bf60d741af86630ea2371c6ff8fb51f62001c230863f04be37dc4238f6f0fc23ede27688f50de93ed631e833704ba3ece42387e111ea1bca7d8cde3052637e46fd87511bda0a146eb869504de3ec412e88470fc23e627d8cde3052637e46fd87510cc637b41428dd70d2a09bc1ca8df51f321f8442388e10c821b6c7d7825f00ba36fa7d7c293046202dc17e886505653e6642f8f989f370a4c6fc82851bae1a547d582af1bce09bc6ee888b1f2e0cdc42987e51092097c0038f9b1bf6198c1514f9b850a375c1498df90d2a09bc7d58ddd1f2e214c3f2884904be000c00088510fc2378c16182c51bda36e44018f9b026a032a7cdc88910be3e6c20080c5064d3eb639c8f9891d3218c12e884b8fd2212a151c2a30dbe216c32087f511d13eae1578de707d20a1436c4fa98dea3e9627684f51ede37da1f4c2d31bc608c47d28df5050a0a4c6eb82e105be37f46df86eb016e0acc1f48249056e37b41ae835f1b8e37fc15c88659b7237b46fc8de31bf610ac3a884551bf61dc43e186271ede331c27a8df69073219448188389f4f119c03485390d46128a7d2cde305ba0a146eb42a38dbe0a8a202c39f1be90abe2028dc704de0d646f18231055e377414282931116375c36c8df907263e5c34a8f4310a2214c42a87730ef21f843f287e91bfe217c42488e50cca097c00386410dbe37ec1618ded0eb63e6622a83288dcb1b943094f959bba378c36c82d7075a37d2445cddd04de3e62157c4051b8e0574026835904620abc445834e855f0ae46fd82b51bda0574026826f1bc608c41f682af1bea113c7ca86590052015414282931bae37e416e86950ea2097c7d1c3291f43211c48e885e9f2b0574026835904623d0c445c3bd0319101613783591bc63e546ee82b505720adc6f68dfb1b72079c1b58dff050a0a4c6eb8df90ea23e841f68df505ba113c19488610fca222c2024fa18ef237b46f1823106a20e7c1dc8df5089e2dba7cac29b1bc60a1414986d91bf23e546fd86df0cc61d441518f9f90a21f8447a8f5c9f2b378c16182c51bda36e40f38f951f3b21443f088891f37115c2024f99850a0a4c6eb86d91bf21a5412e88490fca214c7cbcf95054636e436f82c51bf53e5605482a09f2721247c8c91f10a53e3e0ab833c9f1b079c054840305423e1c4444f8b88ca014434484889f13119402886890915206e3f8881a9f0f24744284523845e001402a8341072609aa28ec5230c1214727c2c8dd10153e0e48888989f031de41aa4f7f91f22aa6488883e954f19bc01c8244954b200c44b80cd02ea11da551c7e911ca1902550c6f510a2247447a482d845a0174174825e8ad7248c41645658d021ef208ac5c31062246446941138226005c08a455f8ef20dfc3cd45598ab2157c550855d0a8e2aaa2acc55915422a942a58aa28ab31564670854d19c515662b2855919bd157e2b5855f0aa633b2550caa7155215445504f7d80b21a5412f4f7b817a184a7bcc6e308d2141c32f873109d53dde05b86e7056522ae48388aa8db3375c6f182d51bb91b5e36c86430dad374613c82711ba13dd617d8f738dd61cda759ceb305d20b7c76c4eb39d720b647594f7183a600a226dc49b093a09b226ac4db0b8e13527b7c4650b5a1a1424646bd8cca1eb435e4f6d8dd2184a7b5c92111891b06666840118e51afe36086310d7d3da626e84f89ecf12642a04f65878a2ec27b1c6eb05653d860e683ff07c53d7e37686129ebb1b7c3794f5b860e09b27acc6790d9d3d5e37e870d0cbd3d5637f870f0cbd3d4e0ea81f69ea310647a7c33507353d362e985c9012e135a7a5c33507f60dca2f9c1c701220f1a2dbc5930b6e17cc2d34f498c5218ac67d4f479bfa37ec3a08de29e8b02bc05986129e8705741a94f418452090279fc04701bd3ab633686751d59) (ReplayFast.packedGroup 6 0x91c19e86d91bba08b413780cd1bc60b041618db91bf61b7c3a88663054a21443f0885f11ea0cac37a80c51681219634a82931bf11f7e3ef800a9043047c193480b85c60ca219ec00904de378c11882850526375c6fc822b0d2a0cf41e8880b10421bac15a82b71bda36e443282b305fe0c046fa8dbf089e017408f825f108e247442f832690cb0adc4328009050a375c15580b71f1d20860048247104121961238008904300241498df91bc637f43a282851bae0cf41e8880b019a0ad415c82b71bda37ec7cc876b1b7220846f383d31bea0bf46df814d023e2a22410c0cd00120a4c6fc8de30e8a273436e866307a20a146eb822b046220842278c7b1bea1dcc1cf8350904300241498df90cc609bc5f98de2867b0cf46f383791042219415c8f9890cb002419e8de706f220841498df91bc637f43a280cd05720aa43b58c5a90430cf46f3837900120a146eb882110ca36fc0668de3056e0aa46dc814d023e2a0a432c2b71f1d20861bc8009050a375c0668de3046202dc1808f63056e0fb46dc8df505ba20560a9813514ed0cf64348865001209bc1428dd7052637e434a88150fc2211c41082b91f321bac15b833d1f1d3e666f18009052637e46fd8751050a375c0668dfd0ed60b8461b4f8f9b7203346f18dbf029a047c16f8a76867b002414982b90ee20cf2484c91111190cf66f18009052637e41428dd710d2219415c8dfb0ea20ad415b8249067a0e546fa822b019a24247d78dff0eea0d0c0aa87c50c4a0652484cdb91bda371c0f38b6090cb00241428dd7045603341c483871bfe371c3ba8157068520564848009050a375c19e83951bea0e4c43482931bf208ac13780cd1bc6092415a82b9056e091c6f68dfb1b721d4433188151b8e3e6440588651bfe1dd41a1878f02aa167c0ca433d90d200241498df9050a375c34a822b04de03346f1833f1f1e0cf431a863d0eea371c0028dff009a098442382b9056e1f846fd8db911ea1d447d44869801209bc1428dd7052637e434a88690fc223d44758de305720adc6fd8db90ea2198c35d84a50dee13b427a8f8b1bed2056444881502ae079c0198179080606dc636c44d0791208611582d304ba097c1ca805d1bea0bf46df4511922223e2197cfa1065d140e232851509190e3623086710b4211da157c5eb0b65094e28885030c2500261c68ded04a637fc1578011005601246dc80511bee01340048dc68fdb247443440098b4219c40f380cd1bc608c40048409080e113c1e88df50fda243c0ab8de706f20e7c1a747ed84621dcc3ba8de706f20e7c1a940098b42223444787e90fda205c404817b00123d1a3fbc7f710410abe1c68253055e1efa487c78f02f6206c48742af98da371c1c68ded04a637fc06682310d06095415c83791bba0abc6f3822d07ae1dd40ab83431f2e3e56435891110a931ee36e868f0de6190447a891d11c131b611883871f36095433e86831bf213543b88dfb1bc61d441c380cd18da301435b8c7a9f2707942014f818d3e1b427a3c13501912ff6232848c97eb01b42ec489b88c211dc3c7889b121b240c4864bf38de60ca444bcaa111ed0e361c082531bfe378c7cd8df70ce20e3433e86831bf237ec3a882c11b720ad46ee82af07d31b7c11680a909ea0fa21c6c2531bfe3e6c6fb867108c208c412a82b505820b0c015804d1bba0abc6dc8dfb1b8e08b405486df09ea1684152847710a2247444b425384a60e3415a8dec96b7019c1344aa5900a2a8648f886090170b4c6f1823105c20b7c6fe8dbf016e3d8a21cc26504ce005c32682b2871b094c15b8687057208c421c8db91bf60334028824f009a37dc28e8dc709ea079c5ad42538d0e08c4129838d059e012421cc38904a90e366ee82531bf61b7c343880b055e08b41c682c11f3636e46fb80a909ea19b41f4caa10549094e6ee868704620b0c6f6825307a20f5c6f3837f1f02004412a42538712094a157cddd1bc61b6416c82af00ce36fa129c2c51b720b0c6f68ddd045a1a1c0668de304620954006804d1b8e0abc7c68253089a113c5fe8bf31bea10e41e342af9bba378c11882d30db20b6c13486a51bf9094e1628db9058637b40268dc703ce00ac054822d019a378c7cb8f8d10a20c843f088030191033611883591f3a0abc1e883e904a609540088aa51bfe03347c082b90586379c6ee83d71bd92a961ac83e90462094c12a804d1b8e01246dc802b00223e6c6fb84611f3a0abc1e8867106ca0dac6f38ded069e0ad41618f951bba37ec7a380a909ea0a947c38aa484a70fa47ce82af04621a0c5fa8ddd04a636e41608ded07ae3e946f3425387d21a0c5fa8ddd1bc619f46fc8dfb0ea21a1c6ff8f4704a6198432183591f3637dc2308f9d046200dc05484f50dea23d447c87e10fd2214444c82a508ee0b4c36c859f0b4209a46e3801903290fa67ce82af1bc608c41f48ddd1f26379c14282930db237e47d28ded05820b0c6dc8dfb01521b7c33187511f3e0a927d2c3d106b20f546fa839f06a20d3c3bc815d1bfe0dac6e34f9387d237747ce82af066a0f5c6f682c1058636e46fd80a90dbe23a66ee826f050a0a4c6eb86d91bf21a5412e8f9305490fa6124826f1f3a0abc6f182b9056a0adc6fd8ded1b7223a46f3835d07d20d7c19a8dc71bfe0a141498fa51bae37e434a825d0cc61d4442788fd8dee)) (q (ReplayFast.packedGroup 6 0x1be637c8f809fc31a6c36a489989321762288c6f50a222262550caa1115d3f7e46284b49fbb3e7c3d74fdb81ea03ec0144fd98b0a024c0e385d509b13f5e12b8eb4915324644544fd58e063f52415c89510553f5637c865e9fa706a404981c69fa311247dc486b922221aa7e7c1a9020237d60a881f500fa02240e88f70820b1c9c3e487cd0ba61ea422581051be936e624c857b1b7106262f681889f9b111c4d94fcb8e4e040c3e485d31be93f2606c80288b4b164c2d24fc788da12d23f7c00b11ba1fba0c4c799031116ce2cb86250b653f16049858502a13f0e2208fb89f83071c0d683c69f7f12646e34fbd8baa071a465c8df119522d649188b49f77164c2ef81750f12187c2d349cd8b2e27327dcc7290f993ed631387070f7916be31387bc88fb11f42d742af8b2e18943cc82ae94ef110c53b41898b2e18940c44fb184ae0e720c5c18b030600a27d7c4e10c253eb63c8865e87e7182c1f9443d887a26ca7d4c383079d3e9629a81129f3f3dac48a4f9d811201f401443e387c621ec442c92111093e662c9846d0b4521e649188789f2f1cbc7c04f8f8922233e49188cf0b853e063d187a70cbd16ce2f685b29177241c45d4f6f8f3218943e04f618f3e3d3a7a1c42b1bff102c22f4dfd866a3d826fdc4431ea506260c485b29bef3d140144df58afa15026f3c6f90f7937762148f52906f225441b487d923221f26ebc92310f20e6a485c9111215371e393853a8efb166c3be4dbf85de3c026dcc1030a79345e2cb85b298f7165c2d74c5b82ba0d3a051c49d0bb10286050800d014530de39787330cbd30ce38f87230cbd074e0e980f503e9220644a88809683189c38387c2956f12dc462c8c51543248445348c79232231a40fc8c51242207a541c6990f9120d646f8834904b24844124a7783523d4a120c03d0481273631184790b611aa635486a70bb126ce3d487ca936319943d686b883b308cc35481d892131fb441d49018cf21b42477c32d10c2247c47b86f291d72a8441e48538176184a246c237091920fe484883e908f1b8417780ab054908fe02e82e90452211c12f86310c7208fc432889c908f08a44238849123a247c41d8853047e18cc44e488f9206223a474c21b1581239656e821b156d227605582e90549222e23084f508ed21a622683c690cb3e1c41d485191ba227240acfab1075145e28385170c25201613a8dd68fcb1cec20247e38e7631ea3f0c49d005111d623085a108e91b661468f808c7f08dc326865504da00641ab448d802e007c136864f06ad101636e86f287d3029c08f80c887ab17ac2ec433d8cee1b42151c04f0b5a06520ecc06d04d500260278f6e800f0024142800683af244447740cd83b2075c01440079bc60f546f6845507aa37b4004826f067a37746eb86d9052637e434a80cd100a1f8442f8de3064e0ca43a287511bfa37ec1628db90546047c0038dbf061237d21eac00904de0cf46ee8dd70db20a4c6fc8695019a20143f088f511d6378c16182c11bf636e43a8866307d21aec37a8df7094a13b47c5425d845a0f542278f8c819b0cf46ee86e11bfa1b7c6fd863f04ba375c00482931bf21a5436c822d04de0b0c1628ded1b7202a415180071bea0c246df805d105a212420287e502aa05743f1848c800f0024124825d06f2375c1498df90d2a001c19e86d91bba08b413780cd1bc608c41ea844f1f2e222c7c688530726371c3f2815d1e86212432c825f00aa00a2151cdb904ba0de419e86d9019a20546f1425d9bae379c004826f067a377411686d9052637e434a82a310a61f94424825d072a37d44168dbf10a21f8442f8de310d20c246fe874506520cac22a813510c921a6004824704920cf436c8ddd045a375c13782931bf21a546f382a310a61f94424825f00aa000c00380cd046221a44d98ded00520f5c61981d707ed0a8e19e86d9067a37741168f9705460f5c05488659bda0b046dc4805845a211c428825f00060a923f4c91f1009123600580331b8d001e6eb800910ca0cf436c80a5000e379c15188530fca240442489b11bae3774116800904de378c12e882d072a36fc6fa8293061237e46fe87450dc21c5a151c33d1bba08b47cb82a507ae1b7c6f682c31bf5001e052833d0db2375c6ee822d001209bc15188e9000e37ec16786df015a0a946df825390aa212c416400791d20a8c6f68009048e092c4d880a50046007c007833d0db2375c6ee822d04de08c468b840504ba097c4168393000e36fc1a78353017202d41e883f50ee61de430982a1061237fc42a8dfd0fd21b8447286410ce237dc1298625091910160048247067a3774116823110921f94429840491d3375c432800885470024052801f067a1b646ee822d058637ec36f82a510a61f9442482a3072623a2151c2c31bf60024123833d0db2375c6ee826f04620d3c1a983d10ee61de46ff866b10ca08b412f8007054526c6052801f067a1b646eb8ddd045a00240668231048e26c41498df90d2a273453b8ded058637ec36f8663054a23a442a83930fd20d4c47287730c8129de4e68009048e007c19e86d91bba08b41188a77080b3e5c1e883d5080a0d3a53bc009052637e419e86d9019a091c1378de310a21f8442f8fad0eb630da4e6c009048e029419e86d91bba03346f388691bda0f5c61981d907ed21a600482931bf2) (ReplayFast.packedGroup 6 0x20d621181a320aa073c43f883503e12b3e1dc908121060f145678f432109421e3848770a10b07fc5878afb15fa22067dd888120a9420e1028acea1032b3c10283c5159e41e60ff8b14959f104c83c8acf20fe085c5f7507f886e117a83ec62720f71c443e15079878a2b3c56d9077886e41c2567c3c5077241c45678437085641dc0b687891f76233443b907907fe0dcc10b8335178141e610b8bcaa0ef085c5f34acf886e10ac56a8acf15a241d63c48fbb02ea0ffc19a88caa0e71aec03a87ff11e141c6209845e923f0cc4337891f10c541be29a858aa0db02c4835c03f01bd41a62a4852b89ba14aa833c7090f8540c61258f809bff1f2c3d187c120621f0a588cb11174605c45644b1182da05d45884429885237fa1f1c33508460f8c82a50658852117a0cdc19f03362c72831c433020207ea830c60b086e400c82fc4370f953e3e3158f8ea0bb1ca43b4505b8bbe3f742d350598f8211743e550558346415282bc491114140ce81981f0a0371874236901aa0ab108c7b050538b4e232e4658372a0a32aa4403491b8d9a161426a481d8e120b42365c64f0f3512ae2f190508953164c25488c3119a3dac46787f7122a06ec25587ae8b6f1c2416545a9809e2ff227bc61d09ba3df43a684f68953164c2db85a9095206ec40e87f7119e246c36544a9895212c446789130f5d41462ef85e9161d132630e85a68977132425d85d8a09f1a7434d85d8a09b185c2d3504b8c3a13f47c685a6a06f19e481b483f866a2a32204c83f081141267b0888191022332823c46d0b4941161e283bf0321410e2be8152a08302ac16c82a09197232c43a4f9f8d563e7a7c8cf9110c140fe24c857909b140f63e587cd0f461be4619903b8f2e1efa0cbc6270e0e14620c8c1970022064281cc5dd09ed3e7e7cf9020a06f19dc3df50358216150a819cffd0a59204623486128d97129c3d746c58d8a1b2c32f400b9022002a818c67f0f3540be33f902d8dc6197a815c3070e6d40a644f8844a04f1cc4396865ea04b345c63d87bd030e408e3408488a0431e7c3d7501f82ea3df280ec4a30bb1406e2d18f8d09fd406630e8f691f1a168a80bc6250bda345c7f187c90bae1be40e382970ed1405624c853aa027020c0d581c6a0230c047b946f98e061be2807c5c90bae071a806c7070b061dc2805c04b090d241e342848a821312444834107820e0424014489580ce2252804c10302a11a263448bfca00f15244834ab788da187455b85a4a00b012c24450038bae07da04dc05f0135400622187ca9fff00640c64ffd917620ca051c06501451e9606084fe868f1e941a3877c9027164c26c84d5091e11ac4098f6b0b453fee00f818c896f12dc462c8c50b453fe63ef883a9fef3e043e44ff59eda14dc2754fdf893214f2272c4e50a353f66248852891a71ae446988ec9f7f011424344f788da169427b8f8d916623227bec61d08da3f7c2d24f79896a2a8427b4f5b8c22150a05fc0bf005137463428488954f3d044758330924f137429449238cd23d02490c1af02c9247e5548f40923b1fbc46a49198cf6122248bc7270f9124467f187c8920f137429347e781961f9c4034905808201142d8490389ee149c47fc8b5115904167e58104913719c444d40b381663de2291c2330a4523de1168f8c85af17bc7ec425d85ae0972479c5791f7d090633a8240887308d421c47e58cc61f9244ec22b1139222e336888a91cf09dc6e848e384f63df246fc229154d22561198f5a868308bc1a0433f845e0cfa1a1c22f0685097e115825e854b08b415242a1845a0a82153c22d054d11ce230847288ef118423b45a98b2616a2122c229048914a631585288b4f164c2d345a38b26168a0f8c62d03e114be315852e8a5b18ac29645278c56149a295c62b0a55090e1148242847b08a411e4159912a056243bc89510ed228646f88a09053237c41447e792221f9a40bc911102d1ff648887fc91a7247c469483d923e20f2470c91f11ed22ce48388b29147246445148d19232245a439c91910e522be49088d08fe724843f94893924222ba438c92110e1181649186049107248c441485d92462172408c89310212376449890491b7224c479489f9126227a24bc8dd092d230646e88c08fff23743ff48d99206249a40cc9031031190648e86408fbf24743ef48d7923a23fa407c91d101d1906470864091ab239c32048d391c61902302c8d90c09234646d86048b8723542e148a391a6170a450c8d70b85204e46885c2892f228424b48119146125a0acc81302b11fce408815880171fcc00547eb8fd6002a3f3c7e700153fce34a8261845609827f8c1a903ed11f6312847c9fa717bc7e94c5b846e316a1c6c03b0719211e116884696b708cc5ad4f77846a3dda2afc6870abd136e11984da9eeb1a947ba4f63846a3d8a12ac23104a9121623284848917119424541658b3a0592135c23304d509b6119826c84d308cc13442678466099a132c23304c916d62cb85b48b63165c2d844eb88d213aa243c465090d3fbe0578f3e8913119424444a388ce128a159c2350565373e0038dce86ab08dc1aa4357846e0d5a1a9c23706a50d3e11b834e86a308dc1a849b3886226ca7f6c7a30ef93fae0d381c69fd312642bd84d89fcf074c0144fe5833e0e7223ec5970f2a11f2541c7a715053f8e3ca87911865))) (q (q (ReplayFast.packedGroup 6 0x416a4a3c0470329225600980151f0117963528894894f134414b84d283af2b8c1df83c50bca2be4253800b077e0f142f281d7159a25244a384370cab396457845e583ae2b8c00583bf0bca2ef44c289830fa62eec3128e5915e9179600583c5077e19542f28027002a119421b87cb0c4a17240c685b08cab0efc4ad8ae28bcb195457183bf0bc9195621b8ae30fa60efc32a821716c1386e70d87ad1c29396631287030f2a1ef232ac6550e06396232ac6551cb31f3438f8f8120bd195600587950ca9387621b8ab88bf717ec4514dff8096353605680de96bb02c406f4b598b122d4e3b885350ed12c7602680510b612c4632886570e6d2bde322873692b7085c4ad495d8aea2572488cfe312221db257acaf108ba2bce3e189110f812bc63e587cd0e3e3e020ebcae3078a0efc10581d685530aa41654aef8b0a1b3426c4aed801a037a575c6a904d927362f589cc95d3189482c85c91a2d2b8e1df83c515ea104c5af81ff20fe2ee2567c047009616c255cc1af1571244637c89108b8722ec2e14abd886a30d255dc67705312ae67ed80fc83f318942d840fd835e07ec0fc81b11ee103de07b80fd005101fe045807f005128d6056811092bb1c9c270853b127b174c3e449258f963e5c3e644978af21c9c3b7405b8bf6137426f88cf11aa016c24b491b8c8e0d42458c42b0f9522a604a815089571aec0fbc8db1089075e1028aba80170efc1e2800b03ae2be457a81f7094f1f4c57b41f7877e0f1400581d715762bd40fb821b146907de1df83c50016075c55d8af503ee2bac2059065040a2b320fbc3bf078a002c0eb8abb15f212ac5798af507a2081456681f715de129c454891b15da11b4458855b114e022c57884870afa3ccc3b887ad0de2406a458c8b1114e2bc42be90089237161484348b18a8a15240a8810315e122a606084130e1220743b482cf11520a440a548a9820203d47b148a788da124430b90191ed222c43eec8a90f5a12d2253c3c50016075c1df8af915ea2bcc1dc8ae909562aec1028acd03ee2bbc30b90450d560a5c36486cd15da12142ad846d094e15f457887a589223df425a88a7112612a60f08f68894f054473a810103c62b8c78d842108ba3cc20fbc00b078a0efc0eb8949128e189c383900d0b060a5c0a981510f86034c06c80fb08ba06bc01441d780160efc2538b5f00160efc25381ff177207dc00583bf094e31d463c83c509561e942548fd103ad12a60b7861f1186169c2d282130efe2a1c0748c6b08da3ed463841d7877e129c0058c3510f207dc39c800b077e129c63a816f077231540cf8c790f3e0f1425589c9138a4114226826f1e8610dc82f87cd18b21e8c37c8421186619546a6839d0cc21b243bf825b0fba39cc254892503ae1aea3d2c9c9138a10dc82f87cd0f4a1e9c3d1871f0d0a197a0fbc00b077e129c48d81f703fe2ee421b89c9138a1e92450c1d503f11e9632a905f0f9a1b8c3408f8083ef002c1df84a7114231c448d8c7718ea05bc30f8c79077231543cf83c50956411410981ff150e2ee449e895d03ee31ac236855d156e169472c8e7500e223242c388b30206052c3aa87a483ef2ae421981f6957302541df800b077231548228c3515720a4c55e8abf8bae417a55ecc771bba31642108abd02a2040c639854b086e39c255ec1d31392271421b81af03f603ec0a2805300512ae661a893f1bba316421084371ce525761df800b0f5a31e249fc5cb0baa135a49ed05b0eb6398248dc3bf094e002c63b8c7502de187c1dc8c5518f21e7c822877f20b607fc3ad874d177210dc8308e5f0f6e37fa450c3bf094e002c63b8c7502de187c1dc8c5518f21e7c450877f20b6084c35586b1150e31ac04a858109a922864e489c50c4e41643de87a70f463d5a253c3bf0016129c2f2c21716c5129e1df84a70016085c5ae44a7894e1dfc00583bf0fa617923fbc7f900e9195683087bc8bcb085c105895b12ba2c6c5b0906120be1be43de44a78826117c253816f00160efc21b820b1635129e00583bf0772129c10b8b52894f179430b85a7119a1fdc10586290f3e067c254905b03761f4c3558217044201c45b08b1b16b2290c21b87cb0b0a1724409400b801641c2113c20f145d002e21583b9159e089c58883c50956387458e86170c5210dc21a800a81db19543cd40e9812a246a005c7890b262afc55a893d127e2af455c9055106a068c3cf887b10fe21e407680f101d23dac45089130b4e168c810817702d6129c349800a963b105c30b878902e2082c2d388c310f210dc0cd8b1d1ec22c7a70ec3c5044e2b3c561d0711586082c21b8b289623089c5679045078a0efc1dc8b1115923d0c5b68b7504162cbc19a822114ae10dc0d7834f1cca10845a881f7a0c6175c3e541af83a206bc0fb4e05866a2f3a113cacf174e2b3c5cf8f4307722b3c1e284ab2102089c0b8878916e22da4595819b0f3e18b482a8835040e12a443d80e114a62e247b58095099205442c08b929b8740a423949218b0a054a214c42b08bd089e56783b916d22b3c113842916e1089e8408171159e41141df83b904de104c830897312ea0cd41e890851caa089c09a81290276381470e8dc3015a00fc02f802910730744490422783d611341138839210542161a887790f81420e19a844d1caa0c9c21084371cc942061e28acf1589) (ReplayFast.packedGroup 6 0x1874823511f843e088c52950f3a1e608341088a38a1e72b5c1128a30a18b08cc862508f84f23e821f1c1cf07c502e630480b8956f177455b4f7d8bba3df273dc5e92041337e10190f28acf159c66f45958b8e423a0acc59502b11fce2ca87f28ec31a643b043af8d4a39ea120c06b075d08a61148240911700dc4454ddd8352377223ec5eb08f90d2e1a58fec87ab165c1ea45278a9e12442934ff58c2602e605c8ff4920713744814e8389ba338a6f2c14b1b9302542c34ae38ca2192436a8dd90da1255e571864908d219642cc8027004607ac1e0841308be10ac0ed86130c4a1e6c3df870915c6104c1dd8957037e16640e284670bb2117c3e38dc9040a28a488f89da9b93196432486570cba1944841897692af2b8c1e2913715c600543288649003a255c6e483c104aa376436a88e7077609aa6ecc585225537264ab8ae3002a1944324801d0da20eec13583c104aa239e6e48de511ce3a0c13e8dd892af26a41028956a273119423385ef09ad44de89b8205040224ea89bc975041e24a2571cae3041608144a041978b06065a1f7c3ef0c2544d641581e8a26741e416551238f52448a898cef91c720b6476e512f8aea065a896c46502ce05b42d885ed1299065e2328469032d44ae2328467012617bc26951298afa449e23484671b8d449638484150f7d37966e48de51d1e09cc75d5121840a25fa841d0830fb2197c4ee91211415448e0d685d8a24325fc8388437040a267288ec94d221b085c4b550838cbe27745144eb3929e08544ba4b11a21a25d2571c94f03fe25d24eec0230faa1f4c5019071086e10d42158997056626e4571911d13b92b8e3e987d5140641c421a89b9003a26cc1368437132e1ce423484671622277407080e30a7a24ec2bb857b1426283c838842b086a26e421b846508d2166401380231d6611b450e86251ead27763e987d5140641c421b89970e7226cc4ee81a3085627a40e7841703e220c443e88350f3e10d44dc8ae3073a095c841511fa0e210ac4f48435137210dc4cb911d106a0f044e4511d88d2119c07080f10a86285a88dc9f108da27ea274c0f909d214f288cc7130c071aac3b443e188821f2a1efc3e10c060f7a281c04b0d02140a392c20f146d1c8639287210cbd445e5ed820517014456006800f022d444e518821b1569089e102820b044d444611b823507ed443e3be865ea21b080c4cb4d4d80ba3532471c22b11c524264848342a217085410e8ad690cb21941cc51098746441e34f8266a20b1dd41a148a78bce229a872c28f21c9440e3ff8842a1bb19cc86e4aab8a4a2aaa880c20f16fd43fe17b845ea1fb25044aa820b12e943ee03186a504d543e6266809ca1db43b45ec50f7931e08144b550f596fe082c56050f383fe081458350f18d3e09aa877c06300be0c3a876c21715a543ae5eb846d17a143a60f083e8a1cf219412250e58d3e018c13550e38dbe0a92870c20b158d437e15c87c4a1bb00d412250db8d4a099a86ccf851121435e0338264976b313c1078bb4a1ab1b7437a50c38066079c86150d380c609a2868c06304c9433e34f8268a19b205485650cb843a086453250c99656089451e50c7841a080c1088a52a18b09a400e865ea1873e140644bab840a2eaa860cbdd217f081466d50bd80b2429a85dc23901820a6c16650b98d4a09a285bc21b17b142d60a4858aa1671b8415250b18e8a42be34786baa15b017417990a6a157017485350a9876a09b2853c69704bd429653081ff14911f9643088e10fc9428e05b8f62a1431aec84fc8db109d29be537854914d92b2e84f8bad1596088452c509fa13e082c1078a32a13f2b741038a70a13b1a945ad4399806a08f21cbc3990b820e5a84dc02f1e8142667bf86f489571a3c255509581524252255c6690956425a815c6e30d4a1d8c29a902aa12f00d47a050958dc20b6c1958f9105493e8602e8fa0954b2a940654fa18d2a353616f832b1f42097a318c6310c721bd2676c89f1001338e248854f0a510ebe2eb87c90f961a9418283af04d9338601f81431a99337e6718ce10a9e33b22b3c5610aaa159c66f4ce38a92156c67150938a76150c0a3858ea123131c33d80450915423e2ea84bf038d406e2ee901aa11b056c05a80288fc7198c3f1508b8f3e1adc3d740898bda02240c381c6a0f30acc05882d09847011433d84c709112b6e35986b118452b6610b8ad895932b245f79079174d2b265648b2f042e2b6a844c6b3210f0c64842c2571d75420e4d787d313513816312862717f9374e34086850f7d2ce65c586b31671229e2ad88a69b972cf43588b389b93372c13f8279050637226e5cdcb050209d46e94dcb9c0a372a840c68707121e6a83fc01101bd419639385890ee14186020809ea08b174c2e4857b09a14026312800a9fb71acc75d4f9784ea09e474547618ec20cf27abc1db0c253cc600d801d1f012b7e59e8baf03fe2b7a5e4c205179139ee17d826686eb1e241ba4e75a06e1b4261dc00b0795159631287950aca31ea4eec9db0fa6277243bcc390fa630ea1bacfbb02ea233443b83749ce72a1c1008bb8963f291c1078b1e9ce3081410d8a5e9ccb2a441008bca9c0b09ec73d4bc596c62dd419a8b6c959308141058ac895f32ef47028bc495eb31e465b833519352b361028b6a9307007c0ca495b804a009c7c049498f12)) (q (ReplayFast.packedGroup 6 0x71a2eac0930bde175449f91e50da103de4b189a701ed261e4c382051189269e11a8231082616da4b1c09301ee0f144b182310466194c32589a70da2239a4b1c0f7046208cc329864b01260f1436888e7135a1f4c4d540f781ee0f14571496192c6258421189549337440c114447d840a266a07bc0931fd6472407b80d701a2453c3f08551078a11f431292490012104c3e040ff8af603fa925d24b167d494605b82b2a49f073c7fe524d96be20d45b840f78126052c7f5847d0c4a11fc07b818908260f1412a82d105923d0c7bb524b840a30ba8bfd17f11cd492604985ef09a6135c2c281450da21a7c8a34ced8cce12c403c8ced08e5491e8bc82cea48b177c2f18c74a487010c920c67d04a948fe0249232a47b16742cb8194a4771eec30952398a120b3a8abc5ed030e455a91bc77906a137d60d48df483e3073c0d1842303e13eb63128e591f5a1ef28c2c38f2309460691b82d123020b2291bc04d22f209541678645016e0bf4159515d801e04420eac44303aa457291ac03303ce0322919c38922d948c627a922f814e032a916c05d05be097a915c5a106da31ba914c6a92039489e31287bc831b056c0c64fb18f3e3ec22ffc5ff03e148960d481faa4472d5c6328205176d467e016866309ea45ee258847287db0fb47b1516f80ca01a42ec81c30791455600d8021021930ee61d83c8a283152c8aa511f842a447a845c5e7211502e630880b8a27f102c5a04fb9886a3ee2826c5db2099168e2ed85a2a08f16148cf46ed8bc645ba31fc5dd208d17e60a191408aa317bc89f448d8dda45ea1d6c3ad05ee0fb4246863f0565016e2fc805a89ef154427b50258c4a409280fc5dd203d12de2ee84b693bb19444ee522189c61bba90fca9f0fb22aca67eccd10fb233f290ec2cf22f20b2290dc66d1239486600e802308ce043429e515b8bc6456a274c57b09d120462cc8810a42f1a8c39b52158f921c9c39185970bda3f8c2ec801b0945484e0c48a9889c3138429f515b8c2e456a2d1c6170b45098e13191468a0f143c283853aa02b16fc296457389c215cc80a521188822492907c78923791f3e3d484310f9d371e27085751b8d3b462be8dc69bf337e475482731da137de2e881ab1bed483672c8fe324173fb46194d17812a47222dacd170b6a17ac7c552098d022ff2241c5ed202616c42418028a40f01340ca52059506469c7ac87bca407453c0a5484f91ba213a6e8c5b11ba2345a8ebc62701b61c448eb52018296054c2bd811688ff17bc0c3847e876308dc11983b0a3ff1ca48fec7070b061db21dac3b50bc942f613b90bc87e308dc11a83f0a3f70e8c3e551c98b0247228fcccd3040a2df28fbc70b05a147d633d86d0a3e73fac0144fb1834610947d8519f8ba61724366919ea3e3161426c51ef840a2dda8f6c1a303e147ae0488152a3d3156c65c51e780be00a28f2c58509a5478e2c18152a3c3142c80551df80fa453c0a751dd8b0614728edc7a9088a1f2a8ecc583029d475e27085770a3d47563348244a3a70d0c31a8244a3a3019c086519d88da467408451cf959e037a23fc47f120a2b3c58e80528213151c08451cd842246fa8e5c2090422080c56251c981b6054a8e3c0ad02a547164398826a38716143b851c196620c8452051bf84122b128ced19d237546f623691ba995b30343598caca377177c30e85a2a37306ac2fa515da2ba184a8dbc681090946d64c4844b0f9546ce24c857b228546c63cb87930cbd3f1e2ae8fc6a2bb45741fa91af8dda13aa8d6cf1b09ea384a3f0c4670fc146ae3d484450fa146a63d487c8a34f19dc3674323a34e313c1918bf6a34f0c5418e8c2ca2c345844c451a58f2e1e4c61b51a3888a3ee28d0c54b01e245527fec54b01e207c47fe9154a33f025426c519d917623228cdc04922d94666354826aa32f413c367519581c620d28c9c64b0ca61b428c8c0ad231f017c086492181262482344c0510d11463637382b2a317374c2425189950639d28c3c387230b013412a5183899a1b5a8c0c2fd1eed45fe827833ca2fb0994133806b0d5145ee05e82b28beb12741ea44ff846208d416444fb89f617d427f4919898224628bcc68304a945de02f8098a2eb0eb41ab51738d0a012c5fe51718f521f3a8b7c5df0bce339207fc0ff02a145b63438254892f1c9c24b516b89320f528b4c43108bd459e44984f8892f23cc24b84e70d8e3fda8b2c42b0f9941968328768a2c71c9c3e491618df21f0a8afc6810b5113a624c84e8a2bb3dec1fa40ed8c8a03b28adc7890b4d456621a9070a2af24140e351558e2a14aa8a6c00d001e04326e5c4670b3217625c3d14d0a922e1a494c929044a25d259ccb390d6e372a8a9c5970c4a3d128a8c955042225d28a7c0d101ae00a27f5c5ed03023faa8a6c5470ab62e624a9c9730422254a864d0c72191127e24f8586a29717242eb87a90be54526322864d0da9451e0d5806ea28b17bc0498fc0a2733be478185a11cad3ef62e38fbc95c7024c5719138a2871364269867b17f9450602f803f0139262639487c892bf17bc0e38097078d23164b0895f005101ee46284b480f301e4000807a930f261c4c48028a27f06ac04281c6887f10fc7a94fdf88921f2a452c57b1fbd07b631684dd092212d445288b5119e07b4294513d8f9624942e48564a2771ea43d18352a08f) (ReplayFast.packedGroup 6 0xec487c1570eea0d944874e998e12304a646d0290451154e646863e8a5b12442a9852c9933189c3888c12991b230c45a81089787005c06f4b6b8c4a184a566cacd16d641dc6464b6b96d6087464c483f8352074c41f8f9c959b32645668bc2810b021426b447b8dd213aa06cc6110c16160423d80d90a3537fe2858dfe9d2b1a1c8c2489d8cce45ea152c6970dc20bac152482d9f563e1c416863911393a0674a8e8104f637e274ac239050237e2737c25f213e1ae223cc62308f214623e8c4490fa139a608382fd035d399e03382f904c9398e7c089889c9b166c1aa4e49835207d2723ca9f19ba0c7c6244e1d98a60c6c5594e01824604746da4dbb9b7604bc7004df78bb23db490b4df5835a06a42254aad834e37da54cc5831231298e5d981ff15c912de23684b68e071c0c81d407d80fa024c0df901c94a30a3487848bd8082065241bc83714c637d483b8a98906f29441028aac8bff18b445c88bd114620dc2ff4df5955a08745284ce58b361762609c4110f8524164828dd09817035406e802884a7094c44e49098c6618f44848244980f0be434f8b5a91bf19ec24545cb89de12bc239456d8e7e14942b643a98b960ea446f4ae190aa2aa443591d295a71c2c28e48df83b209ac03585d88fb70db446f44c7898e1f6a121c271219a090a53dc12d0a4a29ea55ecabd218e2b4c8808a4895a708041028a9a957b2af486590b714c12af68648b2086d3005c007809c86b72b8455e8ad306d20d6c7334bb194862d7c1078b1a95c32b845d88ea706ca3a525d8c35d06d63a62570ce471c920d7c7264ad3957a398c1b18e6e957b0db41b383611e2929d63a090d4939b18bc54d49af935e00e401e8e68935f392401d8e9c935b071426780a093571dd41a0499b8062266c03a42a584be000c15248819bfe338426948778e4e3fda3edc67b0da91c96617872515c2085c59f4725985e1f6c9258bb110ee1c94610487790ee104c44048d9820615f46fa48818782301c1c989af135a2cfc0d4906317f637746098881069e004470e4881866a0ffc21084371e2121de1dd8c0a90e7017c51a483f828e1fae0e881f48fb729d4617821b167d1c9610e8b3e835706ac272c0fb03e911fe04985ef0c4611e44e6858108fe134c0c087e101a613922eac5d51472086458345d58436087451b45a999720874672456b9fea1f222a8c39f069d05e60ab817889372a4441f8a86847743cc5698725160d066624d84d682ab1a148024115907a08a207bc019003e0442077c00f135503ae7a183c1033203ac0779077177103be1e080eb0332024c8e480f70b52035c62c8b5f039a31c41dd8c5518f21e7c92285ef236631cc0d18423022a03bc838411598aa068c63a8593012617bc8d98c730c5616147e2914301c2123c08a917e81df31dc7fe8abc81d70f142ea8ae30b52035c70e83bb033203dc04991c901d633cc6498b9317c632bc4408cee81d716a406b83c101ee17541e28ae30aa206540aa8167012647240cc80c1226a17bc8d983bb089a21dc5f78c9b144633ec5138cb715ea34045d381cf0c3a0ffc0f48823104e15ac43981f10fb60dbc07780eb11b208ec3f5487782ce030443b8be7192e2e7c65981cf20aa18841ff81e9105221fa43bc0932392035c0b380d110ee41c22a8c0930bde15440e381a7229d21de3c485df09923dac48a88c3116a21e404985ef2366065400c8435022e3f148c086b320422f0464a91a110ed46065f68cb520aa326289ac3c1078a30ac6138c2f1676300c607861d02ea3eec1ff81cd209344d446645a9878a2b8c1dd83c103321754049814b01c2104c82485a901260f041e283bb1242052c20985ef20e2462421a918121ae3ef48c651e5869e316c0b081c6a31b135c7cd88e6a093024c0a58fd30352418c824517f98aa07c462c45a9975a16a4617504981ea460455c804d059246341684af982b6076a2d4cc09180620d4607419981ee002c2ea80f70126472457185a9033206a40d381ab229e24840a9857b2092104c8bf820517d606b40d381a907822ef40de8f4302ea2f3c57c834f07fe398a8bfcb2f17522e5c5ce8f4320e210d45ba8417249e2d42824c0930baa2b8c2d481ab034e453c0a580e1124206b40d4819901ee1f4c1e0841308be105c8248b2d16d62d8441a8f4316e541261028be917862eec7a18fbb20922f3230cc6170c32186c5c845a9812617bc0e385a901ae01348bf841305a145fe2f780930b5200340e380d70296013400784130dfe45fc164809324023774159517f85920bf422f4f6583b209ac34f84d6935702dc90e45a98b521914387893f2466104c7a19071059610d483c493f88261efa2d4c3c1012617bc0e380f7239216a449f849b09ae06542ce904e927f104c1dd83c1012617bc0e380f7032a0064135815d02b6167400f8255239216a449f8f6505961c24368917f13553d961e08093239217bc0e380f70b52065400f859d02b6057449f83bb003209ac12a82bf1eca16147e2876d08be1bac1848f4305653d9604991c90bde071c07b85a90da2239c4d5c4d5028a07d44b189a70fa608147b249a7840a2eba4b1cb3f0fa62cf249fc255012647242f780f723662b8c2ea892105a2487436886e709ae13ac32f85d30efa1ed430945d581ee024c8e485ef0c96194c0098025078a2ff41e085d5032a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ba27bc49109ed239601e89568b9704f447241f19e8607c2131c6711d4d01ee30e807a8107020c13140ff8cda172a040c08101fd11de33a8476941f0c1487949fb86ca3c524f9c39f20c527b60a28dfe93bb050c8c849ad852e26b223ac67108e9274e146910887db0bfc1f6497188d225c205cc60d017126760219254817b02f48d74993a24e00524c8d1290029118e897801480b7118c02d44838c46120a0f6c54703d913de2ee84f6931f17b4812498b8c3a40e24c2c0db23ed25c690c801492db02545774477807a11da035c26d00d62fd24b0c1a901122ae2405c4511015255e33a8dc304512556183909c92a319bc7a040ab85b202ac8714945806a13cc09080ca925324a45578b1304262e92494c9291476086c5634929844224a24a1c8c514652506337909a92573bc474883611cbd24a6557821714a9239609d812f1c1d2316472821304422cea418c301214520460f08f468fa31f4466f91cd21e91f463e88b21156a088c59547d1a21643b22fdc4490e6a1f32085c7350352112408587d103fa174c7ad447d8bbe164c3158491237900562fd801512ae11f450145fb802a07ac1019150804f161436a4015804e00544a78975102241dc2fd4811842a280a00ac5fb14ee009c00a89e8871f31ec1c785b0804f17ec01380150fae41dc4f085ffa002175c6fd45fb804e00544c589970fae3d0c4c7454f8126135a23ec205042225aa0cbc2171289009e00a89ed004e26744bf8a29043a085c5058ddd12a1009e8908a28802b065c4ab8197002a41dc4ce4015832e005401386570cb219743288649210625dc83b847c804f005432b89dd144100560cb8015004e25d44a781ff20ee265a013c015032e009c102821720ee250a0f8d0771021009e00a819720ee43f200ac19712e224a4495854f1bb225b42f18015004e008c00e83bb118a1e7c83b8015004e008c00e88c507a219444aa896103e2038407889590e5210d418983c504d507c60d184910c5607c42ff88310bf6338a2a7c92b032e0eec83b83d10782153c102898520ea264c31288109257065c83b89fa925324ac0cb8023003a10dc7dc8111157d12a610d8836832f065c25489d31282376449489751bb22644494c21d125127be2f7912293b724544388f4a92833acc111894093a7272425441978cb2197432486570ca212a40cb908313a527264e489d3945a1f5c51049c98cae196432e86510c92420a4e0c1011c9126a62c180db15a5261e2cc84670bda448a0cbc4a907a225c432b86590cba008c3288649003a26a44e089870fae283c7e88fcd12ea0acc4dc826d13b60ff40e682150432253c49d80910352065c5098529116e209443888931ed6274c0f0863f143a17b46f387990efe3d2c4e449d38c42151c0f48f6902ce11b40e385ed143907e62f681f88a53151c26e849102123abc29449c18952274c25487d7162126a64e084a91352274e5148211133926a64e086490ca21b5425487d7141e26a435b89d30e1241724e9c4a9132e26a44b88023003a26e408b831501e238ba4e0c6490ca21b54254801d130e1f5c50789a91fa23f3435b89b904d2276c18a9084930f28a410e897e895312a44c389368953280c50584a90cae443487b89c113de2b8c88e49c18c92194425286d5134a282c35b8465003a065c7e68fd113a609ac4da82571d9e446c1e68189078d12a64b884650cb219743288649130e24dc4f9894d140644dc07489ef1d0621bc87b8fcd13a625ac25483c30bda18946f389c10efe0cd41ff912d06e53a0e0cb89f108ca03a44f7849107a222d48038e830e2646a492e8fd121ed497632b80230ca200744da82b304da3abe17982e505de3aba89bca0b0cae44364ee8a06942f0c1c08849fb92ae265a4f9d10d140524ae89b89971256086c4aa49879406086c4b5454f802a009c011801d130d12a6501854f13f6185c32b86590cba194432488ad1186420c503819713f627c488d84a90c7d264610c893a928308744a04971942e26444f9821d12e126464ab90771321490e14a9242a4b702340a952598dba19bc3798f7f21351c7630587c28e371c6c31c871c87e70fcc3e14de78c4a379c63d84650cbd495e33284b108e949561489232a45318ac26e86052451494e6f08aed825236f251ac0ad15da28d28aec195001a4572927d05b0efe449248dc91b04a9492e6e682771cfd3aee18c8eba9f5f189c7d7524983ea18446dc43478f260d1a922c68905313d3e0cf8f4ea44b11240809224a45322b427e443f835210fa90bc815213546f646788c3237948065fa922880f717742368547092201ea465c7891195474e44388c70c7d4726266858ea31b21c41b9487b90e221ea8c2c8791ea146060568f3e91973eec1ff8175119545fe7bf82288fbb1f7445c489d806222728bdc71f0ddd44d675a8e2d05d23b5a882c6a30a721cda880c30521b543ce1d190da809f013c24350d58382002426b50cd838606f42ec50cb8fa62b32864c26721b61e9c3e44abf957e07ea85bc88710fa0e5a408c023004e076c408509f8f3e207e0ba861f129106ee40f81ba95e71894579506387ce0ddc1a8503b8fae314a814c50b12313fde33d9004875717641d591989feb17b463d4475807611d2030c061037e026278ac157220939be34a8e6e9e2301148114b0d89ea16845864ea78b42) (ReplayFast.packedGroup 6 0x5245098d1e817f0674307860d0b321674022817b1ad208cc031914f017d001601c80411b0e19a41b68245108a236c0028d8303fa04ac6b4817b8082361c34a8275033a011442288db10763eac11c85971af648b4695817d09161294261817b0eba36120bec64b0d022b4c166412b833a0114119828b00c602742618d8502fa04ac171417d8b3216740ce80450466018c01480a5051601046c38669048a210c7c285970196347c56980d517fa190c0be41fd833a01140208d870b2e13b47df8bfd2412129426186430c9636246c2874f09e6347c5698d2b025605ec6b4828b02fb0674031860f0ba209ac1d18099077607f41db8a5b218e2a120bdc66904ea1a5435d4005807201046c3866906da091442188511082206441d8fab033a08e42cd85970b3a16841c68475106e1294121826f051635ec6b48695245a34ac0be809b007e347c062817b000a055c7f98d7d07260d4c1b3c377059105f62cb800b007201046c38669048a210440c81b7078605f410c8c62848713b42cb8571106d01060ce8597052e42446c1803d0cea090c0208d4306ce12ac6c685a1106e0db4122884310a2206c1c6847509da12942b8c0a106d206dc0be80c520d6347a255c38514590106121819d052e183c2e881c1008202648bb80631ad235ec0fa827115950d9e6bf8243033a165c8488d830cea00f414b8367048a210440c84ab1b0a133405081b703c605e40be8d7d0b4236341bd8a2c895735fc121819d052e08e430685cd0a8a35ec16482cb095634ac29e812d0ec2362c384874b155512ae0ce803f0b2e42446c1803d0cea0d9c12288411032090c14b8ad322ee08dc0db8d7d03c605e2121c2390baa0b2411c819d0d22350c2cb90911b0619d401e82970b2236142668147095615c46bd8d2b0f6e1a7c34c8d8d1ad2362c1b682428b2306742ea86911a86347c2cb90911b06078430686070a8a13c428d859117220e145fa46918b2e16740e08041031d17560ce85970b3a00fc06d81491af636142ea82c71afe11543488d430382063a348c19d0b2e42446c18675007a0d9c0f184088bd316841c684750ab62e7a2eac19d0b2e42446c18675007a08e46c482cb09de0e0c6a1859106b20e141228d8d108621441c64591833a165c8488d83145a48ac6c644ab82920b32171cd2b15a604dc68f419d9af63444017827d1c5e20ec422883d1f56236c43084ab1b0a04fc0ce8d8b0e9615bc1958d6905a60b8c6c089d31b0e19a425990b0833b34442558d85027e00bc13e8e2f107a218442288db108623043ff8d070b2217546c3875d09660674198822300f1175668884ab1b0a04fc017827d1c5e210c3ff85970d3217546e18233002635a402c8075094a12bc46f8d828bab34442558d85027e00bc13e8e2f107a218442187ff10a208e42cb859d0b9a17146c482cd01fe1d5c6c183310cf6012c577844d0916450c0db80db031e1752255cd11005e09f4717883d10c212ac2528e5f1b0e17a43b286931a56049436986911ad11b4e16f832b0da61d546c446d39b0e1a648d346939a2212ac72f8d870bd21d9434c84a5005e09f471788430ffe3e1411c85970a6a1b4c2c685871ad204640a284ed00b2347c16680cf00e6085410b85711b86002c4ff45e99a2212ac72f8d87094a00bc13e8e2f10763eac6c5856f0bd235a4092828d0d3e34ac2b886930e823622255cd11005e09f471788430ffe08e45888d2b1146347c166813100ea01646b484ab1b0e19dc3b386d89147344413e802f1c5e210c3ff8b111a56051450b8d8711463a0c349876520dd1a4e6c38d110d26362a741c73920de1d246c54a1784fa00bc71788430ffe2c44695884511b620ec7d586692162362c50b8d6900b21a544718075063e1aea255cd7b0472347c166902b1b161d142554e5f847222f472f82cc914713b428588e51b051b4e14689548d7f25546c54693805e09f4717883d10c220ec7d5856f101635a46c0830313a51a463b2828d0dad17a6017827d1c5e20f4430883b1f5615bc6b4828d0d3e15c46c4874106560b4c1728b5b1a5515c633b87670da515be17090bc833b04fc13e802f0cd21d742598b110d761afc2b7807500f215c434786930d2217a426e819d114622e42974e5f8b2e12942588d830a1246da717cf41047a19cc33483591b1a28b46c34ced8d32370a45ec59719d90e0e2cb859d070622f2571c38315c5383e2cd85970f3517566888d430ba217140e381b90baa25645604a2d8b36165c5164dff8b42350a6e1c59b0b3219dc8164ced894a12c42598d8323c236125fac5a11b192c4602b812500e92bbe2cb804b11be40a42528d85027e01e2571c04724792b4e01f85990b3a02b48f3456d824e13bc2b64abf8d2e42b44278718956b3e2c74a8c7a94f7095c35b8ece821b0074011810c946717747cc4a2fa352112a516c6790f3526e6017823d220601da4dac7a9089522fe11489511e3d15b607f84af1f0622fc2b6415d82ba063a4c0c959160e2a6c1098b7e92b3447c2ea8ac5044a28ba497c92f1e161d34787492f8e7a1d0c78441979372065c4da821d12b1065e0cb8981137208144ac4197925e26e400a8103086e07ec4ac81a9032d24be4dc892f04362562204c4090489285e05681450a6a019c50b43a98bae0ea250ec2e514f5284e01990e892af00c467640ef815a)) (q (ReplayFast.packedGroup 6 0x1fbc551868d0a45098e05283db07020a146cd8a0f1b4907f605f80a507b602a40608d5b1aba0e141d18d6703fa098c16d82d91aca1794693426393a63584119829b0b3616641218d650d4a1eb43ad82cd1faa314a121c6e100821d14347885b11ba1c5a0fecd5d060a064e2e787c8817f02fc20a8d5a82f309e46b040bf870235241c08d6d006602a405f80cf819e010205fc2d504620a6c060859b0b3236941238251059e33b46d08279186e30cc3ad8bf8814b02a405280bf02f20e041c48d491ada369c16a89fb1f2a0a820bccd551ab634fc16a83850542359c42a886b13f502fe0548359047200d40bc8157017d029605280a906b202fc019815702f2064c6ad8855070a21ac4fd8d6683270a8482082d31a4e05f40208d6482fb1a941da8b5a82f3242457082a6817f02a41ac8d491a7e0e1401a8d530ce6091441d8f87017e01046a840a5814a0e046a440a5815200cc0528157006602a41ac83430c7a0a9c067c09b10b102fe7c387ed054e0a84820863d05aa0cfc1a1839302ae34942f28d40814b21b404dcf851021010616d90b2800b00146ab8041014a026c1c09242813700146ab80a5008601046bd860d0b36165c2ce86071b0e02fc6c1809b1a3e26746c6838307020a446a191790b42362429084f5184a31bc13c83651ad235f41d08352817f00146ab80410582165c0028d571f12029426186890082183430382c30a3d02960208d7b000a355c306859b0b2e181c6888381014a06dc05f8d870506026c1618d1f1b1204c43a880cf1b061a247c4851f0afe16048408ab3151220dc3c48d8c819f13d44ab40bf800a355c02083811a2235ec30685970c0e19f42558293033a36341608f9b230e003468f82c31b0614846a18d8909ea16846128c6f04ee0d946b48d7d07422942052c0051aae01041c08d111af618342cb8607014a19f42558293033a36341608f9b230e00ac68f82c31b0614846a181311b1213d42d08b0d071a31bc44f816d101a033a052c0051aae01041c08d111af6361c141809b1a3e04c41618d890cc61d440528d830962467c27a885111f623c431886ba814b00146ab860d0b2e167430386891f12014428f81930afe16046a18a3b151205c441b409b800a355c1608041813601040028d570c0e0e2416287c4813701040028d57049e165c2ce809b031e35fc68f8d4303ce181c02080051aae18342cb8379071235f46c682631b061a247c480a509861c4428f40a58b2e00146ab8d7f1a86347c0f3804106f235f41c48d8d04c6360c34484ed006635ec1ac8d110262033c4038817037205e204dcd7b1afe347c0208359000a355c2e885c5036e026c6a1803303ce0de46be8179103220241f48d2b038e00cc6bd80051aae08c42cc859d00be00a405288108137010400283871aad0106307859b0b3a01041fa83f7073e0d4a020cd7f1af6166c2ce83551afa01046c0844f07a6026c05f8d11000a355c0248d7b0b2e06746c3817d050622f4606800b1939026e2ce80051aae165c9038d1f1afe166c2ce83551afa01046c083d31a86079c1ae8b548083166c2ce83551afa35fc6bd80051aae01041c981fd1a3e0e8c6b4809b008601346888d4304ee079c1ae82491665026e68f8d7b000a355c923819d0522361c6888131005a026a0fec0bf1a2200146ab82c51b1201241c98d7b033a0e8c6c38d6905061d4433188bd00b21a548508ff28083166c0208d1f000a355c16285970c0e42043e2419d852649020bec5970b9a171426b84d90a161a2205fc0051aae0b140028d570c0e26743e24041800a355c06080411a22010c1489246808303042cd859d06aa35f46bf80051aae02fc6b48041050a05f4026921c82fb00146ab82851af635fc0608d4303ce2ccc90e8283001a43c46c34041800a355c1428040817f35fc060859b0b3a0d546be80051aae165c05f835f2102363205fcd7b04ee01c46bf80051aae165c2e685c5017e05f4005819d0d123e2491c84d8833b361c6bd80710b9a17146c184d70962115462e417d9b0e01c40028d570b9a17147cd8d8309ae12c45ff40bf800a355c2cb867d017e0a4c51691871b0630046ff8d8c817f00146ab82310b3616642cb86891f123e6c3628701059d026e6bd827700b200146ab85971fe621343ff8075094a12c47c48d82808300146ab835d06be350c74a8d8c800b00146a18691033900160208d870cd2067411c860f0b3216742e88039000a363404d8d2b03ea35ec05f827f025200fc717883b108a3eac46d812b1ad208cc14580630052453c1b48a59094a07bc8588d81141e362a0bdc95312cd04ae34a922c8137026c0028d8d033a08e42cd859702560e143db82cd0f36192c569412b85920b2c2878ce0813705ec6c180051b1a01046c3819d0c1a173430385c51b0a1344256809b007e347c28d81e109e22e1204dc0411b0e12b411c819d0256017c2cd8597013a026c13783c311ca1e6c277867f1b1105ee0ce80051b1a00e42cb8045120e12940208d870cd206746bd827f1c5e21140bd88db1ad242c414586be8257050c05fc2c90f6e0b32002c0390082361c334819d0472165c1b6824510863e144288005023202fc0a181471a3e0b346c281e10bd2033c6c184ed008a482205fc005007201046c3866906da091442188511f0a06746958d7b017e360c23a84ad1b0a) (ReplayFast.packedGroup 6 0x26e6ad827f1b41011630685970c0e1a247c484c10a3d01060208005048a011469f809b04de09c413e8d411a161a9417d90d2813701040028245014a011469f809b1a4a0d6411e883b1082210c41e880f111e3e1443080cb1a820a841e8840d017e352204dc245008a34fc0528041000a0d64418817d07a210346a08d4904e203ca022c24500820014022817d0136116c11a80c1106210341688ced060202dc0f08d6d02ae16642ce8179166e0a6403f8135149105e62cb800b16620b742158d9a813701140f382450082001411a80c1106210341688ced014a0f440be809b02ae0d642cb881d080e223455483991ac2115c3ad8b3d00162e020abc27102f1026e1ac809b1aaa03ce11e822d1081026e1378955045501161228041000a01141fc81e701e6055c137809b1a4e34a413e86a505f6434c684409b848a0294020800501820fa44038aa905a209bc11a8ced0136098c352822b9aaa09fc6ba409b86b20e4404d8d5507420eba0abc0f307f209140528041000a1bac11a80c106b2166c2cc815707d2201c4048aa9111e0e646aa86a50542197c16883d10cfe100c1c8844f075a35720abc3f90dd608d41ac859b0b32349c694823d0d4a0a84420865f05a20f44447867f08060e4422783ad1a6103ce1fc82450082001411a80c101e609140528041000a08d40ab827106b208f441e886110863e1441d880f019634dc334835908aa10220abc0c11a4e0fa4403884b02ae358413c812a82af0fe4079cced05a1011612280a5008200142cb8045045603cc6938d5b06ee3564053811f00ba0af40ab8d6304ba09dc13c8d0d1ac242446af846109ea1f9a12ec0a704ba200c509425d80ba08ac7d587df0c7648b2079c35904e208f441d88411086211441e880f0fda24347c287f510c2032c69782bd081a0ddc1c28d391a5a34f433781570eea26ac1ca8d3105fe3d8c00787550f1e1bdc3c685a109da13cc3d68d331a6a246469b40cb814e047c16f805d07d203cc1018820808b09140528041000a030412e82bd081a1bac1bb8385054235546bc8d6b1a5235dc053811f0fb620ec421883d101e1fb47c287ff10c227ec065894509da13d46b98d71054e003c02282b31a1e0b4c17f827d00ae20846b7841d01e50a9e2cb8919090e35d425284c304fe2c4468742a18d4a0bec7b18017215209a212ec6eb046a0d642cd85991ab635b416886a505f633b432f82631b42026c34083911b4e210c6ce83a110a2495c133828b1a290916020800507020e2430390de83fb0a1450740cf802e3d8a04dd1d5048a19cc6d7404180820ddc04d40a5806a00cc69f409b867e010605283591a8e010404d8d9104ba364c0f3803301520a6c0608135246a201c167829b019e365467682310591033e4258aa906b2033c8ea8d58819f1b8c2cd859904621a0c123865f0d4a35ac16a827902562cc41848d2c813700cc054809b0541010605280a90082365c0678d4680830de402040cf8066033a020c0c1053607f41ac80a506ce02a46cb8d6b1ab20104138886483fb0a9c0fe80a501520d6401982e306f20dec1bb8da51ab6369c020867321cd0b8e0548d971b22010442a8aa905430d641c083851ab20a846cc41fd88aa07f2153c0a501520d646a38d5100820de41bd88551a7e354c55490dc854319cc12241fd814a02a40fe869f0542351c6a88d4f05b601043a28f8710be0ca413f83791a7d0a860548359006609740f382a107a20a9c16d804105c621647c38d931b2a3e1442f874507d20ca4696826f07460c0c86b42a78b3616741a142a183ce00cc1fc80a905360d643078403054223dc446888911220fdc1a282d305b60b645548f871f0a34ec153923521ae18cc09882451a320a1c6b241fd8c1e0fe4052829b06b20d040fe83d107ee0d1447b82d305b60b6413680671a750d0e6cb91751b5107f60f3835904ba00cc1fc80a9053603041718d971b26010442c8f85246a0fa40988d2d1a260c0c0fe82c886830fe40528d47067f0a6c060837905910b8e2cd859d07420d5a052c0a507ae183c1fc829b06660fdc15080a906b20cfc6a0834105c505f6183817c86830b4c16d82d91aa205f469242a187f202a414d80c106b2079c1648247166a0a8418b8315246a436420142a181520a8447b88590642430a19fc359014a0f5c05482d505c70a8442b822d911e02fe22a8f92814b02a41ac80a507a20f6c05f8035045a35246a5838508ba354c3398245107620f47c3880f10c201046a882e31a8209c416a813508b60c9a171c0a9141e0c1435283a3051605f4136844b1a16349402a81eb02620b64079422d817e00d4054822d06b2055c171804110aa2164554886b047a0914137827f04e218d431b867306821fbc1c9805506860e1419f43439ada43c46d0433f9b5e29446bc42e3817e0cfc01a80a906b20d5401a80a904fe09c46ba8d6d09560b8c6bc433f817e00d405283db01520d6419f8d9b070a0b8c6d5433f817e00d40548359067e0d0c1aac09b07310d0e1378a0e867f00d405483591b4a0e146d882e38ce6091404dc09b108509ae352830504d9098e2cd8599205d07f614390d2817f02a405f81fd04c61b84020885510b23e14054829b045a03041ac859707020e241428d491b4e00cc0ab826b1b3a1a2427682cf0196142409c8d9e84d71dd443584610ce2))) (q (q (ReplayFast.packedGroup 6 0x1fce3f9891c8fb71c8410e8c788e43201c1db83b486970d2c20a82a120ce1c2438186090fb630cc39087c8900f201c0bc434b8f260d2a403c3b50432087453b8ab1193632dc91283fd18a2201c20a83c30e4a43247eb437b882a0dec1c4838b107216dc40e8235229d17ee2fd8e1c9013187c0f4863f01822484674480798a20c541e18c2e900712442a38f7c835f06bc640841f188117ee18e8325150106be20d8419187903f622485fb035e005407e47f18d322bdc3f847ef8f921bfc7c047ed9c5a36fc76b43b5843a0ed23f3c1e11cad1f7e10e820313291f6e38e911088073d8c41884028f8b3d8c007916c8f1b00640d3901c8ed70b2c8cd82ce8ebb136c9224751995632c42a98cae8e9f31cc635855318e10a8623482a08e971d4c77d47458e6a005461b460f8c1e07d22dcc3351e96414c43785bb0b7246122d7c7110b5d1cae38a85268e433e04158917a8e0f096c48e45d58baa11cc380ccd5043a33fa2eac4730baa19ce66b821d1a0117563ea85d48bef0ff40e6841f066a3d446fe836f1e960e5c1ef81a1034a17dc3d887b30ce6096c14e81e9006a247236cc0fb00dd175623985d519a51b1e22188a08b6b09c474f447388e616d483b8b288b6b11cc5cf86c706fe16d2273c4e70ddd1b1e2398ba117461f4c5cf46918bde024c8d944739e8611ca31dcb5d059517a68e3815088e741dc239837f0d2111ce83b86c70d2217a4239863b17cd11ce8ac820508e61b644d98d01192e104c00583c11856432463a825707fe03ac36b8adb1d8d1b661028c4c8da7031c48e4691906e086c34846c7979232ca2f4c5e919fd1afe38286c70ee11a4e0068bc28a1318243e0447388e62b0c5cf447388e62c3c83b85088d2308045f3464b8b06036c0a981c10c9512a634884a90ba91a4634884768c971c2c2c189a91fa6192a348c21b0c6620da338c00f0565192e3258153029e4244418876a895312a423b464b9f120b3231ec5830e1626a48488770895312a483b82050c772fa43e98bea8c67160c4d480db201a42440a945d58c661752239d07708e518de313841320f518d620a8b408a43117416644a98a4212a2319c7d70fb2340a034c069022d18362a180148bd308145f440d381a63f222eaccd50fa6335a2dac20f106d11de23b8be119de08145c8447799de41dc23b8cc2843f024c10f4477843a2e421c7c4771f160e3a23bcb1d156a45b42da4407991a11da0b8c049248105b60b6817115810dfe384837e876717b40e0890486ff0dfc20983c508be0f043df83b30ee21da42be85d50bd2181c31280ed080e1f1c03e814b061210ac83b9251222a4872203c4130f7e0dfc1e085e90c4a03b422f83b30ed20f148cd85b705fe3d0c20345e988261f0a03ec1c500f9175639187688767104c3df837f078a0ecc1e090370daa1b2c2e6c6250f8514861bf83c50766160c806870709ae14822e2c36d1de9148636a86791f690ece075837f876614842098709059e035c3df871d0b6e304c1fb862500160dfa1d9c4130a4216dc11883b28b33435c868814a82570b7c197812a8b23016434a90728b03387c74582d91d0d15c677282e51c51115623484548a9f15bc758453d905a217a29dc46708d214ec00a4523856e052a205c40b0f8514867a185208417085c1058b168a4308d41d9451f8c3a28ca284c1ff17cd101e8999251056e26740a543b388261c243df83b322b226445798c3b00161c0c3c983891866101c89944d78eda1a643b844ab8c4a1e443e0445588ce115400a448b8e560054390448784f209dc6e0445d829a20c43b643b3a0e211741d9848707721c243df899d2466035c0a5442f85be3ac2216cb3b15ba07fc5d643b3a0e210b421784870e12104c3df83b3077203bc4ce9233001a035c8218116890f41c4213842d0e12104c38e87bf05960ecc89980ed091a11d62cb8b6a88e7085c1028ad488af298c5a644558afa14f212ec25d1795113e00c800d032910760ba861f20923eea206c21715a1041e7388e6481fb041c07e44098aba11b427d44078eda1da42c29148880702ec0fa43f5801e260a1f6cc2d041e2eba1f4c01f20fd08ee1f48a5904762eb21f4c3e90402081453843e9947e083c59d43db9676084459b423b841e086c58b421f8bde3fa207bc0f722b908260d481c6840f08ec104821f0442081c5ec43d7957a0f5c3e8421f8476087c10443d78ba617242a743d38faa2e921dacb15042a2e9a111c70d0a41082611d90a504460824532437f86fe45b21d6c66d006e11ca088c0b702210e6633482811e810e566638cf1043a2e521c8d1ef17a10e36673846d19fd0e061c08c45189e1f54628438582be06d21c1c23507da443a1c0c3812076311a1c0c7d30fb231221bbc7c30c4e037a1b4c015124a1cda1b3c12505b202ac7c8832a86bf2fb40ff8b12868b0d1456b4357801a3ffa1aac1ff068b08141008a388427084c532434382ea414a1a0c70b01b6147a0b6c17502da2c1219fc00f1ff50b8e1028bdc857b06a40d58fe6854f0cd464542a188ce00544c8810d0e4e150a12ec1ff15f909161078a44847b081c529417182e22df2116c67b0cf231ea115cb1b043a2ee2035c6a900d505e6101817882fb3e740e34179843a2fba0abc683157503ce6f0827b1df9032e2ce8e4c817f0f0c3e840a585ca0caa020c0410325) (ReplayFast.packedGroup 6 0x46947aa8251206e374c34544b980f23f445668c77196a287c41090750ba9126e25c85d886731b8402c869705d6097c427871684b302248f941af95e620da027c1b11f9a013a037cfd303021f82027ca77009e0f0c0d7806f009e096410e807907fa10543ea90c9231230b44048ec70d6e1eb467383391d9909660d7804f1322096219cc38b1fa5096620a870904b10cde2ef86b708da151c3d242598e3a1e2c89241af80de013c1e18079043208740d787d5155d06be10c821d14fa2a34538825712720ff40d484150e1218d438e912521921c0c0fa8793111a0e2c3e48e4f201e07846708e0680df013c1e1804f043a30fc63f8c0f04ae0c5422c841521923ad2027c21d00f2113419b849b10d202440278c39070226dc61a870920ea201c0378c4c809f126c19b80790faa116c434809108a606a40e981cd043a06bc226804f159a272463b8a1f20ea0cd42ea85ed01123fac2f991e50052059c07d814b1082030406d882319e218840f4404f89360cdc22d8869012208742268fcb073a09644e28c7318e21c2431084dd100e01bc6358c750a8e11b43a78c7118e631ac2a3849118ea137462a89c3138e17cc3a8804e84b3126c19b845b10d202441ce8fcb08a608740d784f913aa27644eb8c9519261c2426e880700de324464b84910a8e09640ba898b0aa6407c19c87e289f302441ce8fcb00f208740d7844d0f3e41d419a852919ee286c50c86d308ee1c2426e88070b52151c02785c90f921c4c08488b7117220944388885112621f46fe83df0bee06941cb87b30f620a740f0817302d2096c27c921b09f9013e0d485f323ca013c7788eef1dda13d47058947028a1faa294c091073a3f2c2f685f302ce1c24403806f244e08cc11a8a0d142a28443bf88170a5111a62338469002a372c08185430f8e07ea24fc5970bea127c2ec474f8b921f24389874f021207848b388b68ea3059c19d874f11423df2037c99100dd126e19b8079043a08642268a8d150e24ec49c849b20ea20dc2f683c704de1f5422d8565155e2bc43848af3202e489c1be8fe31de21da477981c10526377c92c8e88866f01e410e81af043211344f189e713d2279463f8a9118b21e7c3ea8cb511b21c2465883c70122201c1ce8cab195e151c26e806f196609640ba881f0ea20cdc450c7e31315096630f80790bbe096244fc905038d1f768ce87dd021101be0d481d312c202249138feb242a3f8c01485d30ed203ec4e9806e87cb095c1cb43438f660a7c1f242598f120d0a0d2c259034906c603c87d5036112ee25d86ce89cb01644dc41b1889a337c10e844d129e2c4c56b87091f9a26046368415224a1c741bd81b109c90e7606d91e2834b06941ce47df8d56470a369c61f0c4211da0ccc6ff1eaa1b140cc46af8d5e1b4a31ed1df02a11486385863d01b614822fdc5fb1c8d0f9e1f38fce8d97190c36542238c4e088a2b6c0310ad917462268958875317441d4410586fe0412390c7df12a50f9e233872086fb0df41f34399805e0e621d6c4f5075903fe01880fe912311cc5be488f809640a2446c7230e3e1c9c00a865e9113070c86a486d93262442435c0711d01219611a8e6890b739b40f08e14904f3d148e746fb963a0b22251c52505e62afa240c7a323690ed62248924874f0b4416486fb05650bd607082f486930d2441c41798946005c0ed4079843a08641da882700f23404558885b10ca05e40d685ed0b2e2894514896101120ef40e98c2f07460e9c2ec86250e1212044358fd31ba121ae31285ed0302070401487e109420e3c7d6914911cd21960bc83b500f234042f68a251452209c22681a912c202240e9818915e617cc1f3818103821c2490680290f921da407d85d313a6451a240c58308fe26a406d870b09ae1dc424091eb0da9216e55883b5244a05e242ccacf163a0b3242bc7270afa1f2437c876c9033137440c417d8352074c0be47218c92196439048558f521f24391884d8e3e1c247d6482780f211342ea8219043a0ed40bc8ab11452289468285ed0352074c0448961082e209c628831d08b23f3453b81890c4a326c65b8c790be62bd40b3818118b600a407d884110de0dcc3bf92270f820b1c406484190f2220c1cb83df05d238aa413c3b502f2087410c92251561183623384690c192086224913c8be706a42f943e787ce316a40dc0150afa14ea1a0c583068120662a38fd8902f463445b48119fda1d12407c5af131d20265668c4f04ae30b23edcc4b1926095c613475d812225b407486cd0eb91e86378871c8f1706ac1bd4721891611a481a80148b7313d476141af87fa100462c407982f2087403c8219156101e63ed87211f9a326c5128a29080205d41da861f089a489453b8c51035e32dc0e685b90efe1e0c3c5845b0b5e33cc03c81e90f4203046828921101a20240828ce901c2230c67d87f38922151c45a892680f32bd465b81191936288c5138175036e208c41388791106231c1cb8dfd0c7e096c12b87b319d223542f780930ffe479403c8dde8f431c841da8a770c3e1f6c2008fcd193605d465b85b90efe16bc679878b0f06073457a9225035e31445128a291446289c2c981e90182031c061880d01c2040c7a48cfb2282137445b88b9115e21c4442887d0f6617dc1cb85c10f4209643f9480d8352074c0fa81d11f3a052a403c6cd2385)) (q (ReplayFast.packedGroup 6 0x2b4c68a473f8dba198642287f50de50e66330876d07323bec77f8f010e7e1d3a2fbc5f71c591d3e3178ba4873319843b6839905a221a43a78f27027e036c52a474f90d219843b6839905a213b406d8a55027e3a7c79286dd0e81198633083991e0213b47458eff0dba1cf43a0c66f2132250233acda500b2097c3a082d31e320fbc1594661873213b4168850b0a02143406d80a510d22272052c86905960b4405886751ab63a8c74e86dd0cda1bd447a87f51f56219c2b780a5101639fc70f86611d3519d643482cb05a202c401788bf1076211441e8fab0fea21842b780a5101619d42598da31d923c5c330c84105f20fbc1a2c1f3068912ce3378a74873319843f288690e9e0e647978f271e5a3a943378941027e12cc0178843108a20f455385910ffe236c43084511d9601d435d832b1e32015434682d3074609b21ccc86907323a8c7508e9f0cc604fc25990b111b6219c427439990d2214c7928f2b096619a41cc81f72161210617c91d08e9f19843a787e59d163bfc780892f24b11d3e33088690e9e1f947978f2d1d4a198c42447e590d21f947518e3f1e56029447583988fcb21a44208ea11c3e1f94052484190d2250441e8861014a210244ecf2f10a63a92424c02f11391d3e168814510d219843b4813b14a91986168866110921d3a44bcf251d4604fc0178075094a12bc7fb8f1e90930b444248efb1d163bfc780873f24b1212602c886910923cbc7938ea5027e00bc4a0884310a21ffc07f80751e4212947fb48498ade0b844248fab107a217c195813f1d3e2504792474f85a2198416588971d163bfc75a802f1df6250442188510ffe03fc77c8ff7094a1d3c7168057024e01d2451c13f024a38ea44bc86905a219843b68b3d051a39fc7648ec5005e19bc09f88968cc3228c33048bd911e2282451c88f114622864578755114222be7978ea30ade00bc40a88be9143214c74e8ea50cda1b747d9856e8e83114416e83288cc319843a088a111473a2c77f8f010e7a4962450c869167921561658c0710aa3ad43aa8ec88e831d041468e7e8e8300bc1468eb51d923b2c3a0866f113b04ec44bc45b154d21a63aa87491e5d216652a8b4f06362e02330c73910b2215433088268ceb38e47168e411c7e19d453a48279d6a39fc7648ecb1c4a250447580a48cc31ce444782cb0cc20b4c17b88271d163a8c74e8ea51d361b74336845117e5209e169802f104e22fc41e886110d2049419548699dfe217692c8f00904f38e47168e411c6e08a4475880a8cc319847458ea51c3e0b9459846618e720b2c01789d310ba198484d8841108a20f43fa8861104e101242ec69f04d2003405886d50b0a0dda202ceff080a3c0242ac2cb180e215242cc739051a215675a8e7f1d92214e4a0883d10c204ec427c45b0661210672092591c7d209e05281251e3211445534823823e423a345c05f0d15205e0a08a5490131a9437582fb226610f413647578eae04b416f8d4d0656225c31845f789c217da3f5c1c120c11f8e031828f0e751ece18283688f4b20c421e85e48f17144444e476784222cb23a8c4c11f151d3e1468c068b2b1d9c8e444bd8b2a134a1d5c061013a12f426583aa8e7700fc0a490f88e2f13bc47246fb828a2d642c740a5824a0292370c73b215d1b4e416883b04511a2e0a3809c8d031a0480246058cfa1b522fbc525173517d65a48b8f01e22c922d4c4f51499150e6458c4504ae3072294c53520210c8e1918c1d19b20c6462244f9998a334c2368cba871b0e34678443f8c16112421f441f968e292420dc0e716f5106620f841b168a10645a1441f96de2d1c2108b668837106c20f8b64864b13e45a38325148113e618f831d149110fe80187ca854f0a9c65240e381c603945a5440f886a117a200c6e7091a214c159434585961234309421384260d121fed0eb17a5084e0ff821287bb32f42368cc685eb0804546421d81b6476210ac6fb2439080e2cb882683631dac3df404f842a013a03cc2470531013e10e82030362013c03c83fd179610045dc852904333f0c1a541b18406103c10c804f00f229940d891a30a5106c60d883bd03620edc0278bb3175a01e45dc8529062a01e40278997132a06c421e8855020a2f2c31991a917ce2f940e6841b11962f8c36987130b2605d47dd862b09ba154c461860517be21741ee82f51f89103e10181b109f20f0c02781b109f206245f3861f00f20864532840f132e26545d6843f0faa2fb4394898923fe041437c8be317ca1db42c2833717bd13e6027821914ca103c5e081b100f22ee4434843f179641d45f385ed0a5218945e58bb9132e26544c491ff1cb21e9c3d190471f021be46f38bdf055a41743bf85e710b21aac6e8902102ce276a21fc04f0432299420780790faa10fa207c1b109f20f0c02784f917822ecc20f844d175a0c5412b90c9081e112c75b440f881e3ad227cc45b009e2ee45e08079132e2654226886909f2112c5e5907517ce1954294c7d517d913e60d88091009e2ee45d9841f00f21e7c4cb89950faa2fb427c8be702ea0dd440f82390d560a6412084110e12215c6c78ef71cae201c3b481c30f8e480227cc6251d3112e604991f0887f3f0c5f6410b8d563d32027c21d009e06c421f810b0f523f7a085c0790faa042c224801509723f447ef8415143e1f343d387a3124a) (ReplayFast.packedGroup 6 0x37ac1d686dd09ea19b428844058cfa461c2bc8f8b0daa193c3df81f9871242040fc83ce87570a4c00043a99b6e37c427a8dea800f36dc09c8006864304946db811f1b79049609281311c050c4e0988df285b7000402482db054a1da443482e517020be62e6800a85cb2ea43eb8ba485b700040248293054b48cc3df4283850609dc763427d8b42243a0f7cda71b3a16846a441b39bb637cc6ea82d50652218c42f884b1f0e0a92072c13b15d902ae6ed8df1015636f204dc57105b60b6472040999dc237bc79583671c790006168800104de026c77f8f010e7a06cc0f780e501323ad47cb8efd04fa1db477d8a55174a15a42ab8b8b0ae62e6a13ecd8f135a00fc030904f099a40dc36a40e58366026c77f8f010e7a0b440a4827c813306cc03181ef05a200fc04d8d8f000209bc16580b1046a026404e85ef0ae6005401481a70d52434c17c82f701c907be04d8eff1e021cf40f7827d8eda1d3c77d41ef83660b2c16880b1119506ce04d8de101360b2c745800104e63ad41408efd109e09bc34f83a9180e03967168ef703f6117c22981ee813721a400082d10596026c06d80dd036609f4172834505960b4400088690136036c06e81b305ca09f43b684e114aa2e6c18b8321169e2e041898437165a03940a08e3a868b0b4427688690a160e647518ea51c3e3a74460866d068a29d21ccc86904e23b2c7648e25118212cc1a2c7f50252116c433832c85cb09bc031809905ca1da452a831706422d3c87f8b8085cb1f8c872876d14aa0c841dd8b8084fb06cc168809b01ba036c000826f059602c402f85f90ae600540888865021d026e434800105960b4405881b301363a8c13e8e7f1f2e3a846118e9d11961db41cc8e9e84fb06cc04d8ea51d461b746ad82d110d20004137827d1d421a3c1a28e9f19c2387c1728525025a1c6446b885f08b60cb204dc86900020b2c16880b104fe09c404d8ec71d92308c76188cb0eda3b141ccc4ef1729026e168800110d2338413f803f04de018c13e87691e5a38f404d8f2b068a3c8c2928b95173613bc2a0853f1ece3c742e3860920161fac6e8434580c600fc0a483aa84fb000413782cb21ca1a7c86982f722e106ce00081b31d4a09f46f941b380020174147869f04de0b2c603886903661db41a28ea31d3e373470f856d23ea3a721a2c26f180e09f46de8ded05ca04b4292884f1bd2114438d88c706590a3e1478dcd05063a82147c27f04fa37ba0d9c00100ba21a416882cb03660d147518dcd1c3e1b74141812505ca3a84447884f1d3a3a6c336828e868b000402e82cb04fe09f46f7884f0f990a3e22888ee83df07bc59041b38002017413782cb05a202c40a282f91082399c033826903661934159843b1ea50176925827d04e23752000c0011dfe3c0439e8e8b0cde1b741cc8de105a2017429d876d1df60a3c27686f511f22aa411489511df200e428285131cae17dc168803f1b1e0b2c11a805f211a184a147ceff1e021cf436e8e8b05a2338471684a31d6a0d1477e8c23051e3be42778c28868b3bfc780873d0cde1a3c2568ef9068a23b44d886e11e0612940aa43459dfe3c0439e866f11c2101202ec2d1073200046f0803f1dfe3c0439e86dd1d160b2c058814901be19bc276850b0dea45fc77c400185a219843b6805d10d2036c52a800102823a7a000c6610eda21a402e82d101b6295400081411e4d0006330876d10d2017416880db14aa2cf41cc869709da0d143f2866f14ea23d447c8fab15522544000889d051638940968ec48fcb3c940968e3e868b0b4406d8a55167a13b416580b1046a1f9446f828b0a0a144c1a2880b02823c92405c66f14ea23d447c87f51f562aa443389511016000444e8ec0868b0fbc1a2469790d237b406d881680bb19843b6886907320b44165805d1d463a9474f8dcd0dba41b40a18e1f167a128c1458e7e80bb19843b6886900ba1d3c793405d8cc2205446e876d10d2239408c8b95167a02545c5828b052e230434b832b10c6217c42588d700ba3b248558e3e80bb230436e805d0a8e1c6202ec66f11823b1471d805d0e7e08a44a88f1b0072308c46a48e585a241b416548dd99c20b4246acf231d8a39ac73780090f5a3ca240ac39910d219846f6876d0e9d12b625687168cc321a4168866109da142c40a8f2f1d4a3c84337822911fa211240ac2d10cc21434280850b09da21a41cc82cb0162036c40a8d5b1d46373474e86dd0cda1bd447a87f51f56219c4058e9b07de0d1470f82e5215a0ca473f844d0fc60bdc3b48858868b0bf41a2918e902b1984168850b09da21a41cc82cb11aa214c59e88df0516237471f88151d91237e59e828b11ba3b2478f82e104522d3c41e82fd10c2202c78b48dd896623d447c8fab155208a44a88ec30002227617090a690a713b4168850b11aa21a43b4857f0fc62374429889d0cde12cc39f88f504523eac8568e3891bb0a5c2fc48d59be237ac8bf84b28cc30e6416582d1016219846f988cb807e052406f466190d20e641688661028a05246de8dcd1be20b9422d86dd0cde2fca330c86907320b2c16880b101be00ac01f804b1b9a37c445f86dd0cde1982463c8dd10cd230617082e51c491a5e34786971d8d227671f88159e3e42b440a822890a73b0c712822905ca20f4430845b0651213e17b89d290931f24353826c8fcb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb62e4917c84a70bc41768eb0841346b427984ef1c21045602482b701be3b5c05686df04a638b2071c2ff124900ee2d08472800304543df80010412038c77f87c31e8626cc312855f1dd2102c03b8efd0e9a00ea205cacd16da1f4c5b44115800208240718eff05ca1d3477e807785264622000c001059601dc262842880ef1efc00082cb0dd6082474582d101c63bfc3a782e50e9a1d4c77e8efb0d32462481b8f59111e14a41379083094a133477c8e2d0f261e8c08a8de1007a1f2c3fd805705fe01dc347827d836e10f41e4427384e63782117c74d1df9038e000872904fa038c117874f00021c7c3938723002a1efc7a191b1083d0b6e91f87be84fb0004394822f08520002071c22f0002122c13e822f04123bfc3a780010e4e00545a0837f20ee2bcc08986891c5a3be407185f509660a4c3b882db050a19c216dc2b705b60a1489a42db8e4e00547d2843704962bc213ec22f00020b2c13e800b0f7e1e5438d427d8002102c117c2091dfe1d3c000871f0e521c9c39187bf168200547f191b105b608bc13e919b0d12130213ec68f087a0f1a117cb4105b61d3c39380151fc61dfc39c8eff04de162434386890abe223477c8ee90ee61184336822f04fa3bf427a8e0d056e3b5c36f8f5d11ea190434a82851d6909f65a087270e261d943668efb0da213bc13e45898e723bfc1688e8b22e619bc77c8229108a1fd446d86f70de613bc31c8efb0eca3bf435d84a5096216240a48de08ce30adc0a291348c0b04f46f04127824e38b22e6c3611cad0c7608e8e2c84130c742b482090f7e00041728f430f864564347862500160e2491981b108a303b4338431585a2052414c4209863a1efc3bf874f00021c4c38f8b410e521c9c39187c3002a18948d88209062a3d0c347841fa2da19c43b543158b9a181437a91c3062a1b42104c74f00021c8c38f87bf0e4e00548d887c30c4a1ca45a0831d0efe1c4c0058209100e1b72104c6050ee21514832845106362dfc5bc8b571706224420f8b7b0a5622dc7b5915b02ce05b455e80970bde0822245c7bf0e9e122c3ca800a863b1d4418e903700021a643df874f22b21cd4397874505ca00541b487930ef21d5490884451e262f143e987d516fd1d4618e872900011d3e118823505951c6e11a848b89160c96255800a863b0c9400086990f7e24043e1862500160c72274c6eb1ee613a4159431d85ca181418e871996fe1b863e98b82864b0c9400086e10eca0dfc81b86990f7e181438f8b410e4e26443e186070dea0c544b38b7f16f22dec5788f81236215241e789d300fa3b1413b8dec8deb2cfc59b87d716751b86192837f0f7e1dfc0008713100e2d0439387c30c4a1b7622d86d196ee2e0c5bc8891233a2dea302cb51168e1f5c5a6432580021a643688e750da20c943e1862700023d0c3478289052a1a3c2fb86dd059e18145a78b510fa62d3236ec831056e0c822fbc5f714a91b4600086990f7e1d94368871f20ee3d0c4d9872713261a3c08982312362490c0228a571482293c5218a3d148e2914078883488171a3c804840a8da300043b285cd0e3e1c9c4c984510da20b2c16782950092011405683768da340dc11a8f81085e011414a82d10d2f02c401f83768d1f0b2c3759132864b0c9442c4661802e003c04f45cd8b9a470418d8315147d181602482b701be02b416c45f794ae1f4c52941ef83de11ca003c505000d08b6311822c8b9b2d1c59b83171491171e2e3827104f23a822e3ce7f04fe3b1a2dcd19d1829081e04b82068b533b142778ec28ae33b7c16a8ec488530b2c3758429226515b63aa875f1e4915a63aa875b1e5514fe78e8e39211e3b0a292c4c50595144e00a8231206210be089900110610b6616c8e2905aa389216cc2d9085d14466de82d91bb5141609f81311c25138634c8604898b0bfc22f4045914637b40968dbc80030abc000403b96e60cd41c48b60800300ec0228eff1e021cf44bb8b95000208c43df87c90f861a1c7c086090c4a1bbc34482b709833be4259c4f51c19101627a84f31df21d4477d40238046206c06f403b855e00ea071cb1901c6290201dc7690eda011477f8001080a1d4477c803b1c1a13d44b78231095b1f2457987bf08771e8c840427d84fa2e5a01dc88f00763be2202c00105261da216dcb9716f209f63eb8b92807719f48c38e57007619b4024817124660de4781827d1dd1011602282af8c4e1f0a022c001031601143b4886900020abc17287bf1d2a0e243e787c9201e0f2a157c2af05b60b3c8b291590e3a123423a800a80eb00b403a43ab9c320b8470342af808a1da42594045800201140c5c99d0f7d0116256886900020b6c33e840507562e544bb8b3d059e08c436b86d1094a1a7c34d843b0d123e6c26084c5008a053405b80a303160aba21dc43b04ee381c2dc8ec8896721a417244ad880a0dfc25640418082348a256c001080a1db42c28f8b0756000433e86d50c9e1efc0fcce9503f10b961728b808947230476582df1c811016000867d075612b48c384050d120abc7cd4405875612b4252840505b60b3c434843b0276117c42784a3147d12b6000867d07563f843e444a384ee381c76485a91d85114e7668ec30b42393a202c3ab23120eac00082db10d21db42028589094a130421d813b08a3295c52487d714a510ee6db8df11be6) (ReplayFast.packedGroup 6 0x1304003905d085108267d188e28317417438f8f4320ee1c8c15091b10f8a06c20b8c0070ed21184092c033007730b4000804f0dba307a003d1890066001c6ea8ec91d6a00ec3b28ec5027e0492097ceb51d920cb473f41258d321d943a787bf206e1b54097837f045a0b4c8cd8124825f29c44968b41092e29ba01dc033000e37541d68ec91d6a1d5442a8826800f001c8c4402b90d200ec77f40078056001c097876505b6054a097c02b000e00cc3a78001009e0dfc0c541258002013c1ab87bf16821b441048c16800f04bc015867d00661d3c000804f02e20b3c09287650dd6001c535892d1f02417c11d412582e200ac0978001009e1d3c019818b0f7e48cc1579071086e10d48a6812482e30b6c0154125824a128c21a8a68825f00ac0198001009e3bfc09782a500a201248ee817085a71efc0dcc793111905c6706840506fe305a097cde1005600cc0b887651df60a940288049025e1474706813314d905c633e91871cae1d3c000804f031607840dc8e0d12860f040b8418b934a12b2015c033031600ac1bf80a0814b0b4445e876c814308b41ab402b8066062c16883450056028413d87651e4a029409f8f1705ba1ca4534427b8eda223c45740a1814209dc22f80a585961bac17f842b20f1028616882cb0162037c05287650141029627682d1059602c439c876d111e15fc280850d229202947528f211d5a1d0484d8639107620f47d588610ce900ae019818b068a0b4416580b10e7200040278df11b9a19bc13d80df00562a9c7a0883d10c20ca416982df05c236f46f9914d10623774462427b8066062c6f88345059613b413d87651bda1d5c6de913f10610d1611683451be1062e6f082d103160dfc1cc44279dfe19bc780876d028a38b490b90ac87333a2c16582d1005e3bfc058873906ee012c45f92591df2210c78088510eca03fc77d43578e9e00040278c1d134a40dc5a08c1715061b5424b858518321524792434585a20b2c0588001009e29ac5a0813f01be3c943b28276865b00bc48f427b9b9a1db44298df284ef0b4402588a0845b0b4416580b101821d3c000804f183a269461087bf206e2d0457985e30efe305c60d8a830daa125c60c8549203219b4238822d04ee035c5354277809e1ae2116c73901be04642c28aa71d3d062e77f874f0002013c60e89a50f7e40dc5a08af3182e45cc5418ef90daa13bc77d8585096500ce11682771d6a00cc0c54277845a00cc13b818b8316171a13bcefd03163e5a019c033231108b6000822d1d6a375402e82830cfa461c72782db073103ce079827904ee37ba053c27b1cad00ee39e8f008067000401d83451d6a19ac01987710b8e470c0a48e0703c20d5c72740338cd60d1475a8ec900761ce4000804f0ce2010c33e924306b22674213918706f23b347038e4f1d7a029c019877509ae131c29240a782321ce40a38765153238942518ec3014e0cb401b84f5154919c67648001009e0b440a48143043a3b14611862f0b520dfc662466b868a3ad401d8dd500ba0a0c33e91871c9e000439c8ec9084e0e62292cecd1d86114c27a889a884f19f48c3804902e20adc06d923306b20de47588ecd1d7a1b7c33587750de623e4485878f0b3e2ff42294345868a062c1164345807608b41a2827105a2171c0a18e1f05be0b440a48e9f0c5e1db426b8ea30002013c2638e9d09de19c4292898518950d1600083451dfa1dc48e18f97029238340f08e5706af0e1c3f581c106ad0d160c582cb05a205243b686eb1df6135c1a28eff0002013c2638ef909de19c422f82ff20f2261421387da8ce3036c6624345829218bc77d427b83c23832116c00104e60b6c13d822d04e500ee1a2803b0ce2062c6ea4671868a3ad401d8283075b19f415291871c9e0004024839983c2381a157c67d1b6e37c439c87bf055e0e243688deb075219b437b88f91f060eb444584a50b3e1b2c36a422d85b608b400043458076062c00082db045a09ee13c82771b6e37bc33e91870ce108b66f08e0d04f63bf433e91870fcd04f609e8efa807700ec75a82cb05a202c438d805c80770b4416580b104e600fc06f83991f2e00ec7458ea1068a0b4416580b1007e037c1cc80a185961db4375868a80770b4416580b1007e037c0308f9704e2363c77e89ad209e131c77c87530afe028436a81c10cf208b472b803b1e051d4e165876d0dd60b44058803f01be1a2e22f82ff227e41e21ccc2d1059602c4000804f0ea63ad473f805d0b8e00fc06f84ed0ea23b142bf868b0eca0e623a9c74504e50d162bf868b0eca0d123a8c62f02822a6a3a2c2d1059602c438dc03f0deb2d0406f427380ba09cc745407580b201d208ec11d1c06048c6db46dda0ee269a368cf9b0f321a2235dc04f158d1ae610d8c1c8ce307846e2466983c2393a09ec13d1399190666c804f174917d62248abc89e71bd40278c1f183a1f4c61044c5988a013c5a644c1809e3074259c21b14d5122e3e490371fc10ebe35283af04d2005c21e8f6288c31184795873d1e5911863a1874d1e5d10e654087d314f90bc67628edf05d63c9a173cddb05ce37ca158c8471c3d04be1048f1f04120ac208ec11d025e36f2158c4f11c2d099e21c826504ce0ac43e486431e6107de34a86690d7207dc84b42e785d63752129c2f104a63b2c1738ee485e33b6c78c82eb1d81)) (q (ReplayFast.packedGroup 6 0x48c703803b02621dc41988863048e3e0c8cf8ec308ca04542c188071f15048e003812f0532000c7648eb50eaa048c104c007025e0a6402480031d923b1c3318dd51d6a1d541378771056e3ac436f83671c4a02b40a289ed01be3b0c276878a825f000c6ea8ec91d6a1d54000804f000e09bc149813b025d06be1178007078a036c494418b91c23d72072c297000d000e00382f90005026630983ef01763d8a001c003013200ee1688007052200043e1860905a21efc34382cf009e1d3c072802b045e00ec37586990a521b3c84187770f960bfc7b988a50316047454d418b8fa6086c90f40e585a21f0c31280010baa1efc11c804f03160b72052c0e524a500de01b80008133000c000871d013202940a18149007605c432040a5800600043e186250baa1efc0278007014a08bc14c82dd0472062e1c4837518cd029604c8119000600043e186250c4e1efc8b9871d009e001c1378a83206e3d6425280a5056e048c01d81450066062c3aa83271dc614f471f418b9bc23b5c77c8e2d00b200c441687f682471c743e182b70c4a1efc2af83f700021754060804f05ba329c0e6841d048e319a052c74f00020b2c052802b0dd6420c3bb87cb05fe3dcc2bd856d0245029632080a5028a05c60278205042e2f6c7248b08814b129408c862f1bda3a7c78d8059133502663e18627000e026483580b105220b2a04cc003000200dc117800700061f0c31386250f7e2a0c81b8f59094a026402482b7048e037c3cd80ad0eee00cc3e585f507010266003800100061f0c31386250baa00dc3df917304de0b2c05880df008e02642c580a510d21d5483787351c7e0b7c1c040a59d16378472b805902ea05bc4dc40998002001c13781230ada00de320821b0249000e00182d1000e0a4400380a5100e046400182d104720b3c39c8001009e09bc04c87710ed2160c7c5822d02e200dc41882470662218c7c187fd03160164016827d00e5062e0278df1075237ac4458cc906ea317a01bc171009e14fc198803710c621843fe87e9031601d42588f2b246238f20c5cdef104636f20b8ce151c2e36dc0c58e1082370eac1978db70ade3862052c00305a2001c14880030132001c05287710aea0054167876905a208e43a780010236091c08a81710641046e3b88575002a0b3c3b482d104721d3c0008de11c1a091c08a811b1c5a05c664c883081ff085c51b40a5800e000c04c80a505a20004123877104721d3c07f90650af2005409d8115809e2a1454f8375035d03fe39c82cf0ed21bac1688db71bde208c6de8b530602144a052c2d1048e38346f0802d1dfa3bfc331877104721ce4000804f0e9e09bc83284a50af2164400a80c51992317c579837508ed0266001800700ff0a4c16840038e720004027800704de000c08c880701b601fc15b8f8b014a1dc437d8149006608b404c8171211e36f2052c007052601fe0018007022a000c06d8007100e046439c8001009e09bc7fb807f02860514091833110c62aa47c187fd027a016444b89411d3e03fc74e407f8006036c00382cb01a21d3c22a80a5012201fc0a4876d0dd61b0c364865f0f7e3eb48d88779032220e43e840a5900e3fdc08c87390002013c13780a50eca048c198886315521ff409e8059112e250470f8e9f1d3a13bc3ab413d855e3732091ceff1d16378477d8ef9095e1c5a052c76d027a02946f881231b9904f674584271bc1045618a87708007001c137813d027e0adc14880490ee21ce4000804f0006045405689ed01be13b42bf820904be0b547708edd027612c4549425f80b20ca4431886110962384471825f0c623caa104ceff1dae3bf477c86630dbe1e2a08ac049000600cc0b88eff1c5a3b5c77e81150cc620b436f8fb682e3082404c41159dfe045434a8efc827f001c0b88298827b001c149813c81571f249108f80800737846f88ddb05aa0ca4431885f10c2212c7c388e10156438c056800301be097c2768630827b1d14003826f05c20b9409e8eff04f604fc3b28f24827b001c17082e504ee1d94000804f027604f213bc00704ee0b82093c1271df509de16580b10e7209bc1bb827710ba3a2a196cee90b9a3a2a172c2cb01621b340608001009e09bc5498a9b153e1f0c1bb8b410c4a012c54a8837114e11b454b8ef90e4e09da170c0070002013c1378de11be2373409187511bd9048e33787390eca223c6f98deb0e7e08a2072c0e5024638b216cc2d902490b76172804f19b90b66112821b17010b4e4748980855f08a46f541b1969e013c623412594aa013c54e4007800e46241178124807715b43a58efe80670b6489a4007800e00ec3b480010e9e00cc0d887290e3e1c8c39380150e9e1efc7a191b10d1e010c8b641b18ed21c9c00a8713009e308460c87bf16822bcc3bf84c1182e306c8e185b882e30b4434b82ca814346c40d8403b800e00cc0b8803b0eca1c7c4c980a10d321d3c3df8f432362490c34740a18eca264c38f87270d321d3c00087bf168221b48d884c1248602842c441718e5200ee003876d099a122a003c033000e05c401d822f8ad208bc77f422d9dfe378477e8ef90317198c25880310b2105c6003877102e21c4c019874f0002013c3df877f0316470c1bf85830afa30544d28c21182e3064579919d1835062e000874f006605c43df84c1000e062c000803302e2) (ReplayFast.packedGroup 6 0x43401941af862638620a0c2831ba9048e054824282370cc40d988631096046c7658ee51e5a0b54471411ba12a153a087ce191c0e382419c8db6816318bc0fc405d9c1a046c703402f821e0b2406d802f0592043c0d781430532051429d80e1041202c40eb83bf0016117c21b87cf22ca00043e484ab0c4a17242e983510f8248142698009065a00640a0812300b906be10480b1008a0004019860d035e0062104c0b106fe043a058c10f059200bc000802b016205140a181930f920a640ab91a90b92175c2e9919709a6140c28a804b1c0a3dbc3e083c90012257a0fcccbb0a8e333209fc7110001043e0878045000241dc09f81f8821b043400c41f98f921e9c3d1810f008a00ac00080330c1a3d540d7c9bb137a1f4c4db418b887229fa087c02b03260b2400080b1015a1f343e485d303161bf438685170a0e3cc40f9810e831700ac16480b1005e062c67082988317000433b802b0f920b2405880ad0dfe225406f4155a34e174c2e4888082832b344e58a2b13d620d44cc412782821812091c7470ebe3c0202ec7491e4d00be01782c9024600ac093803f006601740a282f10ebe18bc6164123805e048c000802b024e00fc0198253086e04fe0869155003104be37c87c8824f048c022c435061900fe5fb8bf90fa62fea017c02b059200bc01f814902860114019830f025e18bc780875f189d00fe164802f007e00dc0158123000201840938037005e464c19e9183027e1a740228ad31a5e363c6d285411439049e877873b024d04fe19e86d7099e413a09ecae7042e2d3a097c7470c5e313a093c30f061a10cc87780ad0bf2043c26784bf0ae62202091c02b022b13cc0159189006d02c6019830f07010286019838080bb3ad476b82eb1e01011677d85b51d8900de2e38eb51f2e3bf2017c27300ba3ad2015c7090001006638787ee800705c45c040018032000c142800300561efc00c800124660034007826904ca19341d183a107e60aca000c003000243fc015c0190f7e000c1678285247d00661658001000600ac00583b9005e10a4165802f05a202c48b287c90f9a1234353843704da0064018c1db08e900be17d84350f9900ae207811480471a7c73a40018046000c000822f00560a248c4402b80060004015822f008a0b2a000c00100060a1400087bf0f86181c001923f059e03943e687c923520bdc1764007840a2f6a000c03104de0b4416580b10046000402780070232000c3df871d0f861824313862522e600dc35282fb10123dd43d28f6300aa018c45286c71eb200ba01bc04f048233643e687c923520bdc353826d00ce08140fa8bda8063000c16580e50002013c0118c1f23121f343e4804905ee1a9c86940078006001c16782d1006e00c40508285022b039408a40a18006001c16782d1006e43fc0184037805608bc14480e48063008c01b40078006001c142803100060b2c404907d0d25026e04d87ec806300c417c800780060284003812322d2436a003c0030142048c00390da8247000c05082fb0245028616d8003059600c405081158f9e099a050c031059643fc0014049851e3a2c6f082811df900c6011802b006d008e01180310006028414282cb05f610a2022c28d01c900c600180230142012409387a5008a0a1c291402f819e0cc44318aa90ffa04f43e881b700e600c40178e9c819f3a2c6f08ef9022a266a022c0230e52000c352868f087a09b402a8019014201143b8804905a2052409387a50d8e035c2c191c302321c9c00a826f0e72000402782330f7e2bcc1a58155079216240ca81b7066226bc4318aa90ffa01cc09e404980461ca400186a500921e9455e8fcd0d8e033c136404980461ca400186a505960b3c0248abd1f9a09b400b86f4824f000c05082850595028600180230d4a08cc39387290e3e00541d780a10f7d048e1658049054a0b2a08acef909623bf2022c045051a000a072c2fb075d0116001802304661ca48679107075e01b47e682cb0cfa22342cd80e509c1009e02281271bc1008e001876900460b3c16882890cfa009a011c0030ed20a3401180030ed240dc013cc070c1a08cc57891a905ee441a011c0030ed21db434f82cb051219f4013876900060b2c14480490cfa045423380151b8e008a08ac233015646a434990f081cb27bc3e8407fa46601440fc403b8f524322003cfcd1579000e00380e505a20a4400180070076039403f8ec71d923ad470387550002013c1378dd50262002c19888631f06467c76187bf0b5a19a2072c007025e0a44001811501ca1efc7648ec70cc604bc01d8eb50eaa0004027800704de0b2c73f81af016241ac08c8095154e055409140e581ca04be08a803b00063b2475a87550002013c003826f025e0a6476383c50cc604fc08c82b706623ac40c58860827f1d5449441158076000c0038209007e03943b88149052209bc1658e7f0162002c06f859f09da142c2038ec28077001c01d811505220b4208ac03b00063b2475a87550002013c00381150f7e1f0c3138625198e17548b98ec30b520f740a480971251045601d8007022a1dc40a48291027d045601d803f00063b2475a87550002013c003826f052a1b243668e7f0cde045408c80db154e1224091c03d1d850456003803b052a1d1201dc0031d923ad43aa8001009e1d3c003826f1baa04bc14c8ec70472))) (q (q (ReplayFast.packedGroup 6 0xe0958001005e1b8c00187370d3200b43888dc9053100b601780010dc604ac00187370d3200fc1c086a10f960ae401981470d461a34329864f0c86005408c826f0e2209241238587017200b40518059210211d41ea81f3016a019408b40598f82189470281990bde064403085d5174100b62528eb51c1a3b5c6f08efd015200b402c80750ff21fec4008fab0fd2236c13080c90d7a0e4c0538f0311120f22001c12b007e0e041378001005e1cc42bb85310a6a15ec01991a705720a64048808b1e22000c3e585d703f61f42091c70f021a3d52001c03f070200cc11a8001005e1b8c38780030cb20432001c001005e1f1c01f838100660ae411a91a71eaa166c25580990c161ed4116815d024619040af87d70005057e67a8d03035e33aa091c1230faa1f4c65d8b7f0d62216a091c1230fb22c2c10b8b82825700fc01780010e6a1ccc095813f0e22162c12f811b0612094a09fc125027e1f4c90f413f95361f54558412b805e1cd400a8733000204ac09f87cb04a61e8c16482351ea904fe184814e825700bc399873500021b8c09582c9046a0bfc1b4870d1b92055a095c02f0e6a1ccc000825306121c446f2412399b6047e0278ba68103010c0a9403f827e00fa020c11f1c1900fe0208001005e048c3b0812d007e41dc040803707da29ca040c02f20e21f1c020840f007e41dc4b8800102461b8c1188683058a0ae40408113229a1cc41408254824700fc020840f000241dc7a1812b024604b414c800b0b2e189420082c913ba00cc5da818a824700bc83887c70082103c01f907712e226cc00086e30d32469c39b83c5001612ac8b586c50036048a095c02f0082103c01f907712e20004118868305720b140408113064a409a040c0330236062a01fc041081e00bc00080810ec204b4095803720e200fc6188437085610c45d78c11159a04f40708835180a0f0456f413d80660afc0a7412b80021a0c16282b920ee054c8c3899d00861f0457482551c0a11cc1e08061027a115a090c033057e0482040c081081e0104096812b0016165c1e28299000241dc7a1862508020b244ee8033027a313a095c001058a04aa040c041081e000401786e30d32469c39b80eb20ee41c44d987c70016165c8b58625115202040da815f0ad502f63af857080c344e422982d51dba394c2d08ee68083000438880bd00820004017840f04ee018401b9071086e08ea030c02f00c21f1c8384061805e01042c585330e6241bc2c780bd081e000411882c5057200cc0c58197023a3d5402180610996339205ec0010e220104000802f081e09dc2c5858f20de14c400585eb017a0a64261859720e2189423a80990b623fbc16440bd852209ca020c0010e220102051c75b1d8e0b547704041800200bc20786e3037e1cdc35088b1038a099c2078001005e09dc0df858701d61b8c39b86a30d42028c0e28037007e26cc83b88b100660afc05e8f63002e003c00f80bb036a11d41e5814b0996063c02085d8838b0004017840f04ee06fc2c380eb0dc61cdc35186a1014641dc15c81c50066051c02e842d0e4a1f4c56f41c5881e06fc2c380eb20ee2b2422b87d30279028e4d99077012a0a64162800b0b2e17ac31283d5029615ac0518384837f0004017840f04ee1cc429a85330af609f4141803720e2099401f87c7085600cc15f8f63002e003c811814b0cc21fac0df81c50bb2165c13181ee85070004017840f04ee09f429a87310dc608c434182b9006641c40cb87c7007e0824140d1b106f208b213ec5350e6209f414c81490016117c164859708561894200427d84620ae4019819704f70c947aa42778dc61a6419e91a70e6e133429a857b1e860294005818b0b2e1894200803284e70ae41628033023a062a133c14510620b22132c2350066267a12fc2c90602046a129c6e304621a0c1b442438602050c164416182c20d3a03bc5d100ee0b4a117c2c50531048e01281b4824304b40908122835f11b40d7412d825a1d7c3ac8efc845b1df47aa412d9df61d6c791412b8522054a090c11f066214fc4318aa9045239fc750812b1c3d046e096811b0241082601b805d03f3010c12a41239c1a381c0918e14835f38447618e9d03ee3c72022c0451c19050602789fe825b04b4701402f800200bc0d79165028245647bb41b38c1a00620d7c001005e1b9c11a802b0f921e8c3d380190e1e04320a0c001005e183411a8018824338b40908efa827302443e8412d9c1a04b4709413380220d3a098c1350639048e0958e02823f3a2c0228e2d1df200d41149051245d046e09c811f1c7503ce2b18640813f027c0798efb0a0a37b2079c1330272378204fce0d0a0a36da03bc2211301017607981411d69011677c84f11df500be017805d05220004017805d008a046c16280770086491c1e080430d0608c43e486ff00323cc42328015208a027a022c11b005e0114000411b805e00ac000810f8f921e9c3d1868304621bfc00c810da106272450340418082363a02ec10d023201dc0d9811b005600bc1188001058a01744e48018821b00bc000810f008b01141189077021a065c00c410f80ee06cc08d8141005600bc00082c5024a043c0d7813105ce376c0918dee83673ad476b8f011bc23bf407987430671046e3a4875b1e5901760a0811b00b90506079814080ef00ac03b802e821b) (ReplayFast.packedGroup 6 0xfe5eb804f165100ee530804f147900d65e8804f164500ce549804f149500c60e58bc6805700ac7008dba805704ec09481351b65009e3cf8fe480470e941e4400d8b96378c09b8db480072dec524854d16f1000600680030002019c00e85e5109100763d491fa801b000c0008303060e1f32000c0030002009c00690d30d4a00ea006c00305160006000870900020034013801d0006008c018803f0056436c4d984f2806304fc4d990c8803b003401f801d014a04fa00ec001000608cc35289b320e209ac00e827a804f00048ac80270e12000c00080410d061bfc01b810e804f000c14580010e12003400182330002456409f8027023a143c2c58735036500ae08e82c50091003601580310006010c01d8043000200c400682c500061a948698035009213cc019907080870004018800d058a01060019159048201040c991ab0f9213cc8c485c90092018c8cc4041a2b2000c00086e3060a00dc3e5903709e61ea487d8048806b1a9419e400d80021c240068031000600d401dc03b0f9100d601a800d000600043e682f7021e0b2201ac00d0062000c8ac87cf0b3100360008709000600c400080e505921a0c37180370d4a436c13490c5068e003490e403388624402018c0350066000c146876f0b0a160c14582850e7209bc08c800100620afc340809b0082218c42f8aa91f0e010c1148f211c72211c76e40439d4a0ac47434033806a000c0008763006501061958e2d1bc2015c0674035806a00fe306800304660064000403d85ba19043eb9116806f1a9411987350f6500d60018001051600d415f814a806b000c1458285051a000437186a5006a00dc1378233070200f43e587a3024500f6001824102321f1c1d1826b00aa01b42c082c900061a9400086e30466048c2cd84ab0bb2140c89880cf007a08a4288884313361ffc2528073036e17c201bc0030d4a000437182330e6a0c143878368806b000c35280010dc608cc8ac907113661cdc3e3826b003a002c2558625204e19fc82c403385160542018c0030516052a016c54d0ac63332001c02b000600fc000802d058a0452017c14112e500b6001803f000200bc3718031231213cc01b805d0d06010c1048f6f0e220ae43448033005a41bc02f9177013a17bc88284d0806704fc08d80330b161cd41c04031800600fc017800100624624279812d006e1a0c1048f6f0e220ae43448035005a0e0402c862f064601146784035829e00c6001803f000200bc8c484f3006e01740a38711057200cc1c08735061611242c380930fa100b639a873306120c0412982c8800b166c04c87ca800700fc000802f0006001434c87310e660afc1c08033045e050c439400580021c44002401b8e6a005411a80e2800b00c4001802d007e001400d8381027e338400082bf024e016200dc031007e000c00d8000806300b40008003058a00c414c8ce10002000c15f803f0bea0c2a018c02f0e6a00b4000803f00060b1400282bf00620c240aa87ca806309bc1858449006204fc103802680633fdc2ac8ec51e363a7c71d86d31dbd00b6000803f00060b14002802d006204b414c8143027a06c2018c001005e1b8c016873700060afc01f82c5000a09bc33b80d7070200cc0a181030a72469c25287d1036e0f0c89583bd0bde129c8d98e0509563fac3e08f55006a0d4c00480bd006100d63208a2b0fae2812018ceb51bc23a2c19684e4805b0464000802f00060b14002826f0e6a00b40968299048602540308efb1d8a3c8c7d08e3a805b00bc39a80010dc6000c002867701ae034423d91a7052e22a418481010f960da42e485d312b60fc40189142804b013c3ea87d9174d00160018001005e143c16280050d321cc485a8298800b0004001850f007e00bc002858b20de1cd400dc2bf014100160008003007e051415f80330702000c000850f005e0b140a48299057e03440ab814504de00fc39a830b08f6110422487c7088a00b4012865b03b611d400d87c10c261e6c6b68d5b1a5e00141ac823e8037009411b801b0c0e1ed425d81b5078606f41ad89cf137e1f544e5402d8e6a005406b8ced097600b43da91a5155a0f22016c22d017e0582001c03f005e04ac001802d006a0b2403286990e621a84096842f0081019601a82c9046a00bc095802d0006019441880b7007e000401786e3027e048c04f87a32002463a032c02d000600fc08d813e8083046c092403580021c44000802d000604ac01f82b9070204fc02c809f052a04b40798394805b000c095803f000200bc371802d05921c4411a858b20de163c3988531027e04742ca808f010e00d43e082630802184c0918659019900d609f87b50262383470d85fa805b000c095803f000200bc38882b920de0282001c12b04de00fc000802f0dc60464001802d0e22010439b8699025a0a6404a8f1100c23bec7628f231d3e384c78d8667006a07dc55387d70c8101060178731005a0b2411a80010dc604ac3888003007e0e0438781230b3619643d184ab0f96010407c853707061ed404c4041823209bc0a680951e220a5c0208121025a14fc0af87d7071900b6001812b007e0e04000802f0dc600b439b86990d4604b438882b900b2018404a84d509b217ac34440618ace339c678854719f101662b88efa805b0004095803f0702000c01681030272054a016c2b90065)) (q (ReplayFast.packedGroup 6 0x29dc20a800100c200cc83b807b009e277c4f08ca919462a3c912813b1f9618d464e8ca1193e0794453406180f606a46fd803320ee013c653803320ee013c053404393be329c0378a8e806741dc03d861b009e07340198231046a28240668fcd0e1227442db83f9082a26fc19a907513ee17b4913877f00f217cc166816701820dcc8e281e88067086c83b806100863f3403d85ed0aca189402780851fa21c24833922707f21dfc3c8888d0f9a1f2420b85d30f3a02fc0648a85153e2a2c53c85e3066a00cc081816700120dcc437887110f224541f287af021629aa081c1a912bd00ce83b806100f6010c2f68565010a1c249138791111a1f240278fcd1fa21f342e980c9126e3e0436d8a9f0bc629e45458931126a2a1431290670efe02fc081879d082e0fe40d4861b006604440b3889e82230cd40e6837310de21d44388879110620a448a839b072e06946fe83df03d21ebc0d0825b0f620a7435740c98bda06a40e989910191040e2f681a913e22a540e980c9811217cc3b481810382274c09c40bf8f9a105c1fc870908c647f40558a85153e2a2c14d85e3066a0f7c3b488870d5623448104085a0ee01840218fcd00f617b42b281a9009e040c09f83ff03a611a40448ab90be600040c081c1005203ec0d5863d0296184406d82c70576127c7c087c70ddd0186021818900f5010e10d9077008602143848fcd017e018440383c6817f013c54f8837150a41d45454061a0ee0f447e88fcd0e1201ec30d804f0c963f2c05f89f913ea018465c8cd718c632242548c4319961e7c1ff83350842137406481110a4e338c17782f3216e0f7a088c421066a0ffc3cf81cd116e22e44128871110a21f40f4837306863d841cb81a5018e030c3c3878103421c1a064c421066a0ffc03d9077039a186c0b3817302d2452c3e48713021222dc45c81e1110a224c43e834307be37f47b48397034a0a743d8846f0e0d02fe02780bf02ea03240889075197e02f46684111990602f464340c9809e332483a8c84817f31a462e8c5f18c2017c05e871302ce452c3e440bd8aa644644014085a0ee0f44021807b0352186c02780850bde3f3409f85d5024617cc9128093026211a42ed8c5b07020f1c2108d170192040c83a833505ba33f405f87150256059c0e683f9017a414c3bf87bd0c1607d4070852b116e2094438888503d20dbc85d83de8207319c3e98c68817b1edc8af8fed033102160219077009e3f3404287d30baa048c83a8c66810b010c83b804f0252021400083ff18d102161fc80431f9a41dc0e6807b0c36013c9128a0b19ae31a416e8cbf191e31240ba8085199213dc31f8cfd119a040c41581e901822032042c42102ea0b748eb85af19fa1dfc82688c3110622d405e8dfc8087086c02185e320ee1054000807b0c36013c09a870901f2449438e877f0f2618d40a08fd120ce223409e86090f92484c49b8a9511e6174c3ce8f81152e45ec2a485ef0352078c0f281f520b6406408886ab08d602120a0c07b20ee105402181350c6a44943c987090e3a03e402784851f9a3f4444687c9027a484c0198a95151629e41e1846d14d643247f08a7a827b06ac4c8837a826b1f4c20a800120ee01ec0278135153a175483e8cbd01920f742ad9077009e078c0f2863f114e232466788b3020613ec3d081708087086c83b841500f6013c02181350e12282c54f871d138204ea09ac13f002b06a47e98131030a005455c84490275010e027807b20ee04d420a81a9027a1c248928a0b153e332465f871d0efe07d402188d901c2230c3f98cd0827b105483b804f153e335c6648cbf00f641dc16e80010352078c0f284f70c7e33f44648103116607d43d08408826b105483e4129a0ee013c54f406f9fa6060404985851bb206a404485ed03a625841f3806f026a25b41d181288277024c7e985ef0352074c1e1818502fe0edc0948134824f049c0be41398db200a209bc63b05a104d601487e10db104c60819248825b0ffc209800082570ffc000412583520492094d0d70c1e45f2093c1a903a220e40fa83510206193c3bd80d0824b07d48a38f7080f741dc031804f20ee01cc10b807a8247432c647407ba0ee1054027894b129a028c7e58b0320fa1c2489280f915e62c043bf8793111a2c143b687690b0a1aac03d8afe824310543228251023b1c14899411b8c3a12da02fc54700bd00de3948036823309d40fb41158bba3f1a087c415207901662a3805881ff17bc25c403f88e600fa07cc4150e0503ce20a8f6e81cb0ef43ae40e3809e0f4a068c59d0f19033e2eb8df50f95033650287d31411032666487d3198d02fe3e9855519a102f6300872a817328bc3e640b5840a2f6c054c7d317b9029e3e98ca8814b1b845c040a396161f4c047406580ca2c52050c975009e280a04fcc8b009e2da204dc0d7013502762ab8cc08137161492d409597b2013c595408f8d762c22045c2050819021e04390e11659021e1028ad880f3086c4994061a3d212a2024c04900c2005203bd1130442085c51e40758bd602544b686cd09b601e2039c07701fe2922036cb83174e0844597406583fe2fba031cfcd0791018639a91aa80bf11b42ee84910fb90166236861d00b1017623d8f5680b312444814057839e2dba024c445124901162e087ae8087332465f851f19ad010628c82c70a35) (ReplayFast.packedGroup 6 0x93401481bf870e0de441c412d837e04b20e2c12d015206fe102821116f1023e005808e836f1c045d041b583fe2e020d9c00b0c8106c630986e509d506be7838e5b06da3a320d6cb71066a2da20d5cbc500662bd2085c6eb0265010e021810a820f010c08341a580860af20d0c0431815049602181248277010c09d419b808608b2097c043025d02ae02180aa8333010c12c419780860ed20c9c0432405063e02188568317010c410401980860062069c04301a50616021920a82ff010c578417d80862582087c043021d05ee0218af282f3010c8d84173808620fa0b8c0431cc505a6021921082bf010c7d6415d808621da0abc043234905560218482829b010c9064149808645820a3c04322c5050e021914e8283010c55c413d8086405a09cc043204d04de0218f80826b010c7aa41338086197a014c043005104c63bf905a825b2f4c0278b2480e7174403989808257013c5d5412987b62c5a08eccbb009e2e22081c00b0246047408181278066259a081c00b0205048e08e87d7009e25ea08ec00b005d04360278c650066488a06fc0df009e488a06fc0df16350286050800b18c902860278b5e8087010c050810d0c4a07c2021c0430143048c0508127009e0472093c97f0fae25aa091d07722b20a82021c6490ca2197432c86572106288432b86590cba19443249083021a010c4bb411d806643da08dce891d260d94722411188b20002086c6570cb2197432886490219042e15e81f3157101163d481ad136601141d88447020705ec027898d040a27fa054ccc5009e2e4a022c9870192041c31285970bda448c3d48565087a3f343e4804902163db4396804501a205e2022c9b3020601140128718808b18943d487c9130e165c2f69123019226cc08385650092042c37187bd0efe3db40e4872d0dd21c4c3e584171f9a040c24783bd015213cc1c08205009e336c66686b301e20444489804520663ff42a28479198901162dd80448223013c45a820123422a6c23f8cc48153013c0548bd882171cdc24c810a8207261c06481071366040c0278111136600cc320411197b6081466c410b8bda159432f8791101d041e4d98fcd087a468c42680b8820726cc4c381070206259c5c086551f9a10f48d1810b0171041e4d989870f5210f40838fcd234602e43e5897302170e7c906410793661902081c43d0f5206b408183b1088e1c82081c9b3130e040c1cf8447088a1d9c90680b8820719543b3896105b103ae654804f16e9037e1088b5681af31941ff8ca4819b2f7485f8b82819306b42cb85ed0f56176435187c8817f1d243aa8f3c816721ac6fc88051b9d022e398847a810b072c8f6407b8252295a032c6b50235018620f913280431914125811c801700841bf8065078a075c7a18413001641dc030812b04b90186095808a801741dc032800b0c4a104c31b83c507723d0c0308ac5174a2dc44ba897316d22cac5c9819b039e108c8ac87c308ae12ac38780191ffa409c5cc406180ca0f1403040798c3e0cda032c0851e8641dc4d980b308e6010c0328c0f181210b41e08c0320ea30ba032c0850166010c23991591366432483b802106fe104c8c4807906be019435980bf03fe01ec5e040bf95f6421c57240799e860f040758079017e04ac63c40bf817e31dc83a8acc817f2b6c00083ff186a421c62a407998b231fc65b8079213d02ce8ac89b3219218dc83b808500420dfc2098f430b2e189407984ab03e21f0c20080bf231203ac2f683b3071e3fac00082c911ce454c0ed84750166268c1ff89a081671c3c0598018810b00841bf841313664564864808516762e945b48b4d0632095c5d391891fb5021683b802106fe258c04283c100c102164d980850795029e099891a810b3d0c010837f20ee26cc8ac90c9010a104c075918908160324053800081932d445c68ba904ae1ad475d40a78bc62ce43e98b61165a2d3c19a905504ae21e475f891318b640841b58e50810b2dcc3e98b7480ef1054007824f01ae0e9a010d07700420f1403b4021a0ee08ec01083c120ee01da03cc26f00f1008683b841304de3d0c05f8021014e0214021800107fe39ca053c63722b2104c2cb86250bda080c3e18401042902167a1826f004218dc8ac89b320ee104c0428709127e1dac22880a6810b17dc0428b2b165e1f4c5964085841e2ec40428ba7232a2d32010d077020e2c7c5b840138042004c118823509fe037c38582ca817f26cc1e5408d811a052c0a9857b2229029e9198136810f17842d3407780ee089c1aa823d1589021604282f516d10216102824480ef01dc1098b2a80f701ec5d6908908ad01ee10582170d66421c58c40798d6e32b2021c21b1e8601e4021820500660dfc52f4043840a010c03c847300660dfc52d8a6720ea085c52e83bb1461010e102807907820dfc0214079806601e41028bcd0fa62f3a03cc079136611cc019807b159a08145dd907517e101ee03c82050fa600cc0968bbc80f30f040198061810e1f4c56440438066085c5184033843601ec53b807b00f217b40308739006641dc02789df13c2010c547922512c23f340c48af3024e0df4384920d127a032203cc21b00f229dc03d407980f20184019907700f6013c6548ca318ae2a3c2f18fbb02ea1e2432587091f963f347b58c9f194231f448a80bd20421f7c64e407980f6)))) (q (q (q (ReplayFast.packedGroup 6 0xbf409b825300a61da405f803c80a70aac0eb82b5001a0aec0058415020619e433d83c701be020c14b816500a5094e3e682fd0892075c15d800b038200aa0c0c62508ea455c0c081f3024909463e48297201d093e20a913b0aa21f2a126cd1b1a3a0d84690423f9a4a34b41b08d2681eb040c07a40bf925e1d6c05f423796f22e0c9078890820f2af40488298814b02945bf40b18162013c5c340df8c161ef201dc7910f2a04ca015c14b005600ea051c1070129022e051808b01be09e411b408b811609fc138823e849702045f3404d809a0b32124c2a7014109160d783750ba9090e448803319a501262b08048848300fc04091f8847f394475f83651da508f601a808116ed08ee473829900cd08de7558e4b06ca3a5a112c22516dd08ce20a83c8839b2b040198b0681ef251c0ad8f3f1f5e03da05bc1b50a8600cc05b40578142061c40f85d48063015c0e6803080af015c590422f81021f5c04a4229845647e401f418797021f4c5bf410b8f7219e408180050b9e3d7c09b40058f9208a4085848d000903ee0c380fa8457013c11587d7173d08b6583808115ad062e7a2818b059900ee01d8081041908ae3398ba28257089c59b81b5025502de5b38257168d02b605b80ad059908a600d87c8831702ec7bd4101974e01ee112807a81930404027841101420fe41c581030efe059c8ac91db078e03240b880d319b6322c19a907506e61754437818b10f2415404a4171809e02d601980b4800f1f4c0034101871645648ed83c7020203240ed80a4819345643db81031312417434d87a30cf20a4c09982ad01920b32080cb7f0102076c7e8809481930e2c08187b70e521da43b681710202051411480c91f510406080830f051a0f1a064c10304520f1c08080c9230248840af42298ed21b0c146815f061e48848c041718f6e1ca43b486790716040c0768170844f30740278b3a822b10245508114842b017c39e8f78825304a410a4003800605d4019802d805a02a2110c5c90ba6134c7f0421d8c12086e8bd8217826e1f2210ac4a1228d06d60da8c1c8427199c33286631e71023e5ed81ff011d08460058072841b05d455e420b83ee2d5a086c00b03ee0432104c727025d081e0198c64821b04345ab42018c7e3e3420440598de201620fbc04f16be013c3eb8b6280ff002c03f41f18016452a0edc44d03b500de397803683df00cc738410b846a042a0f5c103029a39643bc888c81330bfc04c40058f4600120f4c00b0be503962f780e48393106c5a341b7997e013c5c641b580662cda0d7cb830337336c0b182e282171a640854183991600cc5b34175953600cc524416399b600cc5c141618066001a006c709001904a60de81c30d51046e1e383c903820a62029c0530051038e0058abc8147046c045c08b1caa0d8c730408b86c21712033c0e3025604a2031c06715d501262ae8cba801b012420a810300161edc3dd84110e221c3c37f8019026e1f2c006869919da066c1cf844b02c605842b581f4801b1edc051800b001a022c0ba808f00c6076c0da8bda82eb16cc0db81b30142076c16e8b810f1205d43178e788117002c00681b301460b1c04581c102a60b62006c7b70146012416182c70142002c0c1808b0382054c09f8381063e0032045c41502061c3c37f81370f96006438884110f6e002c0c8833f0b2e0f24031839f15f2066c045923a8307060c0d787591cba3c341b68e8e83071d7c3ad81c90305028e051826f082a002c1e7841502061c3c37f81370f9609bc00c8a0f0e221edc161800b078e1d841cf88e7033607043988587228a162a051c00b0146076e01281b30fae0b72051c6ff0e1e10443dd87b70e22012400580a3183a076c0eb4063882a018a0edcb7f01a6040c05083bd19b6027c09b80cf20ea17542cb8ff50bda126c4c741d7882a002c0e7c0630fa1028e37f870f0822012400580a5042e00cc08184f3026e1f2c22583bd0145072e00583c883933cec1b68e7680931c440244163882a0fac0b1834e8203040418841b180161f42065c415078d012608180490f6e1c3c4088018809310540818411019601241a7801f02c61eec0d8404982061c3c02441b180321cd40d841bf96ce0cd45b741839d521d6c746411f96f60204593410781022dfa071cbad0102307206fce851c860d9473e40818422037c226808123b6027a040c11f01c6113404083d101be07ac0278103013e02e43918107237e1134027820d14a62e7c0c186330151060e050811f0f1202041e8844d01be027c027820d14a607ac08180b9020a1c4c391871f173246745c480930b0a1afc099859b13de12747e285e9022d04061d1830e8103040421e80808203037c2268211013d0206108808081f7060401440df809e08445d390c7239608440d1862d009e028420a83f90f3e038c2088b71249a041482a83e301c22e6443f85fd1f8a2e242f3905681431054050800b01f607ac06f40fb81f600cc08087d7009e10545b140df882a037a080c41500162d5a07dc00b082a08ac5db40f5826e1f2a069cca50103013c5b84051843a020431189a91f12345c07a80fb046226a40288029037e3e6a040c1010392020438583411352036c2718f9b082a0b3c9288349030618ca040c583046203ec06980f5010200a20e4c0f501f608c40e4870b0b061dc4921839c8393) (ReplayFast.packedGroup 6 0x10540818fcd0f7a08740c28293014d00961258cd2803b001408180650272085a00bc02500160074002800d059a011c0b3810301420fe42088029019203f43de9227011200c406686150452005c3c485df037e414a014c415004a00742088c5b00160f240e08005001a0b3402381030056182c308815b015e037c02682a300522be43ca8791008600ec349888d027201040ed80a5070205c409f858d0306034c12481b32372108418f87c71dd500ae20880250016105400e83c9038606f4002800d059a2b8c015879d00721f344da8e49015a018c08d86ab007603dc0a2876d03b6015c0b1403b801610541e481c3038200340028103008615940558f3e807300ac3d380250016105400e83c9000a00341668ae302061f1c7f88089019a00e431292271eda00ea01cc7a30f3a00940058415003a0f240e181bd0196001400682cd15c6040c2278aeb02361aac033805680571044012800b082a00741e481c3037a032c002800d059a2b8c08187c90f964334035844b02363924056916f1f4e03ec36681db014a060c04c8162803b1054002800d059a0094571804702061ea48ed91a90f960e941cf801d0322063431292270f2205342d5879500a500760058fcd157a001400682cd004a1054022844f07ea251c8d48ae30f52433435183bd038607040058fcd003a476c02380db047600ac08b80d11f8a1fc2015c9170d221b5a012c083001600ac04480250fae01ea012c083001600ac0448411000a00341668fcd0122093c065826f009e076c7e880250142294c2628b71035a0c6c7448ed51caa24ac01c866f053e1bcc7bf8950805710540418005001a0b34005810301420fe40458abd041a06a42ff8fcd0306058c01580910196257c3cf833504de02c42d780d501ba05540d0877f01fa02643768055202610645a380a516fe25a44b2889116ee17244ae861720a61f245bd81c902ee05ac389852d116e22e4438888511a20dc41ef87af12460a747fc40b1816218942f682028163058c7e681830142026437680a511222ddc83287891f3e08da048c41510720fa491b85ae81170844041c00b082a073c20a800d000a0b3406d80c10016040c05081f10f921c4c04580cb0106013c0ed8917100e04f411580910fae1e245cc8b89233a2e4a048cb97174e2e745c6846d0c3a02c47b488ff0211020e00581af0016022c06580911f7a10540f887cb0822020c02181831fa602640528b7f11222de45bb8917114e2dea04cc0a10066034c83a8cd2810702443e4800b020646d42258031014a0c24041801703263fac2ea408b882a07c40058fcd008a0ef48a28089011602640528b7f11222de45bb8917114e047a04cc4110016022401880170481022e0668089809e08bc036407d99a6332c2a4847680cf1b2444640658e5a139a029c1391bed008e0d48022809b001420a8947009a0652021c00b082a0f240d481d3001a00140818597244e05f42f68feb011206640f481a5008604a4308814b02a200ec37780db0e3e1f1c24f403d8016040c7e090130286054a015c0d303de089200fc1eb244d006e14881f8802f003400280a107f20dd420e823901820b32002c1d7082200f400281a9106207ec17f8402800b005c00d864300a6191c0028411007a20c40eb82b50576002c0508415003e019c47383c700e207043d491db0f9612344f9808b0efe1ee434280990446093455e81c50482024c0a7854500fa076c032802b030d019616e8065036d01f605082b5082200f441881d7000a005c00d801f00ce239c0e08647082a002c1e387a90f9627cc8ed848d01161ee404c823f0e721c9c05d80a300fa1f5c0408b2e8177002c00d864300a6075c00282b5002e007c03388e70382104401e8415078e1ea43e591db091a028432389f301161ee404c8241057609340f0802b1a7e350408c8d4e80fb002c590811f01e22d1a015c0a107f207841ba8d4504fe353a00fc017000a075c15a800b020d005e00d8643082200f417d8f63002e09b401590b88037104401e86eb003603d47b18017003e42e4015826a803f075c0058411007a006c06786eb01ea007c03e8403089501f67e6802b00cd007e03e8415082200f400d8f63091a02ec23a83f5003e001415a80a1049e022a03ec411007a006c7b182b5001a10543dc8e0f0315019e005806680570ef40eb40058056042c00680050f7a181c01e869903ae104415d800b082a0f1c3d491db157a0494393876500fa1172092c69909d21b5a015c10b082200f441882bb00160a5c015410b800a003406f81d7082200f44188e48800b00f4375841102061ee433c81370009014e01e86eb001a040c01d9226807b075c208800b082a040c8d487c90f9a175c2e9879d007a123451780530d56274c1e3829702ca042c0ed81630302015a085c1d70822002c3e6803d145e014c20a91a9078e0a5c4e987c90f46174c2eb81030d921b340d587b902161e6c0e881f322ae04920d5c16502ce104400587cd007a28bc02986ab082e1f243ce91a9001a0a6c050841507f21ef42d792270c2a090c027822b129203ac0d581b707be474c5cb4243801602840b1894904850596208800b0f9a00f4517805303ae10548d48251078d014e006800b0ed202fc0ed81b300662e0201ec415235210443e487a306a2174c2eb87cd001a002c08182ad0892)) (q (ReplayFast.packedGroup 6 0xcec02d904a801f002c7e681b3078613cc02690c90a860c8c7ed4009801600040c381dd198a06cc001804917b21f4455e85ef012600dc64581a30032003c62284251ffa333424c857b043e134c02680090786071c0d3803c8033002c0c387d1006e322c5ec800103c6331431081b313fe000c3bf80d307fe31940c485d50bbe169c46188790076055c3e48019017e1e9c1e180448077002c62283c31f6213ca01bc00b00760002001c00b030e000400887d300061f4401b803b887a0edc06b40378016000c3e88049157a024c2f7818700221f4c5ec8cc50002077401d86251916068c01b800f188a10947fe8ccd093215ec34884d300960232007c00b001e0f84021804107ad00de00589ff003a061c00080d300321c3c37f83ff026e31943e5844b078600dc18484f3009a052c16288e68007002c0c380110fa633144ff800103ca077401d86250baa164c30a8607003a1bc403d80491f9a17fc21f80d3004a0ffc63280730bde06a409d806b0006022466640738016060c3cf8b0700e6067c6dc8ccd0a96137491484fd07b2375c4564089801613744ff803b0c2a00743788187027e031427e88ad116a00643878713032e14ac0738c4480d722643d187a7026901260058007009202d40524063801606ba024c00b000e27fc031804900d6189401c80190e6204d2024c00b0366001c66d8cbb0d62179c662804919a613e404486f1003a1dfc28f88c91ed622ac48a84b50b7a1eba044c00b0116001c27c8cd300a2018c66280a50c4206cc66d8cbb0d6201244ff8001011216fc2de84950926023c0f381df018e030c4c584df0122006479b40918016336c65d85e70b4a23340d986b1140227f44ff8731026200748d381351e6a1dcc7f68785123a0ccc0ac408f801632ec66281e30401022e005800719a6018c05281b3198a012465d87130e7a1f242e9808b203608043bf816702de01ec5839093201d022e0058007014a079400040899efa079c08a40638016001c66280a50c4206cc66d8cbb0d62179c0248ccd09ba12440318cd309f20852031c00b000e32ec66684910c56161c05281b319b61ac42f38cc5009227fc000859701e618946328039240a0ffc6d680d3003210f4031871319162f64084879f0346170a043c1bb010d0016002868e8107001440e4081800a261203fc0050b6d004e002801280c300140304021800a008203dc0050a1101b6002907c80d700142554067800a1c72032c00502f5018e00281d480bb00140774057800a0aa202ac0051681014e002814880a300148c5404d800a4622023c005028d01160028e74808700146e94041800a40da01dc0050f8100e600287c2806b32ec0198b768063013c0198ccc80572f1c1ff8b208053082c0fb8206804b106402780330306131421080d2803f001434791a8803b00143df4017878601ca008c04f02c206ca007c00508820fc40b44001800a0002006c04f006608145e383ff176d001e0888005801600140ed80a50336003400280170022489c3438791003a1dfc0ed80a5082208e408180a107f2001c0cb8fcd0066003c1c081b304923294666879f08421c541b8886f10f2220c45a8397073637f41ef85bf0c020ba42974007800a003400892270efe076c0528411002e08e405083f9003e00940038249194a2f641b8887b20a9001e0028006804b001456687d3013d007e008800503b60294022801f0fa6023a00fcbd903fe08b2008c00503b6029400b823901420fe4122400f800a076c7e68182800b00340078415002e0014921877100163f3400f8fb50022419411980970195007e00b899d0009004620a8fcd020605cc1e4400f8016003c04a808119b600440128415002e0014921801f0ed100460518017047202841fc8374801f105400b800524861da4393871f0e4606c438987710016040c55e80930b060714007806d023e08f40af805f0481003e002800b082a005c92187690e3e1c8c0448239020602841fc820521820dd40af803e800b002c081800f0ee21da438987230e3e1c9c0af8005011203340088b7f1642047c448820f1492161480680288023002c00787690e4e001404480cd0e3e040c391815f002e08e405083f900220dd4669401180161da4389877101422af412082050b0a40343c4803517a646745ea4005801e1da438f81030e46057c208872720ba1c4c3b8854500163f340028031009e08ac00881010016013c20c8017047202841fc87d70f122d345cc81ad013e294c1b880e7005500c600b823901420fe40b18183041a02640e4841916f622445b78789066a0dc4015c86f10f222d480a8f60800b002c7e6800f0ed21c7c081872302be1044393905d0e261dc400b82c10e7201442c2814b01c217940028163030602645bd889100532de402f8b76800b005c3448239000a028420a83f9009e08ac0088029178a25f45a88ba7173a2db40db8b9712f241a423688b708b621c47768f051d723b641b8855f0426095c12d829f0f06234a014c04f0fae2e64054805f1711004607587d701a5003e00b867d0582002c20a81030052383c01580ed0f3610443dc877702ba1f243b28293033a3e6c065800f002214747e6805c805700a400b82930f2201fc00b4029802e19f4081802902fe002c00284110f7a0874394888d030a112c1a6824e8053104400b867d000a) (ReplayFast.packedGroup 5 0x2a2038c00b098901b600580b880d7002c0674069801605b2033c00b23690196005895e80c7002c1e3405d8016259a02dc00b13fd01660058b7a80af002c66640538016334a028c00b16dd01360058ca48097002c5bf404980162d9a022c00b16f100fe0058b468077002c5ec40338016112a017c00b1915009e0058127005d0046005800f0fa22af459080270022002c3e8803b00161f440c4800b005a010435b826f001e2c8401f807917aa002c1fe803f001e0254016855b16422af400180010afa078c55b805101f2245c03882211e65004600580950fa2062401f8b210c362af400783b7177e0f0c01b80410f3e000c000801103c61aac9274011801616142f78093076e09bc16b80ff207e0e1c0ec801117a9003e0058cc5001e04b2013c00b021a00041ff803301a629dc005810d00020ffc01980d303c613b40818027005a000c3848e990c4a334c05e818f0d81009e005810d07fe009c06940338016043400083ff03c613b40818033040a2f1c02280278006024c2f785850e123a6404d877102a2201c31286912286490402b8026808b002c01680030e123a64312803f017a063c5ea40438372449201cc609007101060038062807b002c384872923461f247e8805320ba12043d38609008204cc156821a8053000c00bc00b002e001c0b14017802e00960818064802f002c0218033007a00b4012801704562242012c04300aa1f5c00740178fae002c01985e71fa23f341e8802500aa060c3cf8017005208dc3c4870911863dac0338879116a24547a79021039a1aac7248b5301c220640184017801600cc4b380170e261c8c38f872702f200c402c801c802f002c01989671f9a060c236812f0f92007403385d70efe168c4618f6b116a24540fa908b01c206d440c8b7b020a005a021c00b005a179c7e6803d00aa00bc04f80a900ca1e7c0218b7f19a641d40228c648087002c3cf802f00ca015405485e7009e2e7c02181f7008b03e438491250efe1e4c28f888d1ed6245430187ae80870fec000403d800e002c2ff803c8063002c0188b7a807b2dbc01980d280770f0c01b402d800e002c01d802d072100ee005811c806f002c01b804f044e1f5c59f4037801604aa01ac00b188a00cc5a3402d801600d2013c05d00d10066005802d0ac60272008c5490165003e0058b79006602a2004c00b0799000e0368007001606bc005818700061f4c00840038016061c662862113fa06cc4ff80030efe0124252800103c607940048fcd030617fc3cf80d307fe319407987970baa065c2ef8c45004a169c4618f6b10f224540078b07033e009c73d80870736096c35687590e9a))) (q (q (ReplayFast.packedGroup 4 0xf4009802500aa1c2400e8027003e020c00291730f9201b43b685c9002e005401a8031099a1b340108a350d26039c7b28037010e0c5c7104033846208d403f40138e1200e448b81050e4e23cc3d487cd002e00cc009803c805311f40164027a0ba00143b440098012091c0e5402181c601ec027808b14a5003e00780119f9a000c0d883bd076e476c21e91a9004e1c7c3848060801f178c3148003002a06c402a80250022003c30c8205009222443cf81a3004200b42c285ef0126009c3bf88130d563f742f791bb099211ac0b384bc804f1c2400e4021804a22442c9805d08da0084461851f0efe1eb400e81ed04120162010c0251122164c02e88cf1f1e123c02c8ed10c12011a00ac0150051002e3938055004a002c7dd821902190056010806f00c6009c00a800880df000c074806f0892110c03e810d00ee0484123807501022ff203ec35900aa009407281ca804301bc22484430006008403e81230029022e3eb804080fb002409080770b0a03a412380750a422ff2010c06f0006018c04d84490886345c0748021004a2ff2037c0070006009c0378027021e072a037cff1244a0504037801501b20394031400b801601f2011c00b004502260058480801b002c006402b801600aa043c00b016d01ee005817480f3002c0e440738016) (ReplayFast.packedGroup 3 0xe400e8001000a1a1c004917b026e1f243898043021a00341ff80591122012c022803f00be00b400b807901e2008401580110029005e0198709003a1a1c01c917b026e1f24021810d0e2605fc02a80250d12157c01e8013008241a445d88c922b6059c0348017001e01ac0898fcd00c90036000804d001a014200bc10d0e720d747198e271c6238d400d81fd0eca1b7c3368e231c56121c16a8bf28013000c0198709003a0014343817f003e1f1c004801100cd00260018033007a1c24002801f1ec6009400e868700860fd438f806102fe005c7e6800900460a442f781c6803f000c012801d08761f22002c0030066)) (q (ReplayFast.packedGroup 2 0x1cc01d802f00e21e7c0d1842500121c4c393805701e2021441788331ed622ec005852a8013000c012805300b604bc3b6801d0afa16143bf802900ad00162ff80e2800300042a280030e12007402a80130066001c00c8021002200543b8876d011219e44464001800e000c019803d00261c2401280550082) (ReplayFast.packedGroup 0 0x40208005000e003c001843d000a00547e180550096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28690 : (runProg 6 (evenMask 217) (s28690,get4 s28690 0) p28690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 30] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h86 h88 h92 h112 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z779 16),(R Z4571 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1531,Z5346,Z1531,Z1531⟩,⟨(R u45 Z2309 45),(R Z6889 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z174,Z3579,Z174,Z174⟩,⟨Z1005,(R Z4823 u124 124),Z1005,Z1005⟩,⟨Z1774,(R Z5660 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z7405,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,⟨Z1190,Z5013,Z1190,Z1190⟩,⟨Z1973,(R (R Z5854 u112 112) u124 124),Z1973,Z1973⟩,⟨(R u86 Z2770 86),(R Z7657 u88 88),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z489,Z4200,Z489,Z489⟩,⟨(R u92 Z1344 92),(R Z5153 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2088,Z6418,Z2088,Z2088⟩,Z2950⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 Z795 16),(R Z4696 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1583,(R Z5379 u124 124),Z1583,Z1583⟩,⟨(R u45 Z2338 45),(R Z7083 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z192,Z3649,Z192,Z192⟩,⟨(R Z1063 u22 22),Z4868,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u107 Z1830 107),Z5710,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2612 113),Z7456,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3875,Z357,Z357⟩,⟨Z1218,(R Z5063 u78 78),Z1218,Z1218⟩,⟨Z1994,Z6058,Z1994,Z1994⟩,⟨Z2817,Z7779,Z2817,Z2817⟩⟩,⟨⟨(R u43 Z528 43),Z4262,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1388 92),(R Z5179 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2175,Z6582,Z2175,Z2175⟩,(R u43 Z3019 43)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z906 u22 22),(R Z4754 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u127 Z1613 127),(R Z5539 u124 124),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u49 Z2505 49),Z7142,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3694,Z247,Z247⟩,⟨(R u86 Z1138 86),(R Z4911 u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1875,Z5761,Z1875,Z1875⟩,⟨Z2654,Z7531,Z2654,Z2654⟩⟩,⟨⟨(R u16 Z373 16),(R Z4052 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1278,(R Z5102 u78 78),Z1278,Z1278⟩,⟨(R Z2047 u111 111),Z6178,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2844⟩,⟨⟨(R u92 Z605 92),Z4432,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1451 92),(R Z5253 u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2224 43),Z6743,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,Z4774,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5610,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R Z7236 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1155,(R Z4949 u124 124),Z1155,Z1155⟩,⟨(R u109 Z1918 109),Z5792,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z7600,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4144 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,(R Z5123 u78 78),Z1315,Z1315⟩,⟨Z2063,Z6330,Z2063,Z2063⟩,Z2867⟩,⟨⟨(R u16 Z682 16),Z4516,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1488,Z5286,Z1488,Z1488⟩,⟨(R u43 Z2246 43),(R Z6820 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z783 16),(R Z4578 u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1545 u22 22) u62 62),(R Z5358 u112 112),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨(R u109 Z2315 109),Z6962,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z178,Z3598,Z178,Z178⟩,⟨Z1019,Z4834,Z1019,Z1019⟩,⟨Z1780,Z5666,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R Z7423 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3842,Z343,Z343⟩,⟨Z1194,Z5017,Z1194,Z1194⟩,⟨Z1981,Z5958,Z1981,Z1981⟩,⟨(R u126 (R u86 Z2775 86) 126),(R Z7678 u88 88),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨Z501,Z4208,Z501,Z501⟩,⟨(R u92 Z1348 92),(R (R Z5160 u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2097 u112 112),Z6434,(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4700 u112 112) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,Z5393,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7098,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1070 86),Z4879,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1841,(R Z5714 u124 124),Z1841,Z1841⟩,⟨(R u113 Z2617 113),Z7474,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z361 16),(R Z3980 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1223 u22 22),(R Z5067 u78 78),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2018,Z6114,Z2018,Z2018⟩,⟨(R u127 Z2822 127),Z7785,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4296 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1394 92),(R (R Z5187 u78 78) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2179,Z6618,Z2179,Z2179⟩,(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z921 86),(R Z4758 u78 78),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u127 Z1618 127),(R Z5548 u124 124),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2509 113),Z7193,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3712,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1142 86) u88 88),(R (R Z4918 u78 78) u124 124),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1880,(R Z5765 u124 124),Z1880,Z1880⟩,⟨Z2667,Z7535,Z2667,Z2667⟩⟩,⟨⟨Z392,Z4072,Z392,Z392⟩,⟨Z1286,(R Z5107 u78 78),Z1286,Z1286⟩,⟨Z2051,Z6198,Z2051,Z2051⟩,(R u64 Z2849 64)⟩,⟨⟨Z618,(R Z4452 u112 112),Z618,Z618⟩,⟨(R (R u92 Z1462 92) u124 124),Z5262,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2229 107),Z6779,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,Z4785,Z985,Z985⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5614 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z7258,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3774,Z314,Z314⟩,⟨Z1160,Z4979,Z1160,Z1160⟩,⟨(R u109 Z1931 109),(R (R Z5808 u112 112) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R Z7634 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z465,(R Z4151 u78 78),Z465,Z465⟩,⟨Z1325,(R (R Z5133 u78 78) u112 112),Z1325,Z1325⟩,⟨Z2067,Z6350,Z2067,Z2067⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z696,(R Z4536 u112 112),Z696,Z696⟩,⟨Z1494,Z5299,Z1494,Z1494⟩,⟨(R u43 Z2252 43),Z6848,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3403,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z787 16),(R Z4630 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u126 (R u86 Z1554 86) 126),Z5369,(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u109 Z2326 109),Z7002,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z184,Z3603,Z184,Z184⟩,⟨(R u92 Z1029 92),(R Z4854 u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u43 Z1789 43),(R Z5675 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2577 49),(R Z7430 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z349,Z3854,Z349,Z349⟩,⟨(R Z1198 u88 88),(R Z5044 u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1986,Z5978,Z1986,Z1986⟩,⟨(R u126 (R u86 Z2780 86) 126),Z7697,(R u126 (R u86 Z2780 86) 126),(R u126 (R u86 Z2780 86) 126)⟩⟩,⟨⟨(R Z508 u78 78),Z4228,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1358,(R Z5166 u78 78),Z1358,Z1358⟩,⟨Z2102,Z6498,Z2102,Z2102⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4734,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1605 127),(R Z5412 u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2490 49),Z7121,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3674,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1077 86),(R (R Z4895 u112 112) u124 124),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1853,(R Z5733 u112 112),Z1853,Z1853⟩,⟨Z2645,Z7492,Z2645,Z2645⟩⟩,⟨⟨Z365,Z4009,Z365,Z365⟩,⟨(R Z1227 u22 22),(R Z5074 u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2025,Z6138,Z2025,Z2025⟩,⟨(R u127 Z2830 127),Z7797,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4371,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,(R Z5205 u124 124),Z1412,Z1412⟩,⟨Z2203,Z6702,Z2203,Z2203⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z927 86),(R Z4762 u78 78),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u64 Z1634 64),(R (R Z5578 u112 112) u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2513 113),Z7210,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3718,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u86 Z1147 86) u88 88),Z4926,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨Z1884,(R Z5771 u124 124),Z1884,Z1884⟩,⟨(R Z2676 u124 124),Z7552,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4112 u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1302,(R (R Z5112 u78 78) u124 124),Z1302,Z1302⟩,⟨Z2055,Z6222,Z2055,Z2055⟩,Z2853⟩,⟨⟨(R u109 Z657 109),Z4474,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,Z5268,Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z6788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z990,(R Z4794 u112 112),Z990,Z990⟩,⟨Z1749,(R Z5627 u112 112),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z7266,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z320,Z3799,Z320,Z320⟩,⟨Z1166,Z4984,Z1166,Z1166⟩,⟨Z1956,(R Z5828 u112 112),Z1956,Z1956⟩,⟨Z2734,(R Z7639 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z475,(R Z4164 u78 78),Z475,Z475⟩,⟨(R Z1329 u28 28),(R (R Z5143 u78 78) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2075,Z6374,Z2075,Z2075⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z750,Z4560,Z750,Z750⟩,⟨(R Z1514 u125 125),(R Z5307 u124 124),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6852,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z791 16),(R Z4673 u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1573,Z5375,Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z7006,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z188,Z3635,Z188,Z188⟩,⟨(R Z1038 u88 88),Z4862,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1815 107),(R Z5698 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z7442,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨Z1208,(R Z5059 u78 78),Z1208,Z1208⟩,⟨Z1990,Z6018,Z1990,Z1990⟩,⟨Z2810,Z7773,Z2810,Z2810⟩⟩,⟨⟨Z512,Z4238,Z512,Z512⟩,⟨(R Z1382 u28 28),(R (R Z5173 u78 78) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6526,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3472,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R Z4746 u112 112),Z883,Z883⟩,⟨Z1609,(R Z5527 u112 112),Z1609,Z1609⟩,⟨(R u49 Z2495 49),Z7138,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1128 86),(R Z4907 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1864,Z5755,Z1864,Z1864⟩,⟨Z2650,(R Z7505 u88 88),Z2650,Z2650⟩⟩,⟨⟨Z369,(R Z4030 u112 112),Z369,Z369⟩,⟨Z1261,(R Z5079 u78 78),Z1261,Z1261⟩,⟨Z2041,Z6154,Z2041,Z2041⟩,⟨Z2840,Z7828,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z576 16),(R Z4404 u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1444 92),(R Z5242 u112 112),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2213 43),Z6725,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z953,Z4768,Z953,Z953⟩,⟨(R u64 (R u16 Z1641 16) 64),(R Z5603 u112 112),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨(R u113 Z2518 113),(R Z7231 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z286,Z3733,Z286,Z286⟩,⟨Z1151,Z4933,Z1151,Z1151⟩,⟨Z1888,(R Z5779 u112 112),Z1888,Z1888⟩,⟨(R Z2680 u124 124),(R Z7571 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z429,(R Z4136 u78 78),Z429,Z429⟩,⟨Z1307,(R Z5118 u78 78),Z1307,Z1307⟩,⟨Z2059,Z6306,Z2059,Z2059⟩,(R u64 Z2857 64)⟩,⟨⟨(R u109 Z664 109),(R Z4495 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1473,(R Z5272 u112 112),Z1473,Z1473⟩,⟨(R (R u107 Z2241 107) u111 111),Z6801,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z166,Z3572,Z166,Z166⟩,⟨Z996,Z4816,Z996,Z996⟩,⟨Z1768,(R (R Z5644 u112 112) u124 124),Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z7281,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z330,Z3813,Z330,Z330⟩,⟨Z1186,(R Z4988 u124 124),Z1186,Z1186⟩,⟨Z1965,(R Z5843 u112 112),Z1965,Z1965⟩,⟨(R u126 Z2762 126),(R Z7653 u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z480,(R (R Z4177 u78 78) u124 124),Z480,Z480⟩,⟨(R u92 Z1335 92),(R Z5149 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2081,Z6394,Z2081,Z2081⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4567,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1519,Z5336,Z1519,Z1519⟩,⟨(R u45 Z2303 45),Z6869,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z780 16),(R Z4572 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1540 u22 22),(R Z5347 u112 112),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u45 Z2311 45),Z6892,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z175,Z3589,Z175,Z175⟩,⟨Z1008,Z4827,Z1008,Z1008⟩,⟨Z1775,Z5663,Z1775,Z1775⟩,⟨(R u113 Z2555 113),Z7406,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,⟨Z1191,Z5014,Z1191,Z1191⟩,⟨Z1975,(R Z5857 u124 124),Z1975,Z1975⟩,⟨(R u126 Z2771 126),(R Z7658 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z495,Z4202,Z495,Z495⟩,⟨(R u92 Z1345 92),(R (R Z5154 u78 78) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2091,Z6422,Z2091,Z2091⟩,Z2956⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 Z796 16),(R (R Z4697 u112 112) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1584,(R Z5385 u112 112),Z1584,Z1584⟩,⟨(R u109 Z2360 109),Z7084,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z193,Z3651,Z193,Z193⟩,⟨(R Z1064 u22 22),Z4869,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7457,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3881,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1219,(R Z5064 u78 78),Z1219,Z1219⟩,⟨Z1995,Z6066,Z1995,Z1995⟩,⟨(R u127 Z2818 127),Z7782,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u43 Z531 43),Z4270,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1391 92),(R (R Z5180 u78 78) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2176,Z6586,Z2176,Z2176⟩,(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z4755 u78 78),Z907,Z907⟩,⟨(R u127 Z1614 127),Z5545,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2506 113),Z7188,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z256,Z3707,Z256,Z256⟩,⟨(R u86 Z1139 86),(R Z4915 u78 78),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1876,Z5762,Z1876,Z1876⟩,⟨Z2661,Z7532,Z2661,Z2661⟩⟩,⟨⟨Z380,Z4056,Z380,Z380⟩,⟨Z1279,(R Z5103 u78 78),Z1279,Z1279⟩,⟨(R Z2048 u111 111),Z6182,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u64 Z2845 64)⟩,⟨⟨(R u92 Z607 92),(R Z4449 u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1453 92),Z5254,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2225 43),Z6753,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z968,Z4778,Z968,Z968⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5611,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),Z7239,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z308,Z3767,Z308,Z308⟩,⟨Z1157,Z4966,Z1157,Z1157⟩,⟨(R u109 Z1924 109),Z5798,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z7601,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4148 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1316,(R (R Z5124 u78 78) u124 124),Z1316,Z1316⟩,⟨Z2064,Z6334,Z2064,Z2064⟩,Z2869⟩,⟨⟨(R u16 Z683 16),(R Z4533 u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1489,(R Z5287 u112 112),Z1489,Z1489⟩,⟨(R u43 Z2248 43),(R Z6823 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z784 16),(R Z4580 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u126 Z1549 126),(R Z5360 u124 124),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2317 109),(R Z6971 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z179,Z3599,Z179,Z179⟩,⟨(R u92 Z1023 92),Z4839,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1781,(R Z5667 u112 112),Z1781,Z1781⟩,⟨Z2574,(R Z7425 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z346,Z3845,Z346,Z346⟩,⟨(R Z1195 u88 88),(R Z5018 u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1982,Z5962,Z1982,Z1982⟩,⟨(R u86 Z2776 86),(R Z7679 u88 88),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z505,Z4212,Z505,Z505⟩,⟨(R u92 Z1349 92),(R Z5161 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2099 u112 112),Z6438,(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2966⟩⟩,⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4710 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1602 127),(R Z5403 u112 112),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7107 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1071 86),Z4885,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1847,(R Z5720 u112 112),Z1847,Z1847⟩,⟨Z2628,Z7481,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z362 16),Z3984,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1224 u22 22),(R (R Z5068 u78 78) u112 112),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2020,Z6118,Z2020,Z2020⟩,⟨Z2823,Z7787,Z2823,Z2823⟩⟩,⟨⟨(R u107 Z547 107),Z4298,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1395 92),Z5198,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2197,Z6622,Z2197,Z2197⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z922 86),(R Z4759 u78 78),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1619,(R Z5561 u112 112),Z1619,Z1619⟩,⟨(R u113 Z2510 113),Z7197,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3713,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u86 Z1143 86) u88 88),Z4921,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨Z1881,Z5768,Z1881,Z1881⟩,⟨Z2670,Z7536,Z2670,Z2670⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4082,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1287,(R Z5108 u78 78),Z1287,Z1287⟩,⟨Z2052,Z6202,Z2052,Z2052⟩,Z2850⟩,⟨⟨(R u45 Z622 45),Z4454,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5263 u112 112),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u107 Z2230 107),(R Z6781 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,Z4789,Z986,Z986⟩,⟨Z1731,(R Z5620 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2527 49),Z7259,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z315,Z3793,Z315,Z315⟩,⟨Z1161,Z4980,Z1161,Z1161⟩,⟨Z1939,(R Z5811 u124 124),Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R Z7635 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z469,(R Z4152 u78 78),Z469,Z469⟩,⟨Z1326,(R Z5134 u78 78),Z1326,Z1326⟩,⟨Z2068,Z6358,Z2068,Z2068⟩,(R Z2889 u88 88)⟩,⟨⟨Z724,Z4538,Z724,Z724⟩,⟨Z1498,(R Z5300 u124 124),Z1498,Z1498⟩,⟨(R u107 Z2270 107),Z6849,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3410,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z788 16),(R Z4632 u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R Z5370 u124 124),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7003,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z185,Z3613,Z185,Z185⟩,⟨(R u92 Z1030 92),Z4859,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u43 Z1792 43),(R Z5682 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2578 49),(R Z7432 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z350,Z3858,Z350,Z350⟩,⟨(R Z1199 u88 88),(R Z5047 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,Z5986,Z1987,Z1987⟩,⟨Z2787,Z7701,Z2787,Z2787⟩⟩,⟨⟨Z509,Z4232,Z509,Z509⟩,⟨Z1360,(R (R Z5167 u78 78) u112 112),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6502,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4735,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R u49 Z2491 49),Z7122,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1094,(R Z4898 u124 124),Z1094,Z1094⟩,⟨Z1856,(R Z5738 u112 112),Z1856,Z1856⟩,⟨Z2646,Z7494,Z2646,Z2646⟩⟩,⟨⟨Z366,Z4010,Z366,Z366⟩,⟨Z1254,(R Z5075 u78 78),Z1254,Z1254⟩,⟨Z2028,Z6142,Z2028,Z2028⟩,⟨(R u127 Z2831 127),Z7818,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4372,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1440 92),(R Z5230 u112 112),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨Z87,Z3519,Z87,Z87⟩,⟨(R u86 Z928 86),(R (R Z4763 u78 78) u112 112),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u64 (R u16 Z1635 16) 64),(R Z5581 u124 124),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨(R u113 Z2514 113),Z7218,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3719,Z277,Z277⟩,⟨Z1148,Z4927,Z1148,Z1148⟩,⟨Z1885,(R Z5774 u112 112),Z1885,Z1885⟩,⟨Z2677,Z7559,Z2677,Z2677⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4122 u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1304,(R Z5115 u78 78),Z1304,Z1304⟩,⟨Z2056,Z6226,Z2056,Z2056⟩,(R u64 Z2854 64)⟩,⟨⟨(R u109 Z659 109),Z4476,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1467,Z5269,Z1467,Z1467⟩,⟨(R u107 Z2238 107),(R Z6794 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨Z162,Z3566,Z162,Z162⟩,⟨Z992,Z4795,Z992,Z992⟩,⟨Z1754,(R Z5633 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z7267,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z321,Z3800,Z321,Z321⟩,⟨Z1167,Z4985,Z1167,Z1167⟩,⟨Z1959,(R (R Z5829 u112 112) u124 124),Z1959,Z1959⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7640 u88 88),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z476,(R (R Z4170 u78 78) u112 112),Z476,Z476⟩,⟨(R Z1330 u28 28),(R Z5144 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2076,Z6378,Z2076,Z2076⟩,Z2893⟩,⟨⟨Z764,Z4564,Z764,Z764⟩,⟨(R Z1515 u125 125),Z5327,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u45 Z2297 45),Z6853,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u16 Z792 16),(R Z4675 u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1574,Z5376,Z1574,Z1574⟩,⟨(R u45 Z2333 45),Z7007,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z189,Z3637,Z189,Z189⟩,⟨Z1042,(R Z4863 u112 112),Z1042,Z1042⟩,⟨(R u107 Z1818 107),(R (R Z5699 u112 112) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z7453,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3864,Z354,Z354⟩,⟨Z1209,(R Z5060 u78 78),Z1209,Z1209⟩,⟨Z1991,Z6034,Z1991,Z1991⟩,⟨(R Z2811 u63 63),Z7776,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u43 Z519 43),Z4240,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1383 u28 28),(R Z5174 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6570,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,Z4747,Z897,Z897⟩,⟨Z1610,Z5528,Z1610,Z1610⟩,⟨(R u49 Z2497 49),Z7139,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1129 86),(R Z4908 u78 78),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1869,(R Z5756 u112 112),Z1869,Z1869⟩,⟨Z2651,(R Z7507 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u16 Z370 16),(R Z4032 u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1267,(R (R Z5083 u78 78) u112 112),Z1267,Z1267⟩,⟨(R Z2043 u111 111),Z6158,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2841,Z7835,Z2841,Z2841⟩⟩,⟨⟨(R Z589 u28 28),Z4406,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1445 92),Z5243,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2214 43),(R Z6736 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z954,Z4771,Z954,Z954⟩,⟨(R u64 (R u16 Z1645 16) 64),Z5604,(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u113 Z2519 113),(R Z7232 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3735,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1152,(R Z4934 u124 124),Z1152,Z1152⟩,⟨Z1889,(R (R Z5780 u112 112) u124 124),Z1889,Z1889⟩,⟨Z2681,Z7597,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),(R Z4138 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1312,(R Z5119 u78 78),Z1312,Z1312⟩,⟨Z2060,Z6314,Z2060,Z2060⟩,(R u64 Z2858 64)⟩,⟨⟨(R Z665 u78 78),(R Z4496 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1477,Z5273,Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z6809,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R (R Z3287 u62 62) u63 63) 64)⟩⟩,⟨⟨⟨Z167,Z3574,Z167,Z167⟩,⟨Z999,Z4819,Z999,Z999⟩,⟨Z1770,(R Z5647 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z7399 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3816,Z331,Z331⟩,⟨Z1187,(R Z4997 u112 112),Z1187,Z1187⟩,⟨Z1966,(R (R Z5844 u112 112) u124 124),Z1966,Z1966⟩,⟨(R u86 Z2764 86),(R Z7654 u88 88),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨Z484,(R (R Z4178 u78 78) u124 124),Z484,Z484⟩,⟨(R u92 Z1337 92),(R Z5150 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2082,(R Z6402 u88 88),Z2082,Z2082⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4568,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1520,(R Z5337 u124 124),Z1520,Z1520⟩,⟨(R u45 Z2306 45),Z6870,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z781 16),Z4574,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1543 u22 22) u62 62),Z5348,(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u45 Z2312 45),Z6906,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z176,Z3591,Z176,Z176⟩,⟨(R u92 Z1017 92),Z4828,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1778,Z5664,Z1778,Z1778⟩,⟨(R u113 Z2556 113),Z7409,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z336,Z3825,Z336,Z336⟩,⟨Z1192,Z5015,Z1192,Z1192⟩,⟨Z1976,(R (R Z5863 u112 112) u124 124),Z1976,Z1976⟩,⟨(R u86 Z2773 86),(R Z7668 u88 88),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z499,Z4204,Z499,Z499⟩,⟨(R u92 Z1346 92),(R Z5157 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2094,Z6426,Z2094,Z2094⟩,Z2960⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u16 Z797 16),(R (R Z4698 u112 112) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1589,Z5391,Z1589,Z1589⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7086,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z194,Z3652,Z194,Z194⟩,⟨(R Z1065 u22 22),Z4872,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1837,(R Z5712 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7458,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,Z3889,Z359,Z359⟩,⟨Z1221,(R Z5065 u78 78),Z1221,Z1221⟩,⟨Z2006,Z6102,Z2006,Z2006⟩,⟨Z2820,Z7783,Z2820,Z2820⟩⟩,⟨⟨(R u43 Z532 43),Z4276,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1392 92),(R (R Z5183 u78 78) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2177,Z6590,Z2177,Z2177⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z908 u22 22),(R Z4756 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u127 Z1616 127),(R Z5546 u112 112),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2507 113),(R Z7190 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3708,Z262,Z262⟩,⟨(R u86 Z1140 86),(R (R Z4916 u78 78) u112 112),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1877,(R Z5763 u112 112),Z1877,Z1877⟩,⟨Z2664,Z7533,Z2664,Z2664⟩⟩,⟨⟨Z383,Z4068,Z383,Z383⟩,⟨Z1281,(R Z5104 u78 78),Z1281,Z1281⟩,⟨Z2049,(R Z6186 u88 88),Z2049,Z2049⟩,Z2847⟩,⟨⟨(R u92 Z611 92),(R Z4450 u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1456 92),(R Z5255 u124 124),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2226 107),Z6755,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3548,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z983,(R Z4779 u112 112),Z983,Z983⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5612 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z7240,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3769,Z309,Z309⟩,⟨Z1158,(R Z4974 u112 112),Z1158,Z1158⟩,⟨(R u109 Z1925 109),(R Z5802 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),Z7602,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,(R Z4149 u78 78),Z455,Z455⟩,⟨Z1317,(R Z5127 u78 78),Z1317,Z1317⟩,⟨Z2065,Z6338,Z2065,Z2065⟩,Z2872⟩,⟨⟨(R u16 Z685 16),(R Z4534 u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1490,(R Z5293 u112 112),Z1490,Z1490⟩,⟨(R u43 Z2249 43),(R Z6824 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z785 16),(R Z4602 u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u86 Z1550 86),Z5364,(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u109 Z2322 109),(R Z6973 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z180,Z3601,Z180,Z180⟩,⟨(R u92 Z1024 92),(R Z4844 u112 112),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1782,Z5668,Z1782,Z1782⟩,⟨Z2575,(R Z7428 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z347,Z3847,Z347,Z347⟩,⟨(R Z1196 u88 88),Z5030,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1984,Z5970,Z1984,Z1984⟩,⟨(R u126 Z2777 126),(R Z7680 u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4214,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1351,(R (R Z5162 u78 78) u124 124),Z1351,Z1351⟩,⟨(R Z2100 u112 112),Z6442,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R Z2968 u62 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1603,(R Z5408 u112 112),Z1603,Z1603⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7109 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1072 86),(R Z4889 u112 112),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1849,Z5721,Z1849,Z1849⟩,⟨Z2639,Z7483,Z2639,Z2639⟩⟩,⟨⟨Z363,Z3988,Z363,Z363⟩,⟨(R Z1225 u22 22),(R Z5069 u78 78),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z2021,Z6126,Z2021,Z2021⟩,⟨(R u127 Z2827 127),Z7788,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4302 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1397,(R Z5203 u112 112),Z1397,Z1397⟩,⟨Z2201,Z6653,Z2201,Z2201⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R Z4760 u78 78),Z923,Z923⟩,⟨Z1625,(R Z5572 u112 112),Z1625,Z1625⟩,⟨(R u113 Z2511 113),Z7200,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3715,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u86 Z1144 86) u88 88),Z4924,(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z1882,(R Z5769 u112 112),Z1882,Z1882⟩,⟨Z2673,Z7537,Z2673,Z2673⟩⟩,⟨⟨(R Z402 u88 88),Z4084,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1296,(R (R Z5110 u78 78) u112 112),Z1296,Z1296⟩,⟨Z2053,Z6203,Z2053,Z2053⟩,(R u64 Z2851 64)⟩,⟨⟨(R u45 Z628 45),Z4455,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u92 Z1464 92) u124 124),Z5264,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2232 107),Z6784,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z988,Z4791,Z988,Z988⟩,⟨Z1742,Z5621,Z1742,Z1742⟩,⟨(R u49 Z2528 49),Z7260,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z317,Z3794,Z317,Z317⟩,⟨Z1163,Z4982,Z1163,Z1163⟩,⟨Z1943,Z5819,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z7636 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z471,(R Z4156 u78 78),Z471,Z471⟩,⟨Z1327,(R (R Z5135 u78 78) u124 124),Z1327,Z1327⟩,⟨Z2072,Z6366,Z2072,Z2072⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u16 Z729 16),(R Z4544 u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1503,(R Z5303 u112 112),Z1503,Z1503⟩,⟨(R u107 Z2272 107),Z6850,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z789 16),(R Z4654 u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u126 (R u86 Z1563 86) 126),Z5373,(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,⟨Z2329,Z7004,Z2329,Z2329⟩⟩,⟨⟨Z186,Z3620,Z186,Z186⟩,⟨Z1031,Z4860,Z1031,Z1031⟩,⟨(R u43 Z1793 43),(R Z5688 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),Z7435,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z351,Z3859,Z351,Z351⟩,⟨Z1206,(R (R Z5048 u112 112) u124 124),Z1206,Z1206⟩,⟨Z1988,Z5994,Z1988,Z1988⟩,⟨Z2797,Z7703,Z2797,Z2797⟩⟩,⟨⟨(R Z510 u78 78),(R Z4234 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1371,(R Z5168 u78 78),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6514,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4738,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1607 127),(R Z5516 u112 112),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u49 Z2492 49),Z7124,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3680,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1126 86),(R Z4904 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1858,(R Z5743 u112 112),Z1858,Z1858⟩,⟨Z2647,(R Z7503 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u16 Z367 16),Z4011,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1255,(R Z5077 u78 78),Z1255,Z1255⟩,⟨Z2032,Z6146,Z2032,Z2032⟩,⟨(R u127 Z2833 127),Z7825,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z559,Z4384,Z559,Z559⟩,⟨(R u92 Z1441 92),Z5231,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2206,(R Z6719 u88 88),Z2206,Z2206⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨Z933,(R Z4764 u78 78),Z933,Z933⟩,⟨(R u16 Z1639 16),(R Z5593 u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2515 113),(R Z7227 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3721,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1149,Z4931,Z1149,Z1149⟩,⟨Z1886,Z5775,Z1886,Z1886⟩,⟨(R Z2678 u124 124),(R Z7567 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z406,(R Z4124 u78 78),Z406,Z406⟩,⟨Z1305,(R Z5116 u78 78),Z1305,Z1305⟩,⟨Z2057,Z6294,Z2057,Z2057⟩,(R u64 Z2855 64)⟩,⟨⟨(R u109 Z660 109),(R Z4493 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1468,Z5270,Z1468,Z1468⟩,⟨(R u107 Z2239 107),Z6797,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨Z164,Z3569,Z164,Z164⟩,⟨Z993,(R Z4796 u124 124),Z993,Z993⟩,⟨Z1755,(R Z5638 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z7272,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z328,Z3810,Z328,Z328⟩,⟨Z1172,(R Z4986 u112 112),Z1172,Z1172⟩,⟨Z1962,(R Z5832 u124 124),Z1962,Z1962⟩,⟨(R Z2757 u22 22),(R Z7641 u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z478,(R (R Z4172 u78 78) u112 112),Z478,Z478⟩,⟨(R Z1333 u28 28),(R (R Z5145 u78 78) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2078,Z6382,Z2078,Z2078⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4565,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1516 u125 125),Z5332,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u45 Z2299 45),Z6857,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z793 16),(R Z4676 u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1575,(R Z5377 u112 112),Z1575,Z1575⟩,⟨(R u45 Z2334 45),Z7042,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z190,Z3639,Z190,Z190⟩,⟨Z1056,Z4864,Z1056,Z1056⟩,⟨(R u107 Z1819 107),Z5708,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z7454,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3866,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1210,(R Z5061 u78 78),Z1210,Z1210⟩,⟨Z1992,Z6042,Z1992,Z1992⟩,⟨(R Z2812 u63 63),Z7777,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4244 u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1385 u28 28),(R (R Z5175 u78 78) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6574,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z904 u22 22),(R Z4751 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u127 Z1611 127),(R Z5529 u124 124),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2499 49),Z7140,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1130 86),(R Z4909 u78 78),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1870,Z5757,Z1870,Z1870⟩,⟨Z2652,Z7513,Z2652,Z2652⟩⟩,⟨⟨(R u16 Z371 16),(R Z4049 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1275,(R Z5084 u78 78),Z1275,Z1275⟩,⟨(R Z2044 u111 111),Z6162,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 Z2842 64),Z7843,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4410 u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1447 92),(R Z5244 u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2222 43),Z6739,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z958,Z4772,Z958,Z958⟩,⟨(R u92 Z1652 92),Z5608,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2520 113),(R Z7233 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3756,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1153,(R Z4947 u112 112),Z1153,Z1153⟩,⟨(R u45 Z1892 45),(R Z5783 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z7598,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4140 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1313,(R Z5121 u78 78),Z1313,Z1313⟩,⟨Z2061,Z6318,Z2061,Z2061⟩,Z2859⟩,⟨⟨(R u16 Z674 16),Z4500,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1484,(R Z5274 u124 124),Z1484,Z1484⟩,⟨(R u43 Z2244 43),Z6812,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R (R Z3288 u62 62) u63 63) 64)⟩⟩,⟨⟨⟨Z172,Z3575,Z172,Z172⟩,⟨Z1001,(R Z4821 u112 112),Z1001,Z1001⟩,⟨Z1771,Z5653,Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z7400,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,⟨Z1188,(R Z5007 u112 112),Z1188,Z1188⟩,⟨Z1967,(R Z5847 u124 124),Z1967,Z1967⟩,⟨(R u126 Z2768 126),(R Z7655 u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z485,(R (R Z4179 u78 78) u124 124),Z485,Z485⟩,⟨Z1339,(R Z5151 u78 78),Z1339,Z1339⟩,⟨Z2085,Z6406,Z2085,Z2085⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z776 u111 111),(R Z4569 u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1522,Z5341,Z1522,Z1522⟩,⟨(R u45 Z2307 45),Z6871,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z782 16),Z4576,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1544 u22 22) u62 62),(R Z5349 u124 124),(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,⟨(R u109 Z2314 109),Z6950,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z177,Z3593,Z177,Z177⟩,⟨Z1018,(R Z4833 u112 112),Z1018,Z1018⟩,⟨Z1779,Z5665,Z1779,Z1779⟩,⟨(R u113 Z2557 113),Z7414,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3830,Z340,Z340⟩,⟨Z1193,(R Z5016 u112 112),Z1193,Z1193⟩,⟨Z1979,Z5903,Z1979,Z1979⟩,⟨(R u126 Z2774 126),(R Z7676 u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z500,Z4206,Z500,Z500⟩,⟨(R u92 Z1347 92),(R Z5158 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2096 u112 112),Z6430,(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2961⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z801 16),(R (R Z4699 u112 112) u124 124),(R u16 Z801 16),(R u16 Z801 16)⟩,⟨Z1599,(R Z5392 u112 112),Z1599,Z1599⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7096,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1067 u22 22),Z4876,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1840,Z5713,Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z7459,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z3890,Z360,Z360⟩,⟨(R Z1222 u22 22),(R Z5066 u78 78),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2017,Z6110,Z2017,Z2017⟩,⟨(R u127 Z2821 127),Z7784,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4294 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1393 92),(R (R (R Z5184 u78 78) u112 112) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2178,Z6594,Z2178,Z2178⟩,(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z920 86),(R Z4757 u78 78),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u127 Z1617 127),Z5547,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2508 113),Z7191,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z265,Z3710,Z265,Z265⟩,⟨(R u86 Z1141 86),(R Z4917 u78 78),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1879,Z5764,Z1879,Z1879⟩,⟨Z2666,Z7534,Z2666,Z2666⟩⟩,⟨⟨Z386,Z4070,Z386,Z386⟩,⟨Z1284,(R Z5105 u78 78),Z1284,Z1284⟩,⟨Z2050,Z6190,Z2050,Z2050⟩,(R u64 Z2848 64)⟩,⟨⟨(R Z613 u80 80),(R Z4451 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5258,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u107 Z2228 107),Z6758,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3551,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R Z4781 u124 124),Z984,Z984⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5613,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z7246,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z310,Z3773,Z310,Z310⟩,⟨Z1159,Z4975,Z1159,Z1159⟩,⟨(R u109 Z1930 109),(R Z5807 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z7603,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,(R Z4150 u78 78),Z459,Z459⟩,⟨Z1324,(R Z5128 u78 78),Z1324,Z1324⟩,⟨Z2066,Z6342,Z2066,Z2066⟩,Z2878⟩,⟨⟨Z688,(R Z4535 u112 112),Z688,Z688⟩,⟨Z1493,(R Z5298 u112 112),Z1493,Z1493⟩,⟨(R u43 Z2250 43),Z6833,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z786 16),(R Z4604 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u126 Z1552 126),(R Z5368 u112 112),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u109 Z2324 109),(R Z6976 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z183,Z3602,Z183,Z183⟩,⟨Z1025,Z4849,Z1025,Z1025⟩,⟨Z1784,(R Z5669 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z7429 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z348,Z3848,Z348,Z348⟩,⟨(R Z1197 u88 88),(R Z5042 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1985,Z5974,Z1985,Z1985⟩,⟨(R u126 (R u86 Z2778 86) 126),(R Z7682 u88 88),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4216,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R Z5165 u78 78),Z1353,Z1353⟩,⟨(R Z2101 u112 112),(R Z6458 u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R Z2971 u62 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4733 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,(R (R Z5409 u112 112) u124 124),Z1604,Z1604⟩,⟨(R u64 (R u16 Z2455 16) 64),(R Z7113 u88 88),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3672,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1076 86),(R Z4894 u112 112),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1850,(R Z5727 u112 112),Z1850,Z1850⟩,⟨Z2642,(R Z7489 u88 88),Z2642,Z2642⟩⟩,⟨⟨(R u16 Z364 16),Z3996,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1226,(R (R Z5070 u78 78) u124 124),Z1226,Z1226⟩,⟨Z2022,Z6134,Z2022,Z2022⟩,⟨(R u127 Z2828 127),Z7791,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4304 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,Z5204,Z1403,Z1403⟩,⟨Z2202,Z6682,Z2202,Z2202⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z926 86),(R Z4761 u78 78),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1627,(R Z5577 u112 112),Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z7206,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3716,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R u86 Z1145 86) u88 88),Z4925,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨Z1883,Z5770,Z1883,Z1883⟩,⟨(R Z2675 u124 124),Z7547,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4104 u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1301,(R Z5111 u78 78),Z1301,Z1301⟩,⟨Z2054,Z6214,Z2054,Z2054⟩,Z2852⟩,⟨⟨(R u45 Z634 45),(R Z4458 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u92 Z1465 92) u124 124),(R Z5265 u124 124),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u107 Z2233 107),Z6787,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z139,Z3563,Z139,Z139⟩,⟨Z989,Z4792,Z989,Z989⟩,⟨Z1743,Z5626,Z1743,Z1743⟩,⟨(R u49 Z2529 49),Z7263,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z318,Z3795,Z318,Z318⟩,⟨Z1164,Z4983,Z1164,Z1164⟩,⟨Z1955,(R Z5823 u112 112),Z1955,Z1955⟩,⟨(R Z2731 u125 125),(R Z7637 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z472,(R Z4160 u78 78),Z472,Z472⟩,⟨(R Z1328 u28 28),(R Z5138 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2074,Z6370,Z2074,Z2074⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u16 Z732 16),Z4556,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1506,(R (R Z5304 u112 112) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z6851,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z790 16),(R Z4656 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1572,Z5374,Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z7005,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z187,Z3632,Z187,Z187⟩,⟨(R u92 Z1035 92),Z4861,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1807,(R Z5693 u112 112),Z1807,Z1807⟩,⟨(R u49 Z2588 49),Z7439,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z352,Z3860,Z352,Z352⟩,⟨Z1207,(R Z5057 u78 78),Z1207,Z1207⟩,⟨Z1989,Z6006,Z1989,Z1989⟩,⟨(R Z2809 u63 63),Z7772,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4236 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1381 u28 28),(R (R Z5169 u78 78) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6522,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4741,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1608 127),Z5517,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2493 49),Z7137,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1127 86),(R Z4905 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1863,(R (R Z5744 u112 112) u124 124),Z1863,Z1863⟩,⟨Z2648,(R Z7504 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z368 16),Z4012,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1258,(R Z5078 u78 78),Z1258,Z1258⟩,⟨Z2038,Z6150,Z2038,Z2038⟩,⟨Z2836,Z7827,Z2836,Z2836⟩⟩,⟨⟨Z565,(R Z4402 u112 112),Z565,Z565⟩,⟨(R u92 Z1442 92),Z5237,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2211 43),Z6722,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3522,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,(R (R Z4765 u78 78) u124 124),Z941,Z941⟩,⟨(R u64 Z1640 64),Z5598,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2516 113),(R Z7229 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3722,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1150,(R Z4932 u112 112),Z1150,Z1150⟩,⟨Z1887,(R Z5776 u124 124),Z1887,Z1887⟩,⟨(R Z2679 u124 124),(R Z7569 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4128 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R Z5117 u78 78),Z1306,Z1306⟩,⟨Z2058,Z6298,Z2058,Z2058⟩,Z2856⟩,⟨⟨(R u109 Z663 109),(R Z4494 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1471,Z5271,Z1471,Z1471⟩,⟨(R u107 Z2240 107),Z6800,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z165,Z3570,Z165,Z165⟩,⟨Z995,Z4813,Z995,Z995⟩,⟨Z1756,(R Z5643 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z7278,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z329,Z3811,Z329,Z329⟩,⟨Z1185,Z4987,Z1185,Z1185⟩,⟨Z1964,(R Z5838 u112 112),Z1964,Z1964⟩,⟨(R (R Z2760 u22 22) u62 62),(R Z7652 u88 88),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z479,(R Z4176 u78 78),Z479,Z479⟩,⟨(R u92 Z1334 92),(R Z5148 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2079,Z6386,Z2079,Z2079⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4566,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1517 u125 125),(R Z5335 u112 112),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u45 Z2300 45),Z6863,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z794 16),(R Z4694 u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1577,Z5378,Z1577,Z1577⟩,⟨(R u45 Z2336 45),Z7073,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z191,Z3641,Z191,Z191⟩,⟨Z1057,(R Z4865 u124 124),Z1057,Z1057⟩,⟨(R u107 Z1828 107),Z5709,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),Z7455,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3868,Z356,Z356⟩,⟨Z1211,(R Z5062 u78 78),Z1211,Z1211⟩,⟨Z1993,Z6050,Z1993,Z1993⟩,⟨(R u127 Z2815 127),Z7778,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4258,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1387 92),(R (R Z5178 u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2155,Z6578,Z2155,Z2155⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z905 u22 22),(R Z4752 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1612,(R Z5537 u112 112),Z1612,Z1612⟩,⟨(R u49 Z2500 49),Z7141,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z244,Z3691,Z244,Z244⟩,⟨(R u86 Z1131 86),(R Z4910 u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1873,(R Z5758 u124 124),Z1873,Z1873⟩,⟨Z2653,Z7517,Z2653,Z2653⟩⟩,⟨⟨Z372,(R Z4051 u78 78),Z372,Z372⟩,⟨Z1276,(R (R Z5085 u78 78) u124 124),Z1276,Z1276⟩,⟨(R Z2046 u111 111),Z6174,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2843⟩,⟨⟨(R u92 Z599 92),Z4430,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1450 92),Z5248,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u43 Z2223 43),Z6742,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z959,Z4773,Z959,Z959⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5609,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R Z7234 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3763,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1154,Z4948,Z1154,Z1154⟩,⟨(R u45 Z1898 45),Z5789,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),Z7599,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4142 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1314,(R (R Z5122 u78 78) u112 112),Z1314,Z1314⟩,⟨Z2062,Z6322,Z2062,Z2062⟩,(R u64 Z2860 64)⟩,⟨⟨Z679,Z4514,Z679,Z679⟩,⟨Z1487,(R Z5280 u112 112),Z1487,Z1487⟩,⟨(R u43 Z2245 43),(R Z6818 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3317⟩⟩,⟨⟨⟨Z173,Z3578,Z173,Z173⟩,⟨Z1002,Z4822,Z1002,Z1002⟩,⟨Z1772,(R Z5658 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z7402,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z333,Z3818,Z333,Z333⟩,⟨Z1189,Z5012,Z1189,Z1189⟩,⟨Z1969,(R Z5853 u112 112),Z1969,Z1969⟩,⟨(R u126 (R u86 Z2769 86) 126),(R Z7656 u88 88),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨Z488,(R (R Z4180 u78 78) u124 124),Z488,Z488⟩,⟨Z1342,(R (R Z5152 u78 78) u112 112),Z1342,Z1342⟩,⟨Z2087,Z6414,Z2087,Z2087⟩,Z2946⟩,⟨⟨(R u16 Z778 16),(R Z4570 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1525,Z5343,Z1525,Z1525⟩,⟨(R u45 Z2308 45),Z6872,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3357⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28690 ok28690)
