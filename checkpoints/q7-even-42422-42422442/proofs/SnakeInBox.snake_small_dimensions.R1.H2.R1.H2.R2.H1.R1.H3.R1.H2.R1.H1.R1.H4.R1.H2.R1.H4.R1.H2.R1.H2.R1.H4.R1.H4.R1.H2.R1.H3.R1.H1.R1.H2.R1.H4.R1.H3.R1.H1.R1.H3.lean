import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s41026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 936856486041649194) (lf 57349)) (node (lf 97318390292621) (lf 864793393975787578) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 927847087897952320) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 116012436766762) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3195205) (lf 1153025970828460092) (lf 11476770955)) (node (lf 34638441930803) (lf 1135023665269669972) (lf 34638441930803) (lf 34638441930803)) (node (lf 1071971074416656582) (lf 1135019264605519918) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298240007368015970476) (lf 936856483759947784) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029082) (lf 7527136360068471586846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 9298023806540972556346) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028053) (lf 1153051256509267982) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1581217) (lf 131954482479144) (lf 1581217) (lf 1581217)) (node (lf 141300197728433) (lf 1135007169977434152) (lf 141300197728433) (lf 141300197728433)) (node (lf 1013430876934635680) (lf 8265069196502723313736) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 68727732084797) (lf 140750240350270) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1597587) (lf 3408159) (lf 140749837828152) (lf 1597587)) (node (lf 8707709976289488437388) (lf 1116994973108994106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 954876382243618894) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 950367286131720252) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758472325) (lf 3490125) (lf 1153051259730493502) (lf 13758472325)) (node (lf 100617327796375) (lf 864777994169024542) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322191048) (lf 7379535399074901999670) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911055) (lf 7231862344203410636812) (lf 16040911055) (lf 16040911055))) (node (node (lf 118759605141654) (lf 3391869) (lf 118759605141654) (lf 118759605141654)) (node (lf 16980091067) (lf 8265060166213724373022) (lf 16980091067) (lf 16980091067)) (node (lf 1007709) (lf 8855364999165921312826) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 17181310996) (lf 16712130743) (lf 16712130743))) (node (node (lf 10773348921001831055364) (lf 116561320181844) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 1135012667535654952) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9150539935839179931724) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 828759099465728036) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 1098986073030033476) (lf 11074117765)) (node (lf 16107577516) (lf 1080971125838446656) (lf 16107577516) (lf 16107577516)) (node (lf 12249124504285601103884) (lf 927841584031383598) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846282987) (lf 96767761776648) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 3391835) (lf 1153052362329145452) (lf 113810124955787)) (node (lf 1405189058262908968) (lf 1116987276192055326) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 102762974726248130400632852) (lf 7600959378354602573878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 1153052355886694412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627475) (lf 878304192522305566) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 9298239963929923944478) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 8265042170506912530496) (lf 2056347) (lf 2056347)) (node (lf 141303956300009) (lf 846770199171924010) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 126456052375714) (lf 131948911902755) (lf 126456052375714) (lf 126456052375714)) (node (lf 117111747289221) (lf 100067101294638) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 9150593983432754987092) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 1153055656032239652) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3309881) (lf 1153025970157371442) (lf 13355835527)) (node (lf 12685090995) (lf 954875284275494988) (lf 12685090995) (lf 12685090995)) (node (lf 8707800064226900869260) (lf 918839882200645678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 882802293115224072) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 3260777) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487963) (lf 7600878300367170224158) (lf 33539064487963) (lf 33539064487963)) (node (lf 581655) (lf 8855392018564662329398) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 114361021612046) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777367054) (lf 13087637544) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864796144299327646) (lf 105557411610664) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980353229) (lf 8855392024062220468288) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 855781796473192498) (lf 2056315) (lf 2056315))) (node (node (lf 58827831894059) (lf 918834384642531382) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259987013) (lf 954863188104085558) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 116012436537358) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 8560136018197622521894) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 1153049059365027882) (lf 1106053)) (node (lf 130303739125901) (lf 918836583665713187) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1116998272247857216) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 116011094638652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3342661) (lf 1062963873886076988) (lf 13624270987)) (node (lf 93694038668630720082395158) (lf 1117015863829921888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1071970524325265550) (lf 1135020364117164078) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856929871) (lf 1098992667415445512) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671546503) (lf 3277173) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 8855301933377975222302) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 8265042167208377647162) (lf 8120901705) (lf 8120901705)) (node (lf 16712114389) (lf 104464342564884) (lf 16712114389) (lf 16712114389))) (node (node (lf 1335331) (lf 11544059950) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 954865381221548072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 843877) (lf 8265096218100487585864) (lf 843877) (lf 843877)) (node (lf 14020088513050675347516) (lf 129756332032108) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 1044938479454978108) (lf 1409359877)) (node (lf 34637770743823) (lf 1135014320964337722) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772246155) (lf 1117009267364134996) (lf 15772246155) (lf 15772246155)) (node (lf 1117020816129425608) (lf 116012436930622) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1171471) (lf 3490127) (lf 1153049061109858372) (lf 1171471)) (node (lf 9076653869361651925158) (lf 954849988058611742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898653896) (lf 8264979114614571089974) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662171752) (lf 882802293383659532) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 8265069173412979130398) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 8855392020763685584954) (lf 614427) (lf 614427)) (node (lf 2023607) (lf 129756331606036) (lf 2023607) (lf 2023607))) (node (node (lf 15369347237) (lf 138551552737404) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 1008918473160097832) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 9298167931624653324364) (lf 1990891) (lf 1990891)) (node (lf 17249034431) (lf 1044931881579905060) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 1105927) (lf 3326251) (lf 130855843790958) (lf 1105927)) (node (lf 1466419) (lf 1135014321366990912) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 1116992771199516718) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 792723703497785352) (lf 15772246187) (lf 15772246187))) (node (node (lf 113259295359110) (lf 3408225) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622839) (lf 864777994169073694) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 9150485880549023481910) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303419347153) (lf 801728704132038670) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832377997) (lf 900827138461597726) (lf 14832377997) (lf 14832377997)) (node (lf 34638576082975) (lf 102266124582952) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 7600977398250670227520) (lf 6510321741) (lf 6510321741)) (node (lf 141303956283577) (lf 97868347342898) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31338833174565) (lf 136352529055790) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 112161729380398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 9298276022413756923988) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 855780697364217894) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122313) (lf 3244349) (lf 936852088934596664) (lf 1122313)) (node (lf 16443220147) (lf 1117004870861127756) (lf 16443220147) (lf 16443220147)) (node (lf 1695823) (lf 1080969471201902638) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 1098975075229401096) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 945853788618670227) (lf 3244397) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638576115755) (lf 9150404802561591132190) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 9150593966940080570422) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 140749300678670) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282391) (lf 102265520603176) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441187619047702584) (lf 116553870065704) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 9150593972437638709312) (lf 778319) (lf 778319)) (node (lf 8255332411) (lf 882806692772347960) (lf 8255332411) (lf 8255332411))) (node (node (lf 10994736881380117200906) (lf 954870335600754742) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12101532526851584983048) (lf 1135007173199233078) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927719) (lf 116009886548010) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 1153052357631524902) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 1044932981896839218) (lf 1597573)) (node (lf 103915728511117) (lf 927848738104918074) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262138234951729288) (lf 1080973873275338824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 14161674416) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3424585) (lf 1153051259596275772) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 1117024659922944112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573321) (lf 1135023662652096558) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 1152999579327774732) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12416458903) (lf 3424633) (lf 12416458903) (lf 12416458903)) (node (lf 1423205656265465914) (lf 7600959365160463040542) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1777877) (lf 7600977394952135344186) (lf 1777877) (lf 1777877)) (node (lf 9298276040563618513108) (lf 96768163627028) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 417827) (lf 102266124656698) (lf 417827) (lf 417827)) (node (lf 9445602263833815416992) (lf 1135009369000722472) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 942183) (lf 8855446071655795523656) (lf 942183) (lf 942183)) (node (lf 141304224768237) (lf 140753058922600) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 882809992380973118) (lf 2483134469)) (node (lf 61026049777679) (lf 918839888039215168) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 1135030262943416416) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 17181573203) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723143) (lf 3473749) (lf 1071984268622545000) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 1134993975837786142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 7379562420672666271798) (lf 1745107) (lf 1745107)) (node (lf 202317723697256) (lf 1153019370537369612) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 3959644179) (lf 107212987236382) (lf 3959644179) (lf 3959644179)) (node (lf 16980091053) (lf 8265096195010743402526) (lf 16980091053) (lf 16980091053)) (node (lf 1810635) (lf 9150593969139103825978) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 114360216453156) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 56628540203047) (lf 105564055535662) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 1135020364117164072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 8265096221399022469198) (lf 1990819) (lf 1990819)) (node (lf 16846348479) (lf 936849888569131044) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 140753059053672) (lf 4764852231)) (node (lf 11289920815357025861650) (lf 1008916278633300040) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912724033677) (lf 918836583665713198) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930661) (lf 792724803009429512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1006739465) (lf 3514795) (lf 1006739465) (lf 1006739465)) (node (lf 1581241) (lf 1008893184392413214) (lf 1581241) (lf 1581241)) (node (lf 729171) (lf 8855355989767643299894) (lf 729171) (lf 729171)) (node (lf 141303419314353) (lf 1098966279539032078) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120958896832666) (lf 1008895937332641822) (lf 120958896832666) (lf 120958896832666)) (node (lf 12953575611) (lf 113261241024552) (lf 12953575611) (lf 12953575611)) (node (lf 8389369933) (lf 9150503900445091135552) (lf 8389369933) (lf 8389369933)) (node (lf 141303956054201) (lf 107763951992900) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 57728185999399) (lf 837769597188259894) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 131952938975278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 9298276037806919712880) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 1062946280223637542) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13490004101) (lf 3375425) (lf 936856486981173304) (lf 13490004101)) (node (lf 16443187365) (lf 1008919579315667022) (lf 16443187365) (lf 16443187365)) (node (lf 12322920488879339913230) (lf 1008916274136809518) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057627309) (lf 1153019370268934152) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 151738241949700) (lf 3162479) (lf 151738241949700) (lf 151738241949700)) (node (lf 105015911276715) (lf 7527109338470707314718) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 9298276005921082507318) (lf 2023635) (lf 2023635)) (node (lf 13724936101522781798484) (lf 936853185627668494) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720663361889681550) (lf 109964249595944) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926223011896) (lf 138546786975784) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348696) (lf 9298276011418640646208) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 114361827065916) (lf 16980599019) (lf 16980599019))) (node (node (lf 129204227498123) (lf 1080963977066709046) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 927843789363068986) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 17181179987) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 1044931881982558250) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 855785096081817656) (lf 1597575)) (node (lf 6936768500368374268044) (lf 1008913531397734458) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 954875282731991116) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 130856045117550) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11610988683) (lf 3293515) (lf 1044949475510779966) (lf 11610988683)) (node (lf 101717107859607) (lf 94568603516958) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 1117024657037197358) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 96767761809420) (lf 16175194343) (lf 16175194343))) (node (node (lf 14564139169) (lf 3539321) (lf 14564139169) (lf 14564139169)) (node (lf 106115557187757) (lf 9150485867354883948574) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711885001) (lf 9150503897146556252218) (lf 16711885001) (lf 16711885001)) (node (lf 8121147447) (lf 104465416306708) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466531) (lf 105564659540032) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 954868679756480552) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 9298239987019668127816) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 792724804888477732) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 140750240481342) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 954870336271843392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124504285601153092) (lf 837769590141796398) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 936825697433911304) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750411) (lf 3408215) (lf 9003074085033454960744) (lf 25840603750411)) (node (lf 66524279136297) (lf 864785697058848798) (lf 66524279136297) (lf 66524279136297)) (node (lf 1744981) (lf 8265006136212335362102) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 936856484028383244) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1532059) (lf 878301993499017246) (lf 1532059) (lf 1532059)) (node (lf 35738356244535) (lf 8855446048566051340318) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 9298276008120105762874) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 114360350670886) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88859811120682653817520134) (lf 113262784528430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 1080987063388209192) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 9298167932724164952142) (lf 7852597349) (lf 7852597349)) (node (lf 140754267586750) (lf 1153024869706203172) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 140753864360052) (lf 11208302727)) (node (lf 12550824083) (lf 1135017068199903304) (lf 12550824083) (lf 12550824083)) (node (lf 130305886822541) (lf 1080966172666970158) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590604) (lf 936842190108573704) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 18253725708) (lf 3309923) (lf 18253725708) (lf 18253725708)) (node (lf 1531963) (lf 6863008537417445982238) (lf 1531963) (lf 1531963)) (node (lf 680007) (lf 8265069186607118663734) (lf 680007) (lf 680007)) (node (lf 9445818464107210014896) (lf 7010510423617259749390) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 136350985551912) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 8855365002464456196160) (lf 1843421) (lf 1843421)) (node (lf 9445854497302812229816) (lf 130853696176238) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112224777) (lf 864791194952532022) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 864791195556511798) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 950362884863918092) (lf 16443547845) (lf 16443547845)) (node (lf 141304224751809) (lf 6936804525309719674918) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2885787659) (lf 3506497) (lf 1153049060304551992) (lf 2885787659)) (node (lf 134153036562610) (lf 1008922877850550356) (lf 134153036562610) (lf 134153036562610)) (node (lf 114912858267791) (lf 927853678659469358) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 936852085713371144) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 3441009) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 8855274911780210950174) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 7822284280641524072506) (lf 2023575) (lf 2023575)) (node (lf 16712114419) (lf 1062963870799069198) (lf 16712114419) (lf 16712114419))) (node (node (lf 1319071) (lf 123156241842216) (lf 1319071) (lf 1319071)) (node (lf 106115691389105) (lf 954863182198259752) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622460577) (lf 8855355999663247949896) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056379) (lf 1044939577892864062) (lf 2056379) (lf 2056379))) (node (node (lf 8633913990596238000266) (lf 1116992771199623222) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013061) (lf 1116994973712973882) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 140751649669156) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 936852087995072554) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 1044949474168602666) (lf 90119)) (node (lf 130304007577771) (lf 878307492936286266) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 954868685662224448) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 140751649718314) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3227973) (lf 936856487249608764) (lf 13624254603)) (node (lf 31339772796967) (lf 1135023667417153620) (lf 31339772796967) (lf 31339772796967)) (node (lf 936862535504150670) (lf 1008919572671741998) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298226494919463764140) (lf 1044949471886901256) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1499287) (lf 3178869) (lf 1499287) (lf 1499287)) (node (lf 9224227824150619963546) (lf 7600923336363444011038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 7527172404258653405242) (lf 8120901717) (lf 8120901717)) (node (lf 16980582645) (lf 1153052356020912142) (lf 16980582645) (lf 16980582645))) (node (node (lf 1843361) (lf 136352529055784) (lf 1843361) (lf 1843361)) (node (lf 106115288670369) (lf 864793387331960872) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214430691488) (lf 8855365006862502707272) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 68727329366077) (lf 114362363936836) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 855787295105073212) (lf 7158066364012550996100)) (node (lf 34637770743847) (lf 1116994970222878778) (lf 34637770743847) (lf 34637770743847)) (node (lf 13758980235) (lf 1117005968829251662) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 116012436914236) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112711552835717) (lf 3359055) (lf 1044949475913433156) (lf 112711552835717)) (node (lf 135801968418983) (lf 900806791724859422) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080978823360118984) (lf 7527109351664846848054) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080995317913796814) (lf 1153011673955860492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118759605059720) (lf 3416479) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953559213) (lf 8855355976573503766558) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 9150512904345811009594) (lf 761883) (lf 761883)) (node (lf 2023667) (lf 114361557778452) (lf 2023667) (lf 2023667))) (node (node (lf 10773348921001831055364) (lf 123156846370912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 918844280247222312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9298113888429124780108) (lf 1990887) (lf 1990887)) (node (lf 9445872510601273245884) (lf 846773497975242788) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 140750643134532) (lf 13221601413)) (node (lf 131954281685164) (lf 1116998271643877440) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912724082885) (lf 954863182198259758) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 855771899257929736) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 3539291) (lf 1153055660864077932) (lf 113810124955783)) (node (lf 1405189058732695592) (lf 1135001674701570078) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 134704738771141) (lf 7822320307239519846454) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 96766552866830) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550627467) (lf 864780749256523806) (lf 12550627467) (lf 12550627467)) (node (lf 35738356146207) (lf 9298275992726942973982) (lf 35738356146207) (lf 35738356146207)) (node (lf 1126020867216195738) (lf 8855337980866691924032) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 136905775456441) (lf 855777398426681386) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 126455045701766) (lf 131954482479150) (lf 126455045701766) (lf 126455045701766)) (node (lf 8412670172896167502018) (lf 102266124582958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 9298167936022699835476) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 792727004045983782) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 140751448457266) (lf 11208417415)) (node (lf 12416606373) (lf 1008918477656555596) (lf 12416606373) (lf 12416606373)) (node (lf 8707854109071898132620) (lf 927847081589604398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 114361021562888) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422724115) (lf 3342697) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232307) (lf 7822239229252087496734) (lf 67624059232307) (lf 67624059232307)) (node (lf 974871) (lf 9150539923744552026166) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 1044931880103510030) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572064459407374) (lf 13086605352) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 109955994992680) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 9150539929242110165056) (lf 1810637) (lf 1810637)) (node (lf 8389615731) (lf 140749435043890) (lf 8389615731) (lf 8389615731))) (node (node (lf 10994520702000933650442) (lf 918841538581725238) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729259970569) (lf 1008906383632629814) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 140751649488910) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 1153024869840420902) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 855781797546934322) (lf 1138821)) (node (lf 103915728511141) (lf 918836589504331834) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 1135012670757371968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 116011228856382) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476885643) (lf 3211591) (lf 1071971073140834364) (lf 11476885643)) (node (lf 93696104730989123407855654) (lf 1117015865977405536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858317001) (lf 1008922871206674478) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856929839) (lf 140751448113160) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282224791) (lf 3252619) (lf 12282224791) (lf 12282224791)) (node (lf 68723839311931) (lf 9150449838557864919070) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272277) (lf 8855337977568157040698) (lf 15101272277) (lf 15101272277)) (node (lf 16980549861) (lf 129753110380564) (lf 16980549861) (lf 16980549861))) (node (node (lf 303139) (lf 13087637550) (lf 303139) (lf 303139)) (node (lf 9445602264933595545776) (lf 1008908577555300392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 876645) (lf 8855392028460266979400) (lf 876645) (lf 876645)) (node (lf 14020088513050675216444) (lf 130855843659886) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 1062952877964492860) (lf 2483101701)) (node (lf 61027123585067) (lf 900825489529700416) (lf 61027123585067) (lf 61027123585067)) (node (lf 8634004080183119200394) (lf 1135023665873649748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465800) (lf 116012436979780) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 2080497675) (lf 3539279) (lf 1153051260133146692) (lf 2080497675)) (node (lf 9076653869361651925142) (lf 1008893184392364062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696403) (lf 8855274924974350483510) (lf 696403) (lf 696403)) (node (lf 1657386792662171752) (lf 114361021595660) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2080595987) (lf 3539325) (lf 2080595987) (lf 2080595987)) (node (lf 139101174472877) (lf 8855364983772758523934) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007643) (lf 9150539925943575281722) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 140753058463764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284114751620) (lf 107214597963822) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412128261) (lf 1080976068271767592) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 9150666036628746534988) (lf 1925315) (lf 1925315)) (node (lf 17249001711) (lf 1062946280089419812) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 134154378674292) (lf 1006706695)) (node (lf 11289668611578869858322) (lf 918844288233209928) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 130305886871693) (lf 1135007169977434158) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 6789140484234552836104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113260302033034) (lf 3440993) (lf 113260302033034) (lf 113260302033034)) (node (lf 12953526455) (lf 900806791724908574) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269854716114) (lf 9298059833138968330294) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 141303419347121) (lf 828750301896310798) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14832607393) (lf 918841536971112478) (lf 14832607393) (lf 14832607393)) (node (lf 34638307647519) (lf 105564659515432) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389402717) (lf 7822338327135587500096) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238713) (lf 101166882226232) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 22542605918217) (lf 138549404860462) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 113261241024558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 9150666047623862812768) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 882802295128490022) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4899282953) (lf 3277117) (lf 8560136028093227171896) (lf 4899282953)) (node (lf 16443138213) (lf 1135019267223158860) (lf 16443138213) (lf 16443138213)) (node (lf 12322920488879339946054) (lf 1116998268757737518) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057823917) (lf 140749300629512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 151734014066692) (lf 3260781) (lf 151734014066692) (lf 151734014066692)) (node (lf 94905178124558541550665754) (lf 9297978755151535980574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 9298167919530025418806) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 1153019370671587342) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 105014166282383) (lf 107214866432040) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702584) (lf 123151745138728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 9298167925027583557696) (lf 778271) (lf 778271)) (node (lf 8255266875) (lf 114361558630456) (lf 8255266875) (lf 8255266875))) (node (node (lf 90068884532267569981440010) (lf 1008906383028650038) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12101532535098123534344) (lf 864793394579767354) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 6912794663) (lf 14161412256) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 855780697632653354) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1062947380406353970) (lf 1138823)) (node (lf 130304812916909) (lf 954865386523361338) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769480) (lf 1117002670294368328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 127557510234216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167489035) (lf 3457353) (lf 1153052359107919932) (lf 5167489035)) (node (lf 105015777091763) (lf 1117024662070427760) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595529) (lf 1080987063388209198) (lf 132505178595529) (lf 132505178595529)) (node (lf 110620845065368920025317422) (lf 738667307118788620) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416376969) (lf 3449251) (lf 12416376969) (lf 12416376969)) (node (lf 173731159187514) (lf 7822320294045380313118) (lf 173731159187514) (lf 173731159187514)) (node (lf 15101272265) (lf 7822338323837052616762) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 96768432095252) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 107214867365946) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 900825483422728232) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 9150593976835685220424) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 140753327358060) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 114361961414718) (lf 4630618117)) (node (lf 61027123585039) (lf 918841539252813888) (lf 61027123585039) (lf 61027123585039)) (node (lf 59929625468997) (lf 1117024660526923888) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 140753059340392) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154370575) (lf 3490133) (lf 140753059315816) (lf 3154370575)) (node (lf 1515577) (lf 94568603566110) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 7527136373262611120182) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 936852085981806604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302683) (lf 107213927727134) (lf 1302683) (lf 1302683)) (node (lf 2072765) (lf 8855392005370522796062) (lf 2072765) (lf 2072765)) (node (lf 2056413) (lf 9298167921729048674362) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164280) (lf 140748495519780) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88858040197222780681601030) (lf 107215269134382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 1008922871206674472) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 9150539936938691559502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16846282943) (lf 1153022670682914852) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 1099008063262589036) (lf 4765048839)) (node (lf 12550856883) (lf 1008916280780783688) (lf 12550856883) (lf 12550856883)) (node (lf 130306960662733) (lf 927843783054671918) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930637) (lf 6567788562548890320904) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 149534520999944) (lf 3539297) (lf 149534520999944) (lf 149534520999944)) (node (lf 16711688377) (lf 1080950779504082974) (lf 16711688377) (lf 16711688377)) (node (lf 729159) (lf 9150503894947532996662) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 140748226936846) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990895282853200012) (lf 1008913529518686238) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115691372703) (lf 116559775957032) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 9298077853035035983936) (lf 15101305045) (lf 15101305045)) (node (lf 136904835801273) (lf 13960085664) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57727112241161) (lf 837769590745808950) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 136350985551918) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 116010289004552) (lf 16443613413) (lf 16443613413)) (node (lf 17248821441) (lf 1098975077242667046) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 109960357789828) (lf 3408193) (lf 1153029269094957112) (lf 109960357789828)) (node (lf 16443220133) (lf 1080977173353726030) (lf 16443220133) (lf 16443220133)) (node (lf 131405666967755) (lf 1080973869248479278) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590605) (lf 936849886690082824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 7600896314765679738910) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728663) (lf 7379562422871689527354) (lf 1728663) (lf 1728663)) (node (lf 13724936103172250566740) (lf 1153025967741452302) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 855771900802187414) (lf 113262784528424) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115691421881) (lf 837769590141796392) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818524) (lf 7600977402648716738632) (lf 193520556818524) (lf 193520556818524)) (node (lf 16980598971) (lf 140750106132540) (lf 16980598971) (lf 16980598971))) (node (node (lf 837764100167843978) (lf 1080963973643788342) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 954865387127341114) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 17181597856) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 1062946280492073002) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 114361558761528) (lf 1204363)) (node (lf 8707709976289488486564) (lf 1080966176089964602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181279307) (lf 1008918478260535372) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803301) (lf 134154580000884) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13758472331) (lf 3342667) (lf 1071971073275052094) (lf 13758472331)) (node (lf 135802102669479) (lf 86864505929758) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 1135039055815114798) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 855771899526365196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14564139145) (lf 3187075) (lf 14564139145) (lf 14564139145)) (node (lf 12953559227) (lf 9298059819944828796958) (lf 12953559227) (lf 12953559227)) (node (lf 1777865) (lf 9298077849736501100602) (lf 1777865) (lf 1777865)) (node (lf 16712130803) (lf 13960085524) (lf 16712130803) (lf 16712130803))) (node (node (lf 1351717) (lf 107215270019136) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1008911876090232872) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 9298276015816687157320) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 6567788577942053109796) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 114362364067908) (lf 9463472261)) (node (lf 132504104607917) (lf 1008911880586788928) (lf 132504104607917) (lf 132504104607917)) (node (lf 12249052438445024641036) (lf 864791188308672558) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846266603) (lf 936826796945555464) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794827) (lf 3424599) (lf 1153051262549065832) (lf 43432789794827)) (node (lf 66524816023593) (lf 918828892587393054) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327135043605) (lf 8855301946572114755638) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 1062963870664851468) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671579283) (lf 837756396002107422) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244527) (lf 9150593953745941037086) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 7527172407557188288576) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 140748629737510) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811120685952352403462) (lf 116561319460910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 1117015860944044072) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 9150666037728258162766) (lf 7047258181) (lf 7047258181)) (node (lf 140754267521214) (lf 1153025969217847332) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 7010609522600271380530) (lf 13355786375)) (node (lf 16308986035) (lf 1135017070347386952) (lf 16308986035) (lf 16308986035)) (node (lf 130306960629901) (lf 1116994970222805038) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 828759097586679816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 18253725704) (lf 3342691) (lf 18253725704) (lf 18253725704)) (node (lf 34638710399027) (lf 7084369466302363254814) (lf 34638710399027) (lf 34638710399027)) (node (lf 974931) (lf 9150512902146787754038) (lf 974931) (lf 974931)) (node (lf 8892402629997261095088) (lf 1153012773601722382) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960965571011592206) (lf 1134996726899245086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325111) (lf 138550008840232) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 9150512907644345892928) (lf 14832804045) (lf 14832804045)) (node (lf 9187586568371679461560) (lf 134152231059572) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57728185999369) (lf 864791188510081078) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165191) (lf 900819992575541302) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 140751649472524) (lf 16443547813) (lf 16443547813)) (node (lf 141304224555201) (lf 936849888703348774) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2885804043) (lf 3522881) (lf 1153051259327840312) (lf 2885804043)) (node (lf 134153036513444) (lf 1080980471888609364) (lf 134153036513444) (lf 134153036513444)) (node (lf 131405666967695) (lf 954875276826345518) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167116) (lf 1153024867827154952) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10256632915856606773254) (lf 3457393) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 9150422816960100646942) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108004269683425430) (lf 8265006138411358617658) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16980549875) (lf 1071971070053826574) (lf 16980549875) (lf 16980549875))) (node (node (lf 12953329823) (lf 123151745310760) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 1008906378532012072) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441441) (lf 9150503904843137646664) (lf 141302345441441) (lf 141302345441441)) (node (lf 16846315707) (lf 1062953976402378814) (lf 16846315707) (lf 16846315707))) (node (node (lf 1053944578863022218) (lf 1116999922186387510) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035269) (lf 1135009372222488634) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 116010289250342) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 1153024870108856362) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155659) (lf 3326221) (lf 1071971071932874794) (lf 155659)) (node (lf 95119232770189) (lf 900822190994817082) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 1008911881190768704) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 116010423550002) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403045515) (lf 3260741) (lf 1153029269363392572) (lf 10403045515)) (node (lf 34638441930791) (lf 1080987066810892384) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071971074416656526) (lf 1080977167783411758) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9298240007367613317292) (lf 1062963870396416008) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546515) (lf 3195253) (lf 10671546515) (lf 10671546515)) (node (lf 9224218816401005428890) (lf 7822284265248361283614) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 7600959380553625829434) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 11812470804) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15101075617) (lf 138549404860456) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695665) (lf 900822184887795752) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430625952) (lf 9150512912042392404040) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 68727329235005) (lf 140750643003460) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3473695) (lf 882808892869345340) (lf 1089541)) (node (lf 25841409253391) (lf 1116999922454822970) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772278987) (lf 1135020367338766414) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465828) (lf 1062965523153518652) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13758734477) (lf 3408207) (lf 1062963874422947908) (lf 13758734477)) (node (lf 105015642742935) (lf 918821190502776862) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080987069898670284) (lf 7600896327959819272246) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 1153012773467504652) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320429704) (lf 3441021) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581245) (lf 9150503881753393463326) (lf 1581245) (lf 1581245)) (node (lf 680011) (lf 9298086856935755857978) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 140750105313300) (lf 16577880247) (lf 16577880247))) (node (node (lf 1315106069256880132) (lf 123158389948512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336097181701) (lf 1008916274136809512) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892547) (lf 8855446073854818779212) (lf 1892547) (lf 1892547)) (node (lf 17249034487) (lf 855780697230000164) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 127557308907624) (lf 13221798021)) (node (lf 16107700401) (lf 1116999922857476160) (lf 16107700401) (lf 16107700401)) (node (lf 114912724082829) (lf 1008906378532012078) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 114359947821064) (lf 16040943787) (lf 16040943787))) (node (node (lf 86871016292486) (lf 3318163) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953526455) (lf 819741997224280094) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206597) (lf 8265042165009354391606) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 747685508603494414) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805797005) (lf 878307491057238046) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148527) (lf 11543101480) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 9150485886046581620800) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 114360619106346) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1035927981061849222) (lf 136347495284771) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 105564659515438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 9150666041026793046100) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 828759099599945766) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 1153049059901898802) (lf 13356032135)) (node (lf 16443187379) (lf 1008918479804039244) (lf 16443187379) (lf 16443187379)) (node (lf 8707854107422429315212) (lf 954868679756480558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 1044931879700856840) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422740499) (lf 3178861) (lf 3422740499) (lf 3422740499)) (node (lf 33539064422427) (lf 8264961087021922041886) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038938879508502) (lf 9298113876334496874550) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 1062946278613024782) (lf 16577880243) (lf 16577880243))) (node (node (lf 88521357615247) (lf 100066497314856) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356260921) (lf 112155286683688) (lf 35738356260921) (lf 35738356260921)) (node (lf 2072797) (lf 9298113881832055013440) (lf 2072797) (lf 2072797)) (node (lf 8389615723) (lf 846777895753318456) (lf 8389615723) (lf 8389615723))) (node (node (lf 10994736881380318601250) (lf 927841589735833654) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12101532535098123534404) (lf 1080963977670688822) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047274567) (lf 14161412116) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 1071971071664439334) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 882803395311206450) (lf 1204357)) (node (lf 97318390243469) (lf 918836583665786938) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 954873083708735560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 116011631509572) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3375433) (lf 140751448539196) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 1135030262339436640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573325) (lf 1080980466318344238) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897103) (lf 1153049057083326472) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12282159239) (lf 3375481) (lf 12282159239) (lf 12282159239)) (node (lf 173727132655674) (lf 9298023791147809767454) (lf 173727132655674) (lf 173727132655674)) (node (lf 14564368585) (lf 9150485882748046737466) (lf 14564368585) (lf 14564368585)) (node (lf 16980549845) (lf 17181179924) (lf 16980549845) (lf 16980549845))) (node (node (lf 319523) (lf 107214598930486) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 1080966172666970152) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942181) (lf 9150539933640156676168) (lf 942181) (lf 942181)) (node (lf 14020088513050138345532) (lf 134154378543220) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 1098981674983522364) (lf 4630585349)) (node (lf 61026049810447) (lf 900827140743299136) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 1080987067414872160) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449416) (lf 1062965523690389572) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5301723147) (lf 3375445) (lf 1153055658179723332) (lf 5301723147)) (node (lf 9076626847213796245654) (lf 1080950779504033822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942163) (lf 9150422830154240180278) (lf 942163) (lf 942163)) (node (lf 202317723713644) (lf 1098975075497836556) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 2080595979) (lf 3383707) (lf 2080595979) (lf 2080595979)) (node (lf 16980123837) (lf 9150512888952648220702) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 9298113878533520130106) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 96768030408740) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 102265520603182) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1117004865827602472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 9298239989218691383372) (lf 1925283) (lf 1925283)) (node (lf 17249001663) (lf 140749300858916) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 17181573296) (lf 2617319431)) (node (lf 11289920815357227327522) (lf 927851485340483656) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510062301381) (lf 864793387331960878) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 936838891573641224) (lf 1941613) (lf 1941613))) (node (node (lf 113260302033030) (lf 3473761) (lf 113260302033030) (lf 113260302033030)) (node (lf 136902151184567) (lf 918821190502826014) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098997070630109380) (lf 7822338321638029361206) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507057660081) (lf 855771899660582926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103364831690892) (lf 927848736225869854) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115691405495) (lf 109962706092072) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 8265060184905422045248) (lf 6241820749) (lf 6241820749)) (node (lf 141303956185305) (lf 103365905481788) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 57727112241189) (lf 138551552344110) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 116559775957038) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9298240000213807661152) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 114361021808678) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740205152082650513412) (lf 3309885) (lf 1153024871048380472) (lf 9740205152082650513412)) (node (lf 12685090981) (lf 1135019269370642508) (lf 12685090981) (lf 12685090981)) (node (lf 12322848423038629232654) (lf 1135012667535654958) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091597) (lf 936846588155150344) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1243039678052057092) (lf 3309933) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 7084387480700872769566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777815) (lf 9150666024534118629430) (lf 1777815) (lf 1777815)) (node (lf 13724936103172250681444) (lf 1153022669206519822) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 105014032031887) (lf 105564055535656) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926223028284) (lf 131948911902760) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 9150666030031676768320) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 140749837697080) (lf 2072827) (lf 2072827))) (node (node (lf 102815948431499) (lf 1008913531129298998) (lf 102815948431499) (lf 102815948431499)) (node (lf 12101532535098123517960) (lf 900822191598796858) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040927463) (lf 116011228725310) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 882802295396925482) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 140749435174962) (lf 1204359)) (node (lf 130304007577741) (lf 954870335869190202) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443753096) (lf 1135017068803883080) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 129754184122451) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5167489029) (lf 3539273) (lf 1153055657642852412) (lf 5167489029)) (node (lf 101717107957927) (lf 1135039060579942512) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353743) (lf 1117015860944044078) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194347) (lf 96766418649100) (lf 16175194347) (lf 16175194347))) (node (node (lf 12416458889) (lf 3473785) (lf 12416458889) (lf 12416458889)) (node (lf 173731159212093) (lf 8265042151815214858270) (lf 173731159212093) (lf 173731159212093)) (node (lf 16711950553) (lf 8265060181606887161914) (lf 16711950553) (lf 16711950553)) (node (lf 8121147507) (lf 97868346441748) (lf 8121147507) (lf 8121147507))) (node (node (lf 1368227) (lf 105564659515427) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 918839882200645672) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 9298167929425630068808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 140753461575790) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 1044939578966605886) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 927848738507571264) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132458639373) (lf 1135039059036438640) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742763) (lf 1099008065611399276) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301854223) (lf 3539285) (lf 140753327751276) (lf 5301854223)) (node (lf 35737953558569) (lf 819749700785061918) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 7600923349557583544374) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 1153024868095590412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269907) (lf 107212987285534) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 9150539910550412492830) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 9150666026733141884986) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466033208) (lf 96768164626470) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88859811120685952419553314) (lf 109964249595950) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840344261) (lf 1080980466318344232) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 9298113889528636407886) (lf 1876069) (lf 1876069)) (node (lf 16577847487) (lf 936852087592419364) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 9597689991) (lf 3309875) (lf 140753327489132) (lf 9597689991)) (node (lf 12282388627) (lf 1080973874818842696) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 954865381221548078) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788193594314408036) (lf 936839991085285384) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 149534520999944) (lf 3162467) (lf 149534520999944) (lf 149534520999944)) (node (lf 2039993) (lf 1116979577059917854) (lf 2039993) (lf 2039993)) (node (lf 974937) (lf 9298077847537477845046) (lf 974937) (lf 974937)) (node (lf 141303419117745) (lf 1153011674090078222) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120958896783500) (lf 1080953531370700830) (lf 120958896783500) (lf 120958896783500)) (node (lf 12953575607) (lf 123156845821992) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 7822347334334842257472) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302812360920) (lf 127555161292904) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31338833158153) (lf 878304194132918326) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 138550008840238) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 116012436488200) (lf 15906676933) (lf 15906676933)) (node (lf 141304224751857) (lf 140749300875302) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1138699) (lf 3440961) (lf 1098992670636671032) (lf 1138699)) (node (lf 103366442500260) (lf 1117005970372755534) (lf 103366442500260) (lf 103366442500260)) (node (lf 114912858300559) (lf 1117002666804314158) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590573) (lf 8560117987306438590472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563219) (lf 3375473) (lf 2080563219) (lf 2080563219)) (node (lf 138001528610995) (lf 7822257243650597011486) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023623) (lf 7527136375461634375738) (lf 2023623) (lf 2023623)) (node (lf 139104933028083) (lf 936856484162600974) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 855771900802187406) (lf 116561319460904) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115691421873) (lf 864791188308672552) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818520) (lf 7822338331533634011208) (lf 193520556818520) (lf 193520556818520)) (node (lf 2056435) (lf 882809991307231294) (lf 2056435) (lf 2056435))) (node (node (lf 1053944578930204834) (lf 1080971125167358006) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455614601) (lf 1008908582655885370) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 17181179999) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 8560090984400371990570) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335435) (lf 3277079) (lf 1044936280431722552) (lf 1335435)) (node (lf 8707709976289488486540) (lf 1080971125435793466) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291179273090748661770) (lf 1117004869317623884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 17181597872) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835723) (lf 3375437) (lf 140751448555582) (lf 112711552835723)) (node (lf 105015642841255) (lf 819741997224230942) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 1135043453861691438) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 114359947853836) (lf 16175194319) (lf 16175194319))) (node (node (lf 101165808402568) (lf 3219847) (lf 101165808402568) (lf 101165808402568)) (node (lf 1548475) (lf 7600977379558972555294) (lf 1548475) (lf 1548475)) (node (lf 2040025) (lf 7822347331036307374138) (lf 2040025) (lf 2040025)) (node (lf 2040055) (lf 127555160834068) (lf 2040055) (lf 2040055))) (node (node (lf 1315073083908046852) (lf 112161730093132) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1630403) (lf 1080969471201902632) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 8855365009061525962828) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345000124) (lf 6936723459416915230756) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 1044942877501489220) (lf 11074084997)) (node (lf 12886352044) (lf 1008913531800387648) (lf 12886352044) (lf 12886352044)) (node (lf 12249124496039062568972) (lf 900819985864507438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726091) (lf 96766150213640) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789794823) (lf 3490135) (lf 1153052362060709992) (lf 43432789794823)) (node (lf 1405158271937331240) (lf 954857689606422558) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 102762974726248130400632900) (lf 9150449851752004452406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 1153049057351761932) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671579275) (lf 837759151492251678) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 9298167906335885885470) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 7600959383852160712768) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 96768433061930) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875298439) (lf 123156241842222) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907571875973) (lf 1135030259721961512) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 9298276019115222040654) (lf 7047258149) (lf 7047258149)) (node (lf 140753999085758) (lf 936856485638996004) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10134610055) (lf 3211577) (lf 1153024870645727282) (lf 10134610055)) (node (lf 16308920467) (lf 927853686511222860) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 1135009369000722478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 846773496096194568) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 18253709320) (lf 3178857) (lf 18253709320) (lf 18253709320)) (node (lf 34638710399019) (lf 7379517371482252951582) (lf 34638710399019) (lf 34638710399019)) (node (lf 679959) (lf 9298086854736732602422) (lf 679959) (lf 679959)) (node (lf 9445818464107209818288) (lf 855780695753605134) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 100059182383144) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 9298086860234290741312) (lf 16980353237) (lf 16980353237)) (node (lf 9445854497302006923448) (lf 17181311136) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10920940896786378440712) (lf 878307492667850806) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486430125394151096454) (lf 918834391085056054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 116010289053710) (lf 15369543845) (lf 15369543845)) (node (lf 141303956250849) (lf 7010609516003201613862) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 1153052358839484472) (lf 9597722763)) (node (lf 134153036562596) (lf 1117009266760155220) (lf 134153036562596) (lf 134153036562596)) (node (lf 113813078204559) (lf 1008918473160097838) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167084) (lf 936853185225015304) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237139) (lf 3482023) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 9297996769550045495326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777753) (lf 8855301948771138011194) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 140751448162318) (lf 16443662549) (lf 16443662549))) (node (node (lf 15100813471) (lf 123158389325864) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744817) (lf 1080963973643681832) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345375905) (lf 9298077857433082495048) (lf 141302345375905) (lf 141302345375905)) (node (lf 16846250171) (lf 1071961175657136190) (lf 16846250171) (lf 16846250171))) (node (node (lf 97318390292645) (lf 1135007172595253302) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 900825490133680192) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 96768164093990) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 936853187506716714) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 140751448391722) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 900827140340645946) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 1080969475228827712) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 116010826203192) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3293509) (lf 1044949475376562236) (lf 11476787339)) (node (lf 34638307680295) (lf 1080987068958376032) (lf 34638307680295) (lf 34638307680295)) (node (lf 1071971074416623758) (lf 1117005965339246638) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1957999) (lf 1071971069651173384) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 3228021) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 8265006123018195828766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967257) (lf 7822320309438543102010) (lf 8120967257) (lf 8120967257)) (node (lf 16712114405) (lf 101165807632404) (lf 16712114405) (lf 16712114405))) (node (node (lf 15101075617) (lf 138551552344104) (lf 15101075617) (lf 15101075617)) (node (lf 141300197630113) (lf 918836583665713192) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214162190496) (lf 9298086864632337252424) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 14020088513050675347548) (lf 127557308776552) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 872488965) (lf 3490079) (lf 114361827196988) (lf 872488965)) (node (lf 61026049810471) (lf 1135009371618508858) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893197963) (lf 1008922876307046484) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 140751649865788) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891447050372) (lf 3457359) (lf 140751448604740) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 927828389891735582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1080987069898670280) (lf 7822257256844736544822) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 855780695619387404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118759605141640) (lf 3473789) (lf 118759605141640) (lf 118759605141640)) (node (lf 16980123837) (lf 9298077834343338311710) (lf 16980123837) (lf 16980123837)) (node (lf 1007691) (lf 8265096210403906191418) (lf 1007691) (lf 1007691)) (node (lf 2023655) (lf 114362363183124) (lf 2023655) (lf 2023655))) (node (node (lf 11611185285) (lf 136352529481848) (lf 11611185285) (lf 11611185285)) (node (lf 46734143692805) (lf 1080973869248479272) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892515) (lf 9150593979034708475980) (lf 1892515) (lf 1892515)) (node (lf 17249034479) (lf 114361021792292) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 882795696314450053) (lf 3309867) (lf 129756332163180) (lf 882795696314450053)) (node (lf 131954281685164) (lf 1135012670153392192) (lf 131954281685164) (lf 131954281685164)) (node (lf 130305886871749) (lf 1080963973643681838) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 140748226887688) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394254614662) (lf 3375457) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515703) (lf 837756396002197534) (lf 1515703) (lf 1515703)) (node (lf 9003002018649834406084) (lf 8855337975369133785142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 96767761825806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684894349) (lf 900809546275553310) (lf 12684894349) (lf 12684894349)) (node (lf 34638576148511) (lf 100067101294632) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 9298059838636526469184) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283609) (lf 140748898172970) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1035927981061849222) (lf 136347495456814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 109962706092078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 9298239993616737894484) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 846773498109460518) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7305658333200028598407) (lf 3195197) (lf 7010609525898806263864) (lf 7305658333200028598407)) (node (lf 12685041829) (lf 1080976073842098252) (lf 12685041829) (lf 12685041829)) (node (lf 8707854109071898083468) (lf 1008911876090232878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 1062946278210371592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 3195245) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232299) (lf 8855256897381701435422) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777875) (lf 8855446061760190873654) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1098975075632054286) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88521357582479) (lf 107214597963816) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047702584) (lf 113254932529192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 8855446067257749012544) (lf 794719) (lf 794719)) (node (lf 8389615675) (lf 855785095008075832) (lf 8389615675) (lf 8389615675))) (node (node (lf 10994736874783047434250) (lf 927848737836482614) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12101460469257547055112) (lf 1116992774689718326) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274535) (lf 129756532932628) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1153049059096592422) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 114361156108338) (lf 1335429)) (node (lf 130304007577765) (lf 918841538850160698) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 1008916279237279816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 13960085587) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 1153049060572987452) (lf 7453250302387237781643)) (node (lf 93696104703966975552176150) (lf 1135030264486920288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178595533) (lf 1117009263874179118) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856700463) (lf 1153051256106614792) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10805764233) (lf 3408249) (lf 10805764233) (lf 10805764233)) (node (lf 1423205656265465914) (lf 7527172388865490616350) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711885013) (lf 9298059835337991585850) (lf 16711885013) (lf 16711885013)) (node (lf 16443547861) (lf 882795691481792532) (lf 16443547861) (lf 16443547861))) (node (node (lf 352291) (lf 102266124582947) (lf 352291) (lf 352291)) (node (lf 9445602264933595480224) (lf 1116994970222805032) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 876647) (lf 9298113886230101524552) (lf 876647) (lf 876647)) (node (lf 14020088509751603462204) (lf 17181573280) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 140750106263612) (lf 1409392645)) (node (lf 61027123585063) (lf 918839882200645667) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551710789) (lf 1117015864433901664) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 140751649931332) (lf 1925227) (lf 1925227))) (node (node (lf 2080497671) (lf 3391829) (lf 1062977069367787624) (lf 2080497671)) (node (lf 9076653869361651826838) (lf 1116979577059868702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679955) (lf 9297996782744185028662) (lf 679955) (lf 679955)) (node (lf 202317723713640) (lf 140749300662284) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 3959676955) (lf 100066497421366) (lf 3959676955) (lf 3959676955)) (node (lf 1548461) (lf 9298086841542593069086) (lf 1548461) (lf 1548461)) (node (lf 1810643) (lf 8855446063959214129210) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 855774099891798052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 30239724216359) (lf 107214866432046) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 1008919572671741992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 9298276018015710412876) (lf 1990851) (lf 1990851)) (node (lf 17248936127) (lf 6936804524210208047140) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2617368583) (lf 3522863) (lf 1062977067220303976) (lf 2617368583)) (node (lf 11289920813158002606098) (lf 954873085252239432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 130306155323589) (lf 900822184887795758) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930667) (lf 1153011673687425032) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927828394254614662) (lf 3490145) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16711622839) (lf 954849988058660894) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 8265060179407863906358) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419314385) (lf 114359947870222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120957017735308) (lf 954870333990141982) (lf 120957017735308) (lf 120957017735308)) (node (lf 106115691405471) (lf 112161729380392) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369941) (lf 8855355995265201438784) (lf 8389369941) (lf 8389369941)) (node (lf 141303956185273) (lf 104465417109566) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338833174537) (lf 837769590141796387) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 123156845821998) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 9298276029010826690656) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 1044931881714122790) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13490004103) (lf 3350935) (lf 1153025970560024632) (lf 13490004103)) (node (lf 16443220153) (lf 954876383787122766) (lf 16443220153) (lf 16443220153)) (node (lf 12322920488879339945998) (lf 927851479636181038) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091565) (lf 8560090965708674318344) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1243039678052057092) (lf 3342701) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105016045559987) (lf 7379535385880762466334) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728711) (lf 9298239977124063477814) (lf 1728711) (lf 1728711)) (node (lf 13724918087124272316500) (lf 1153024868229808142) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 105014031999119) (lf 107215269134376) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028280) (lf 136347495284776) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 9298239982621621616704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599027) (lf 855787294031331388) (lf 16980599027) (lf 16980599027))) (node (node (lf 129205167038635) (lf 1080963973643681827) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 918836590108311610) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 14161674400) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 114361021841450) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 846777896827060280) (lf 1335431)) (node (lf 130303739076749) (lf 1008908582051905594) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 927853684967718988) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 129756533489772) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1207006482449645572) (lf 3244363) (lf 936856487383826494) (lf 1207006482449645572)) (node (lf 105015777091751) (lf 1135043458626453624) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 1135030259721961518) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 882782497342128140) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14563942537) (lf 3506553) (lf 14563942537) (lf 14563942537)) (node (lf 12953559227) (lf 8855337962174994251806) (lf 12953559227) (lf 12953559227)) (node (lf 1843417) (lf 8855355991966666555450) (lf 1843417) (lf 1843417)) (node (lf 8121147495) (lf 103365904662548) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400995) (lf 105564660326464) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 927847081589604392) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 9150666034429723279432) (lf 1892581) (lf 1892581)) (node (lf 141304224653501) (lf 140753864228980) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 1062953977476120638) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 954868685058244672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 1135043457082949752) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 140753327775852) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301985295) (lf 3359063) (lf 140753864622196) (lf 5301985295)) (node (lf 66524816023607) (lf 837764099294576670) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728659) (lf 7822284278442500816950) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 1153025967607234572) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269899) (lf 819744752982736926) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 9298113863140357341214) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 9298239979323086733370) (lf 1728715) (lf 1728715)) (node (lf 113643491687329514818043960) (lf 855775199403425830) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88859811084653856798556166) (lf 112163272884270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 1135023662652096552) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 9150593980134220103758) (lf 7315726437) (lf 7315726437)) (node (lf 140754267586798) (lf 8560136017098110894116) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 140753461706862) (lf 10134560903)) (node (lf 16308953267) (lf 1117002671837872200) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 1008908577555300398) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429734148749317144652) (lf 1153012773199069192) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 149534520999944) (lf 3228003) (lf 149534520999944) (lf 149534520999944)) (node (lf 16711688377) (lf 1134993975837835294) (lf 16711688377) (lf 16711688377)) (node (lf 729111) (lf 7822347328837284118582) (lf 729111) (lf 729111)) (node (lf 9445818464107210014928) (lf 792724803412082702) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120958896832652) (lf 1080971123556745246) (lf 120958896832652) (lf 120958896832652)) (node (lf 12953575583) (lf 131952938975272) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 8265069192104676802624) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812360888) (lf 129754184548460) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57728185999397) (lf 864791188308672547) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 837769597792239670) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 140751649439752) (lf 15906676901) (lf 15906676901)) (node (lf 141304224751841) (lf 8560090982201348735014) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1006739467) (lf 3473729) (lf 140751448506424) (lf 1006739467)) (node (lf 1098981675520901284) (lf 1135020368882270286) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 131405666967751) (lf 1135017065582231598) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307497500845) (lf 1153022668803866632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563207) (lf 3408241) (lf 2080563207) (lf 2080563207)) (node (lf 105015911211163) (lf 8264979101420431556638) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 7600923351756606799930) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 1044949472289554446) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 855771350710796430) (lf 123151745089571) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744829) (lf 918834384642424872) (lf 141300197744829) (lf 141300197744829)) (node (lf 123709890896033) (lf 8265060189303468556360) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056427) (lf 114361961283646) (lf 2056427) (lf 2056427))) (node (node (lf 1053936882281627786) (lf 1116992771199516707) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 1080966176693944378) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 116010289233956) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 1153019372550635562) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 1062950678941237304) (lf 1597579)) (node (lf 8707709974640019669132) (lf 1116994970222805027) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214411) (lf 1135019267827138636) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 116012436881464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11610988677) (lf 3391821) (lf 1153049060707205182) (lf 11610988677)) (node (lf 105015642841239) (lf 837756396002148382) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855446076609906966728) (lf 7084387493895012302902) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040943823) (lf 140748226920460) (lf 16040943823) (lf 16040943823))) (node (node (lf 118757994446984) (lf 3375485) (lf 118757994446984) (lf 118757994446984)) (node (lf 12685107373) (lf 7822338308443889827870) (lf 12685107373) (lf 12685107373)) (node (lf 761931) (lf 8265069188806141919290) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 129754184122388) (lf 16712130791) (lf 16712130791))) (node (node (lf 1315106069458231330) (lf 116559776604244) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663171) (lf 1116998268757737512) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 8265096220299510841420) (lf 1876131) (lf 1876131)) (node (lf 9445872513899808129212) (lf 1153012775078117412) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 1062957276011003972) (lf 13221568645)) (node (lf 131954281685164) (lf 1080969474624847936) (lf 131954281685164) (lf 131954281685164)) (node (lf 12249124504285601153036) (lf 918834384642424878) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726059) (lf 114358336258056) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 3359067) (lf 1153055660595642472) (lf 43433863667727)) (node (lf 11511308769138242404392) (lf 1008900885134966814) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 102762089264516544363790356) (lf 9298023804341949300790) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 1153051256375050252) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550660251) (lf 837756396606275614) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211759) (lf 9150666011339979096094) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 7822320312737077985344) (lf 1663131) (lf 1663131)) (node (lf 136905775554745) (lf 801734202898137130) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100066766635142) (lf 123158389325870) (lf 100066766635142) (lf 100066766635142)) (node (lf 125908377247941) (lf 1135043453861691432) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 8855446078252865290324) (lf 7852630117) (lf 7852630117)) (node (lf 137455464202430) (lf 1153049058962374692) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 936853188043587634) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 954875282128011340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117504253868195217548) (lf 900825483422728238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 855780695350951944) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 7527091324072197799966) (lf 33539064487979) (lf 33539064487979)) (node (lf 974919) (lf 8265096208204882935862) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 882802293517877262) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399822) (lf 11544059944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 102258474074152) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 8265096213702441074752) (lf 1810645) (lf 1810645)) (node (lf 9445854496202495295672) (lf 846774597218435122) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 32438747488267) (lf 918834384642424867) (lf 32438747488267) (lf 32438747488267)) (node (lf 1646665) (lf 927841590339813430) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 950363984509779982) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141303956119745) (lf 936852087726637094) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10403029131) (lf 3178821) (lf 936853188714676284) (lf 10403029131)) (node (lf 1499191) (lf 1117009268907638868) (lf 1499191) (lf 1499191)) (node (lf 131405532717199) (lf 1117004865827602478) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 1153025967338799112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302679) (lf 3506545) (lf 1302679) (lf 1302679)) (node (lf 9224227824150620029098) (lf 7379562407478526738462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 9150449853951027707962) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028069) (lf 1153049057485979662) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12953329823) (lf 131952334995496) (lf 12953329823) (lf 12953329823)) (node (lf 141300197728441) (lf 1116992771199516712) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214430691536) (lf 7822347338732888768584) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 2072701) (lf 1098982773421408318) (lf 2072701) (lf 2072701))) (node (node (lf 103915728511147) (lf 1135014320695902262) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107668906181) (lf 918839888643194944) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 116010289283114) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 1153025969620500522) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p41026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38fc10582bf22623a041258e890976064c140827f22a2175c0d58009037d0a0671f820b057e44c4740824b1d1212ec2e286f11ce60a041338e7906ca45442eb82fb062221a43f589070de61cb43978e830be61b1c31242819c7e3a2425d80371cda038c89e88510fca204c077424b9c7e082c3788e7304d609cc7368e7901c60b6c1408365049621443f288650619164e31f81f6857f0afc7448593103144f6071824a8b27082c2c9913d1cb20afc744914b04160afc74485db0326453e00581aaa297064c18481f30ef609ac09c8300a27b082c3788e730b2639f41b28e55057e3a242ed818d0326088c16e913d1c7201040d5513d80f20c340f1899da29a21922c9c2bf1d1239540c68e3f04161bc473985931d0a09cc73c899d1cb2452c0128041008a38e474080790b8210dc89e80971cda1ffc071828305be1f94428824aa2970afc74485db041645260c981aa933b0afc74485930bb63954105819303563a140c9800b008201140fb8e391d0211843228437133a3a1a40cc2731cf1164e745820b10310afe72a8e3f04161bc473981930dd20afc1428e7d0b263a0c2e8913103563a0402084bb22a21b1c55d45938416452473686f11ce60a1473e82671cf2164c3c18e851d1620661be87f28b274524736826704161bc4739872f0b7238fc0e885e70b26184c1ef87e70de6241c3f588691032183a482c39b008a17741e3481984161bc473982851cfa238440c8e8491c31a9c433ce8b0f5e3a1a3f3c4b909763a041cd80450bba0f222c9c20b0de239cc39785b9229239b471f88df0fce219c47389050de61bb425c84bb0b263a041cd80450bba0f2c21682671032196474248199cf20c541b18e8b0fe71b2c12142bf857e39523f7c2671cf10afe10586f11ce644c474085c522963a0c3978e7303a2179c12086a50c1e23843f7885f057e0d8c11e46858fe6206217dce390bae0c2474085c50416064c3bf8e8b0d960bec3428e59085a01e489e514b9c7e082c8988e81097617148a48e6d0dd2064c2e881ab001601041338e3922963a2c8a882fb229e39643bf80790d0a10b489e51519c723a046ea8e8508c210dc60c855f099d453e10591311d0238fc25d85d1229239b40c982670356010471c914b1d16002c2e2818d05f6396403c913d085a19fc2d0862f0c721894743872d044e1bcc0f38903229b246c42042fb8c7e19f40fc879505f605528a5ce791c723a0437486c70da23a142308783086e307c60c855f0f4545260c68e3f04161bc473980e30dc20a0c12788510fca21fc48191311d020e542e2803709761bbc1d7872d0e5e0f7c7418e8b0da218aa8a3c27f0381451604081f688cf070c00981f688c3119c2988460a27f108c2315137a1f60552105d1371d0217741078e85041639e41068e3903fa39640d386351c7e44fc736826b1d1216fc74487831c7e00bc03c86351baa451432c809711da200e4628802a28b0e6c21683c70796450e28691418abe132a89fc02f073601e40c782df01c607a442087e50ffe204c04b80ef085a12e41e55137841a38e40fe8e5900f2083c7428635031e082c73c85c1086e00cc89e8e6d05be07a489b8840a27b00cc1ca826b1c7e3a2425d8097076244ee40091399216220a89bc7e5224d44d60b5814c8de3064c8988e810de2002c0128e3f04c609c41368e6d1d1239e40c880e30dc212ec07788130fca214412882d905be07cc72c513380f2025a378d1311d02064c0d5826304e209b42cc85b50bae38fc7368e891cf23a1407184bb03221b843c186f112061f94428825105b20b7c0fa8e58a263064c02285dd03552aee121837b1c8926765e4899d044e08c472c8e3b1576021c0f94abb8c8a3a1c5e48abb1caa08bc73e913106b62f72898c1af169d44be474912d921620ba55dc6450c922f2455d85a1133a305e02f81c295773a1c71d84850466305c73e80bf06ba2aea895c5c3006a0692894c649011a07e2893c7ff012d235e3f588d70b29449604391238c8a07da890c5530a161602340c6810b321a1288fc18f009e08940db511d900e0336496881e8197032c00980cca2372cfc05a8dbaa23301342f381b6a22f2d643058c12a22b0cbc0d3827ca22704dc888c08d0a85443e37185cd0e214436043863f03f515ee1b78911122621d22bcc57b0af2442e3db853d090144168828aa31632182458b5109922a224e47e8892a20f09840ab5105a20a2abc3038aaca20b182c3068b3e8c5b1b3c315c62d0b2e18aa881c6d504890ffe099817087e30ffc1f884faa203191435150ff85e2097c2d481fa8ef7191c0fb44158efa1dec2d9440f882a13a420746438c8619042a150fd8a36048a87dc135026e008a87cc51b024943de46490f5924622ba879c923119143c620c843aa1df109c24447a589f61e942a148a989f61ec42a147f98ff222a2876c3d3083e122c24150eb892243a61e98486a1cf0f4c2488482a1cb1de43dd50e38ee61e82870c41f08b9437e7288e5b03a2399286ec64503f50bfe28e8124824f07cc0fb81390c8e19242a1411d824e13b408e42fd85fe150417e50db8c6a195286cc6610ce616ca86bc6630cea16ca86ac13f02e5434e1a090caa1a3159c27f85470ae1433e0998172a19b15242b950cb81f20572864c549087501fe03f80830a85431e0c7822b05ba0792862c18b0341) (q (ReplayFast.packedGroup 6 0x3a141008e39035639340c585c300620694417890b10d207ac16c830c83d71b8c0e28e59033207ec00d81b504bd07168b68e73035639340e28e550392162c415891b0fca3a1c0f58e8a8fcb18dc8ac41eba2da39cc0e28e550f5e06ea0e2d16d1ce606ac7268e790332062c0f581d71d0617cc8b391511c7639f403d822905ba078c422890b105e45940e241eb8b1620ac416891b123a210442e9195033206ac726818b0fca070400a805f0b4617e412f8e3b1d0e0b6403d8637045a07aa8cbc637045a01ec0f35195a2da39cc13f829d057a0d9473e50c780be1f963f2858b1056246c4208199038606fc2fc829d218d459e2f98c168fcb45b47398199035639340eb87e50385210e02f8199053a06fa41cc15906c1162e0d58e4d0316459a2c4c04f044a062c2c581b70b12163c0cf91812315162e0c588371072246c48e882b1086067c2c5918a837706ac72681c9031639f41118285049a39e40dd891b1056459e8b3819c849b06ac726818b04260844742824d1c71464e044847d232303148c7c05d09f515e627484eb0af121ae479886aa31b0bcc0b68360a31701ec11281e6a2b3089c2f49158a2d31afc1be8244a2a3066414e81c08c8f18bc0d58e4d031607a416e8e7d053a45a20e2d16d1ce606ac726818b034a06742de81c91d06071472a43cb902e23cc41841b584fe080471c81ff035639340c582031d0a170c018916d1ce60694417890b100220ac48d8837033237540da800b003e01d40f8809704fa10b421b8e810bb20f2c1e385b30986178439583d5082613ec2f985ed053e3954743918b1cf906d613f82011c7207fc73c81ab1c9a062c1018e850b8600c40d2882b123620dc0cc81fb21ba191c74381b51cfa454472a82a30f7d45de03281c2a2a345b47398199035639340e485e922ed06d613f81ab1c9a45b4739818b053a39540e485e9036a06e4118804922a238ea87fc199053a097c87f85a30026071a8c5c18b039208bc0da5189810e07da8c3c5d3230b15943ce514f8406453a0ddc837108206ea8c1c00922a345440625181a29a20aa443c8c5110d45fe03a80791cb2080c2c9517d8dde20aa8bdc18b034945e6417890b10d20c4a22dc44b08b6150a126c63500f209348a681e6a2ef06ac726818b106e21040da81bb045e396486e8e86a2eb11242a151738bce184a8b8c08103e506ee11182dd03ca078c2c780030375115e22b854286f30de412251618d4e45828b6ce631c7e098473c82651d1206ac726818b0b8e00d40d2882f121623a474591710d4a1afc365916ca2e3398c7458385048945be1eb8022a2db3a1c742878322c145ae1ca84bb075d45a60cc85a10b52071c00a825ea18f3a1c73e8637218d459e0d58e4d22cb00d471f51618c6219523f5c82f121621a4186458d8d4a19ea126c07903563934018818b105609340f3858b0349093641581ab1c9a00c473e818b108a1fac42991611caa06940ce858d0b86171c0e48e851d12398c73982131cf20b741328e6d050e09328b1c50d09f5458641581ab1c9a00c473e91611d06458c0e28e6c85431acc31341c58be606540d58e4d031637540d285b50b86171c2e48e851d123a04371839b0b66197c31286270e7a0fc415080630389458e41581ab1c9a00c40c582e9034a163412880e31c7d458641581ab1c9a457e018915d831616f40d2475f80ca07123abc75709d61d7a8adc1430282008a8acc18f106e21040db800303cd455e496890ca2ab2114188911e8fc71f8c00351538bae19f28a8c16b1c89453e74287830625452e3238542a28f242c474513d828e3912484c39b08b20f2a1d8c3950b8a12ec1d84851923621423cdc79b0a661e8a481c5f3038a189403180650e9a1d0427d48ef87360f2a46dc7750dcd20ee442881991e624223fbc99d061d1fbe0df81c1002616840fd47e783821f962f98e82835706ac73146f18fee23ba377c91b106d119e216809686231fac41d42bf850218d442485950fee236a140c63503c9099e33d824b8c7618f42a141bd8b66008c0de85b300461cac08682ae841720e448e8842835738fc10586f11ce6064c15f91311d020c4417d8e59049639f413381ab0012070c0df85f304fe0a747418e6d0b76038c14082df1cf209cc74484bb0e5e1b8440c824e8503082c15f82fb1cb2092c73e819304ce06ac00481c30bf23a1c31b81bf053a39b40208e3900f209fc1888e3f227a214c3f5884503d1092e15f83110502092a133ce3f0bb63a2410582bf2262174420787e70de239cc741872f0b6a165c17d8e5906223a0401b8395032607040e1804900be38ec03d846704ce39f414e8e6d01c61b8400386ef0fca1f8a233c27f1c7e176c744820b057e44c42e8840f0fce1bc47398e830e5e16d4188824b1cfa0a7448142fb83260bec0d585970b32119a188c20b0326063c0c88e591cda0bec0d585970b32070412981f485f7002400581c30b4207da140c20b03260b641338e5903ea07cc2cc914e84cf0b7417482668497082c15f81930496002c00981ab0b2e070a133c7ef1cd9092e71f820b22623a041258e89097617143788e7303260a0402081ab0ba2175c7418e850e5e0bec1888e7904ce240e73686e1227a206637788510fcb246c48143119c7e12ec2e28e7306ca1e0c37989070fd621a418842fb8b2e0afc0c991468503) (ReplayFast.packedGroup 6 0x20de184854b15321ba45a5883710822d1c081872110be248c490878b0ece2d24155c35b04a60aaa433c4b10e0a190c2d9485f969620dc2b5851d119243442b88b530a0a12c45a681230b160fcc27d48418a9615ac374870916a6434446388c9125a248c40f892121a614ac3c54837861215ac28e82b3059e2d1c1a0836b10e221cc43c892d1246234440f8921119e434c86885230a5604bc5a98b490962157c19084cb16b61ba43c5482f8dea1bfc2d947f391a2209a3f5c5570fae160a3f3c06901b51f9646788d1122d1e5e1b5875f903e24b4438464782061ca4155460f847e3d722fdc343168910a60a184290a85068601c81a08b1714342af84c88b13156c1d984c88897020489143758bfa17ec27d42f58ef20bce39487b885df06542fe875e853f16b42d08059038509362e5862483ff173431241c58b9e0fc431441bb8b9619fa0d2c18b05d20a020d1ce63035639340ff8e39006209340e281a50316068c16c82f11cb2067403c882b123621040f486350c6e3a1417a8e86834709342c5882b123620dc0dd8e5903463a2a0ddc24d038a06940cc81ab1c9a062c0f981f50036021c2d4864504be43fc71d8e8704fe3954118804f0365068e0e2837d049a068c2c5882b123621040ff81ab1c9a062c0dd86bf1d0e18dc8ac91971caa38ec14e918d226a0d820ddc1c506fa0a7a0d1c1c506ea06ac726818b1c7e3a2c0d18e85225620b448e88df03760a7a161c08b0a8506ee12686d11d0606ec16141a3835639340ff8e39006209340d2819922fe1b2c3cb81a30d0220bc216890b1002025a0ffc199034a07fc8b88e5905de44f473c42ef85de3a14126858b1056246c179844b1d0e18dc8ac90c71ca9112e0e281a505eb1adc55d42f385de3a1412681ff0b1620ac48d8841038a06940cc81ab1c9a062c71d807b0b12395414e8647232e3a1c2fc86b7038e1a8c00a806504be120c2cd844b0cfd0bbe126858b1056246c42081c5033206ac726818b0c6a0bbc009807500fa1f940f342ef834a0bcc0e282ef05e618d4126858b1056246c42081c5034a06640d58e4d031601ec2c481e71caa08b414e8e870bf2071c00480a685e718d40d58e4d0b8609342c5882f121623a40e281a505e507fe12681c5034a06ac726818b05b20bc472c858b105620bc48d890b108223a40ff8e850b8618d40f4807500f638ec30782f3885a195c3528aba83ff07141788e590356393416c824d0b1620ac48d884105e60bd40d2818b1baa116c0ff81e300ea01ec177c60f1c7509360e2916d1ce606ac72681c903ae39541268e8283ff37540e282f505e6116c1788e5905de06940cc81ff002601f43f2ce3b045a08947438e550bf20a740e341ff8c1e38ec11681ff0c723a1a307d183014d07fe1168e870d6e1a0433f87af230d07160ff81c488cf146427d41c5834a39f40e2916d1ce6119c5a58b47056e0d045ac8a9901fe14740914467a2da39cc0cc81ab1c9a07240eb87e71ca9071612981c4858706ac72685bd0d4a1afc30785e31d0d0a7e0d28242842718fc0fa41a3835639340c582691d1238fc2e38035034507160e281ff9c8a0e1c74541c5838a39e473e916d1ce60d940d2819917d60b7472c81ab1c9a2d2c0e481f51caa16840ff41c5834a07147428e8b07021fca108c51d03d71c743ad41c59cfa06ac726818b0b860714741821103d6217c4798831033d08460d58e4d034a45b473981990316072472a85f322ce38ec0ff8e590c6a01ec11481e7108a242c417912b1c7d07fe0f98013038507ae73e81c51d0639f40d2916d1ce606640ff827f050a07ac72a41ff857a0d8c74586d1048507168b68e73035639340eb85c3034a062c0cf882d123a21740dd82c305820cfc19c8bc2837745b4739872f04d23a220d2d16d1ce606ac726818b034a07fc10982111cb23a1471c85c30c6a00c403c81bb1d06075c0d0882b105a246c48e884110ba079c0f481c51cfa0d1419d82bc838b06941088e39035639340c582131d0a00c42e1916d1ce606ec74181d7034220b448e88df04d23a2439788e10c1e178c43341bb838a06940ff8e59042238e403c81ab1c9a00c41098e850b8645b4739818b1baa06ec1778375049a39540e481a1105e242c400829f08ce3a0421b809688cf119c8b2424d83320a740f5c5f3038106ee0d281ff1cb245b473981991cfa06ec1268e5504521f920e2d16d09d606d627c8122834b06ac726818b1cf2071472c820304023a1471c85c300620694417890b11d221a40f58e870c6206d4744878322c21964741842d086e3a2c74087eb05b20c548b68e731baa0d8c1b28e7d0f5a459414fc0ff053e0d828b2c5cf07360fc41e1914f8a22048a3f5c1ab1c9a071472c82031d0a170c0c58e79040238e401881a5105e242c0da8e8910d2453a0dac6e3035639340c5916d1ce639e40e28e5904063a142e182011c7200c40d2883111e6205c0cc91650fd60d9473e82f10369459637181ab1c9a062c0e28e5904063a142e182011c7200c40d2883111e6205c0cc82d9036b38fc0da80eb01be097a3f5c1c51cb206ac726818b1cf2080c74285c3040238e401887eb03491f968b38e3a83d7071472c864522da39cc0d58e4d031639e41018e850b86080471c8031034a20bc48588691d161ebc73e836503d63a243c1831483d739e40e28e590406))) (q (ReplayFast.packedGroup 6 0x2d2c5a382cd16b20adc8fa8a99068215ac07c8507237e0dac184815090f721f443d51f5826603fc86783ff23ea156428b85830b021f3c5ab82470f5e1ea46f58f59168a150c347847516a147d61668b5916aa141c2b380ff219e0cdc5a38b4b056e47d45ad854b23ca15c45a49187919e0c2c8c351f5826647ce2b2833302a1475e1668b590dd21bac8eb48a791fa229a865cb49068e432a8f8c76d0f7147be386855d0f3947b6168811ca3d7107c24051e9864e0b441c851e581fe43523edc7db23c943561ae90d4a3cf1f148f2c5570b05478e28486070e71478604880d8a3bf0d348eec31b07110d4e0998352a3b712d42a151d98be6189a8ebd1b316a5475603f8022a3a7137c1f5456f8a0a15ba1a7c34f21a947462ae84ca8bf721c443c892d11a2207c46785fb02b908fe11f8f4a905321f44144859922621628e7c6532185473638f871b0b65472e2ac91b2a39315943b983210f391e5e3cb815ca30f461c1b551bf90e221e449688d1103e233c0ae85230ae1241e37688690fbf242c48342cd859a1c743ef8b4b0f9a46fc8e3c51d0eb1471620f91c38d3a12028e0c35702e615043dc51bd82f646f28dfc7df05a62d2a8dec357219d46868d0881ea3771ddc3ba85b291b712d446d4827904e461c1b651b98ef20d743df51b78962156c26551b5863a05528d9c4b1099546c607c90c6a35f21e43f9815ea357105c23244c78962131a8d3c56512c1456646888ce9cab15943cc496186661e723efc7df15320d8c38e82cd1caa1f043e487cb16b62d5c1238b550a96159c2b988cf11a221e447f915912c21efc34386af0d5a18043298b4f0a3a1d6c159837106120c2c3c18b491c36412c09f85630a8646762228154a30b04cc0bb49619caa1f045ad87cb16aa159c2a58573119e234443c877916920c2c4b0836ca2b30cdc1ae9158a2ef05e47ae4e558e3a45da42fc3d709f5186e30d885e854317b42e582a08fbf1c74166851d0fbe2d6c3b687c10f721d6419b82b3059e2d1c07c8e550f2e15ac8ce4e55861246123efc51d0ad61c741668e5516ae45dc3e58b550a9615cc46788d311a221f443c88ff1022469c184830b169204e48cd82d501b21d6c048860102aa1ac42b187dea34f1c74166836d06e20cdc19e82b316921d6c3bc86010f7e460e34386aea2ef147416686fe9cab147438e82cd0f921bfe16a87588bf7135c2b842cd859a17ec54c42cd82f20b322fdc6ff0eda2d6c2fd8b4b0ef22d2418587610a72147438e895f0ad60cf4097917710e224b440f8863218e432c17580f3168e092427d82cf1ca945de37f876d16b617ec5a5877922b32d24892c30b06d91bfe28e85fb16960b3437f87c10e921f2c5ad8b550ace152c0bc8a990ae6231c469892d10fa207c408919b01b601a409180f3020605841a08b469cab45dc15646ff8e3a1ee43db83370d0e1c245a991830a3a17ec5a582cd0e3a060c5aa90d1118e2324467892d1246234440f892110f223fc37f8b570d5e0dbc30082b30eb9258619d8b44906f1be438385b28dff159c2fd8b4b0e3a1ba44af89610f92183c5ad86ff0f721edc19b869d168a2d448d68b4906b60d745a38a9901f202fc0b046ff8ec21de43c5830b1691183e3e4871d0dea1bfc3b691aa8bf70604166d1590c1e395454c82cd0bf62d2a166ce551532183c19b88370f9a39341c68b49059a0d1c5a34e558c1e0cdc41b8e5516961f34726838d16920b345a383451689395672a8363106e3dcc3e4823f1e99395630783370e3a20dc4af8703224a2d6a307c60f153239545a586e90e061c245ad8b530a96434446489231242469c1ae8b49235b1d9c185878aa34f39545a5871d106e257c7b7912586162d243bc813f06061efc89281749cab20dc3e6835705a60e32307c70316b6152c3078b4b1c9a2d2409787cd0ace20dc38482d316a60e3427f8355168e395486551a38aca1e7a307d1a30c1e1d842958567106e1d9c5a481390e122d4c86888c7125a207c8658b4722db0d6c8b0c2530601183e8b6871d106e1ba44af896122c2469c094812f1692183c3bc8b5b21a2232437c8707124624843c381510ac62d3c3298b570f9246ae3db91a98d2a1a642d951a78ace4344463892d103e057486580f3168e0b248d2c51d0241468e5ad860f86c61c7441b895f12c21db43e085650f3e1edc31c882f0d32183a8d0c92d118d0d4e1a9810b02e5210628e8840a2ef0dd48bb519f830615640a8519d82c2466e0598b44a33343448cac36b231b233c8c3c8d110f1460e2a3916103062d520c2c515030945fe2b0866d0f3d45c646390d08fbf194c5a74185830a1f7a41bc83722db1c245a95165925a21c41b551618a9e151c5ad87eb16a920de41b86e91d0e45665aa913d8ab244d628a87cb0b0543fe2ac8582906f1ba441b8a9902fa3a1c5aa50f387a6104a743c54706120ccc18e8e869d0b248c4904837864a05640c18b55106e3a12863c56b067a04bc0ae4e89919243423efc5590fbe160a447c8af1246223a743cb5b16921d9c3c588e121a138ee28e82d71c753a163818b5a9d0312ac27f84c11ce743dc8684e55903e24b446385709c9b1de438e87cd06a21ee271fc8af124620823f5c5150fd538ee0bf8e3981fe04826eac5ed0f6d2aee3c5857111c343cc490485f8e3a18542d987770d2a1eda420c1030241) (q (ReplayFast.packedGroup 6 0x40c09147598eb21d7437c861a8dff1ba437f45718ace15c2467c507119d496615c87190e69495e2aa848d08b9233e467878aa4ab0b1c90852538eaa1e64300864d0d55494638986870f6d493e3818758a49b135c40f524b8ee21dbc2d952498a821e82448c9131121491e19d8ab290a7242c42952458fca1ce2921c721059e1d72920c51b09f52f163478bc4a35719348d5522f80d648ba91fc72906c148f615c87190e7148ee184864d0f3d48e60d78f34a46f183403583a307d948d62888b56a4670d7c179488d9146223225fc4ab097d48062b59200903f15ac1b7887110ea24b4489881f12220574918c4e30e7148be90a80db1122244c4054c118c121834608484d904a06bc05988fd109a08e247cc6b11222244c47c522d816a30025adc50f16b548ae15a836ea4531c743ac52278f820bd2912c5610aba2ffc1d18c02a44743b460047f1800e23143f851af86b646ba5abc70d16ad448e0cb9122a3af12c42ae91d6a443076c727521f81662f1290ec7130e3213ec0818bd8a4370f4c8e148b389ee047a43ec8d11165204643e8810914724b44514593832e164a90cc49908c12d6e2588b5aa42f135c26a82908b1312c42c452158c1a142403583cf07d5484e46991d190f60dc247dc8fd11f5185638f86150ea946be1298646a2c31c2c3d050df8f821c743dc4b5b8e0247425acc7e702452d5e25891d096ab3f3c0ed90de909f21f44274b53835e0a42490c49321d11e5e2b587968c8f0b1c32348cf8e6a0aa61548920847f08fc0c188ce969b15ac05991af06d92d2e742887296932d1c39a423f847e06044674b4582160b3609f8176847f0b345ac8b550a0e159c4678b4b047e052c1998b5b0a9615c4464892312422d145a491ad0dd21bac8fa8b52968b0c7411f4a99883e150a11fc2cd16b22d545a5823f16ae2d2454c8b5b06161d9c55d86e90dd645845a94a999696233c0bc8a99067a2d345a2516189620b1c288827d226213325abc23f16ae1de409c9160a28b105c2a14b57859a2d645aa8b4b047e0cdc1af835b15322d245a28b4d16b60c2c3b38abb0dd21bac5a98b518962157c8eb4b4d8aca04bc2b380b302be207c49688c721a22d4c258870d23ad257e2ed8274919f2d4419288cf16a208fc8a287d3058a0e32154c923121d0a9e15384f90551233e5a8823f16aa257c5a482cd16b2141c2b3921316b6152c2b883551192248c4908767059648445a986eb119e1e2c5ab83090fa20e32467cb51047e0b2c0818b55059a2d64283856724262d6c2a585711196244c44888cf11a2245c3758121023a146c0348b4d0c0e474e8e98730a4272d4411f9145241b1ca48f8514596a20d5411f495f96a208fc4af834d02720c6c12982fd241a0c040a9877d22894846081920f8a2204828f8c7c723e1483629985350601482625586eb098147e6185836a85eb0d6c17a4b5196a23a1c11f516d82160d7c8674e878a2e482a5a8cb55059a2d645a585070ace2d445ad854b0ae2232449189211d0e2d2490791ad0a2247e2743c139063a48225a8d16d15320b345ac8b4b0a0e159c743823f241a2d2419e812f241e13a4288851b16a62d3486888c7119624b4489881f11220ccc16390c702be482408e815709c202a429f813700d200ec05380b507d62d443038483091e2d5a907d20b047d483609c83212411482e08182c7024148267438150a2db08fc085916d219d48060ae875f8ebe0dba8cdc47b019545b61af823e9d0f2d2c11f82cd16b214cc29a85450ab2157c2b28b5516a62d6c86886eb1192248c49091ad16923a1c8b6514384a60b1c13c50cba1f6053a5a3d0f5121d08fe11f8325168d2aee2b385070a962aea5a3c23f03022d1a5a7c4b122852d1e5a38b550ab208fc28b87d30b052d1e5a78a990ad648045ad82cd16b2141c2a58571118e24b440f919b02a215ac5a381290272432a8cdcb4724022d6c5a78a99059a2d64283856b0a9615c4469887d1022233c46889170e3214d42af8b530dd61cd4159814d023a0244034919b01a92d3e11f817b169e0ddc5aa4b4f826608fc0bd8151059a2d64283856724022d6c2a58571119e234448b88c9124622bc11f817b168e1c642af856316a62d3c25586eb097a1cd41d182b3169a03fc28d8120a40f12ac1d184bc90af24b442b5205921e1cd21bbc559026603fc28b90cf0b060ddc0a852038abe0542900c23f030208fc19685650f8e1db47b9879d02a2257c09c8137026a2d240f98f4705be3d8c371825ea2af455c42b51ff827247ca45bc92d116e13928fbc7230e4e16ca11fc23f030647da8b2c34122ca46c28fbd1f716a947f68c6836ea28312c48a051f7847e2d2c5a3817915320d041668b59056e159c28380f9237e0dba8fac4b123af1444265423f968e2d2c8fa8a99068215ac1668b59056e47f45ad823f025204e48698b4922cb207c1859164847f0b348fe91f716aa145c2ac8583168e2d2c8fa8a9916b61f3c8eb8b59056e1c648ff87350a062d4c2588151099609bc11f51ff86820b345ac82b70af547f68fb8b5523f7145c8f351f7968e2d2c8fa8a99068203e42b582cd16b20adc38c8507237e0dac18491f716b6152c18585711692233c09c88d102a2245c2af873523f31bac5a951f7968e2d2c8fa8a99059a2d642b585070aca47dc09490d3103e24b44638574a3ef) (ReplayFast.packedGroup 6 0x31a37fc51b0dfe13e416a90fc920730142a384ff12064c563a4874525df4bbc87e4903a552265c16a851b03d643f430f8619047e091c0818101038e240c989c1cf1f994c4631c867ea61f1bac2a384ff0ae2232c44f811f023a13cc27b82b3243a1cd2986c2d502394c2e1d086e9098d2f165e28470a61312c42a184c9029e010c22492d2a60f2d242605305866e437a981c76d0f414c0602183c6a5ef226c74292f6a5ff030c1ff52fd80fa029a97dc4f902e54afe24992bea5f312742ac85130b014bde2a7914702a2158c0a68bff0122194c97ac43f25e7149c3c352f184de0542977c51909ee13e420888f30eb54bb68a38154a5c304e4190877325c14bae05a88f0a5d30d74973c7790f714b963dc87b7066e1a1c0b0846f25c7229c412485f80ba217a970c79f0f3a150c2e9863d0cfd46762b2919ca5bf43d444d8565097a1ba419987a102aa4b76326809108814b6e2718734a5b31c743ae52d7807e00ec23052d58e4a095c37352d380fe029a968c50b16ad488e05480b524454b3e2d992cd884a1a5c24048bf8c6216dc3088657117e237a965d0f509794b263bc8542a58f056c2958786911f168c388425587da223c25e4107820e0952959c09b25654b1604391229df71ebc77d52c38c9a1ab223fc64308fe10aa960c2b3055d4afe1e98482a57b14345ab52bb8d0e1efa95cc68f016e3bea95bc3330f414ad61d1929aa0eb1c7483a52af879a0f4c95748f38dd223ca959c42308bd4ac61e7846ca55f4a2460052ad807e0f12955c5d30eb54aa61218e62a54f174c33e48f3874212f2086c10d11e54a9628a87d70afd4a8e1998154a54323bc2ea85d90f414a7e06688c70ae14a7619087a0a537151c37590f7a1a243dc25e5299819a05823fcc7f911fd432e2ac90caa52f041401152958ca61ab2949c06907cd4a46300875a84ab0954074528f8bb20f1a946cb4709794a2e2ac8580a513106423652878a5211b2939c5bd2189499e09c832102a148de2a386eb0ae243dc260521b820a03a28dfc2e310dd462e0d181ab04ed44ae2e783c6a19b43343984f29980e302c5ff86810ca63ca288cc7e31025433626f83e49d0303344638574925b1a74491c76d0f6d11ae20c846a923b1fa4400491b87a6102a489c4831801244601f84c89217043447ec05b09f523ce083802290cf147493346f78dee219a3acc7c90eb123c62b49272857f063c15f48e78ace4332467c54b119d238e2b391be8bf7159c2fd4127832e049a46cc501246d186e3e4861a91ab151c740437783020dda468c493243506862e481a08fdf065c3f74213832e084a462c18d2315230e0e991188503063c14048c1831644aa0afc56b02bd06ce0c681b28aeb159c2ba424f8322093a128c19104a106de0c681b683cf063c0f341e3831e078a0f4c18f03d107960c781e4875b0e541d643af872a0eba0cfc18b033d11b62b4846c898312ac26044bd895612f22b9c5670ae5058e2b5816282b715ac0ad41618ad60582238c56908e111ae2b4846a88df15a4237419d8316067244bc8d1112d203e468880e8fd3242c3f44881923a220240ac91d102920b648e882c917f2474473480d91fa203241fc8fd107d139648984e4913f244c48848999246226244dc923113d21be496889a90c724b4431484b925a212a3fac86f0fe922f643788e2911321bc444441d918a10723fec8c50ff903ee47980fa902f23cc40b4595923616523f1c91b0fc522ee48d88f08b2b23542ca48b991b21652296c8c30a59226e45f852c9133230429644e59176139244bc8bd09c9222e45c84e4883b226420e481d912e10723fac89b08390f4644583d081f7207407d40078fea001a3f6c7ed000d1fa63f48006a50b179c0dcc18d037115be2b3856ea50703e40aec56b02b94a06099817924c303fc0b950d38ad6434a921c51d24853a1e0c18e8690830b3c420458b8962162a1d8c0370761465e0c79196a313065c8c44c17832a305a225c197089544360cb910c8ef7065c3bd50dd832e43721e1c39b07850f261cd83c88dcf12d437340e9896e03a20e3c195038d07ce0cb81f2838706540e141c1832a07020dfc195037d133e25884ce899312c426444cd89621332215c39f08550f161cd83c4878f0e6c1e343dd873a0f720fdc19703f507d60cb81f483f3065c0fc41f7832e07da736c1a31cd9097e0cc825e968b144c930435986b22d121a9c17b06a5437e3b690dea41b0d5490648db8e46236a8b3c19522cd44a60cb912885f707f417d527f804649f607e811ea4f700fc22f52798eee1dd434c861b106e1d5a90cc5190c4241d63e4875c9fb7024406e4fb18c9a0e84048843724322ffa70fc13306be042c0bb44cb8a1e157c25884ca9207387c83a890309763f6c83881cb22623ec293bc3d509f549d61d183e6a4e7056c294846ca4e31a043298f9289971c2426548af9192248c45784ab097a1ba43e48754a4df18843aa526d8aca1c0c199876d0f821e7230ac7d50aca1c0c19986150f3a1e8c925526b8b9a1c442d18624a28f0c2418e91470f1537563938dd4a3531bec8d4465b8cb647da3d1c6670e161e8a934c3d309f5499e090811d09f201a43ad860107d949961fb84faa4c712ec70d52618aaa125c2c051478ece2faa441d1471105497e49488a191a2228243ec87d125149762e88626a4b7)))) (q (q (ReplayFast.packedGroup 6 0x2f6490c8ab901fe443a90cc4ff0a8e15c446388a3019a1c7407c80b502c211bc3e483370d0e1ef28cec841047e146c8ce840b226223bc2cb81c71f61467628d84f7221f0b540904fb19f0e3ce40e68f3092270edc601826117fe302c03880690a36151c27f8179022a15c455c88c71192234c06688a31d0a204481e891318121bac94d83a1221e102c2498c01083202d423680d509c23ec4963510f9816300c60486eb0c3a45248a38275221e09f2130c997133601c403790fb0a36158c8ce814f02a2026c01180fd01d20984090519d82f22ae49118069178b151c27f85711333234c40880da92271c7490c46ff914e2332092c0ff02491856270846c876f300c37f8615076e2ffc28d811f01fe244c55c43b7932e266c24c851b023e13dc080840d076e2f1230ac6ff180605e455c861517fe244e27f85470ae2231c451903d1192226c06685650a36244c2498c01083202d423684e102b604a40978beb06421dcc0aa809121e210fc1d0864d08221b3c3cf491389fe151c2b888c7114640f406688c90a36265c4cd840d08260e842e7861724964b7c918853f015222be05a89128c2b1bfc28d8c03132e266c30a81791572488c24c866d0aca146c2a384ff132e266c2b888c71192228c87a88af081a104c1d083b50c2e12f492586e9256d22be2b2851b132e266c27b84f5079a13bc1e983d5180211b420b845d076a071492589988dff300c60586ff0a36151c27f930f181222bc2b846ff8a36151c27f817915721bfc5ff8571118e232c451889f115e3024375929b074240f42068411092618046008731016a106426f846ca07b0f4c91692ae915f232487a862105aa4bba37fc1791572488c24c851b0a8e13fc2b888c711960334451889f0dfe3024375929b074210341e9931d18011bfe28d86210826103c27a83a1115d12fe28d8c051806151c27f8997133612fc2b888c7019a1bfc2b2926717d640f408f807100de2f1281ec10301fe2f6455c8903868e04bc94146ff980a300c27f8c070a8e12fc37f8c090ae2232428d89971336302c375930f00e201bc87d92f68dff240c37f807100de3ca64cb899b178b43ec8f946ff980a240c5e2854709fe15c446380cd0dfd2f1655c80ff05aa43e2481cc05180e146c2a384ff181615c446488d3119a226c742881111f62f145ff865312063ca43c787870612149c3b3843f17d6024409c814c978b265c4cd8563261a01a4038806f21f63f6c0a74995820249fa25fcc05180e300c2a384ff02f215c455c88d3119a204447d84bf181226545e28bff233a129490e806907fa102411f82470c1240f406e921f886e1ac290ec3d3178a301460484ff0a8e15c446688fb1196227c46380cd1192487c5ff851b0eda48c41d084110c024aa4398873b243a0acc27990fca55318043b685652566301a918d2df0252056c07980f921fa0b1c5ec519d98062f146028c0909fe151c2b888d31022232c44f88c921ea226c46388a3233a487c3f3519d97fe1594601851b0a8e13fc954931b255e103420983a10b9e180425e88ef0dd2010c022833302aa09f429d82b3243a1ce25e2cc05180e13fc2a3857111a6204446388a3019a488c5e287e724612f162b2848b18021db45e284e102b605840948529025e0cdc2378beb0d0e0c843df919d09e2150a918cc05180e302427f85470ae2233447d88cb113e232487a88c71146033428d923118020f4c20f8413090218048c152318eda488c2b2851b132e266c4cc8601246210341d084bd25671ba419987a10c9a1ac2918c4f7079a43f447882b3246126662078413076e0f3427783d721f645142364995980a300c60384bf181213fc2a3857111a62044465889f11923a1446388a3019a05e428d8999132a302c3f086eb25360e849598bff0d02194c1d490b51c6e1e1c3c784a50ece1d8c3b283d3061a487443487310c06235a959cab924461f9c55c92230a364acc2458c01263a1044300873109c6137c478531d89ee0f3487e88f105664b6a959c56325663bf225fcc0509fe151c2b888c7019a05e455c86ff097d4c6e28d80a9016a034460083d30906103420b83a121911bfe90f86fea63311c423784e1262f14a40ad46ffa1be0cdc0af8161025e03e45f5922717b112fe6028c0709fe151c2b888cd11f62324742889b0a36302c25f8bff0d02194c4818f290f0e1e3c2938767061210fc5f580910e3a04e40aa852f0dfe043c27d824707ea411a37fcc05180e13fc2a38571119243d428d88cd11f6302c25f8bff0ca6240c79484bd07421bfc208931587a61292794c6e905aa07aa481c6010d611bfe6038c0b097e2ffc3298681180a13fc2a38571119243d47948903216912fe60284ff0a8e15c4469881102f22ae491187e7180a05e455c922309fe151c2b888c921ea146c37f8c0109160f4c98b840d074212fa37fcc0509fe151c2b888c921ea231c45180cd0a36265c4cd93150dfe12f41d0871d26324c6c87e875d01e6187c30c816123760cdc3dc531b8a360b3c3a58bd9082203e41e688f0a62b301427f85470ae2232487a931526331c746028c0709fe151c2b888cd11f6231c066851b132e266c16a81eb21fa180430f861901e646ec0b092bb8d5e0cdc95d5317980a05e455c92230ac613fc2a38571119243d428d89031dfa1bfc25e83a12567103495983d707a6) (q (ReplayFast.packedGroup 6 0x12761d190aa874f0e9c96f91fb04c10e9e24e8ab901fe0e9c96f82610a2e156409983ff023e053c01d92fc9117247c3c3449d9816300c1d38bff04c2127428187cb1811127696f82610a2e15642c0854d093a3004248849517fa301c1d1888b09be4bcc60486eb0c0e12f45a3873091174b7c13085170ab2160424e8c01092a301c3298e8717b203e42b5854d09564bcc9868c090a4e1bac38c87871d0a222a24ec4190ad6153425592df04c2145c2ac93090b024c341e78bfd093a301c32987cb18121bac8a3815102ae04e40488beb087e1d9c437889ca28f0c748a38beb123e4c3e3b3886ea61b09847438bd901f24b7c2ac856b0a9a12ac9798c090f9e1bac38c8c07116e194c44e891f087e451c0488156874f4b7c130851723ce0e9a44bc8ab1052057a1d3cc0318160e9c0508896a5e71f2c1304897a5be09845a28bfd0a2e15542c0848d18020f3c2b4849b180e14042558e8725e62f6455c80f90f96302437586070e321cc444b8916a61304a40978151063a2faa1d3cc0b0a9e098496f85170aaa16042468c01168a2ff42808157029e3a1c184831d025214fc0998bd917d62ae407c8767068e02d40b18821104643d474288910f1a0e9c32683a108c94bce07f83ff023e015403952df8306098230ac61502b54b2e96588208ccf20a448c426184c248d43334c058136053a457d1590ae1199e33382610a22157c4578c05023a04844889223820201ca602cc05115e2ff428282610abe14448d986e91816152c33384b126064bcc089807300b615c4465889f24464b7c60453038abe46cc264804304de055a457c2610abe14448d986e909923014605854b0cce265c4cd858907764c0c08e812100d201bc1fe83f301fe43ec9848ab92406053c3b083090f1622bc408892aa607098428885890abe13241dd8667132e266c979806f07fa0fcc08990fb029e029c041807d02e2120c55c8c0125ef02d476752f384c2157c28891b30cce265c4cd811f020243ec978466784c248d433352ed913e1cd2959c7790f7d199e3338c0aa38b4c040aa503d891e4712333cc050a964acc1308511047e157c26491b307421ba43338bfd0a0a15bc03588cb113e22448e983e707da30241e6860125e641d2333c2610abe14448d986e902f22ae4264823f180a152c4cb899b0b120eec5ff8573118e232446588d311463a1444f8811207a199c604850724b22f6408182c7024601a403783fd21f622bc97652f38abe14448d984b102224b7e39f84faa58f0f4c24052b3a56648d413052b3980a301c605854b04c214442af84c923660e8437486671812141c9598bff0b122ff42b7860711964ade44f889121994ace2a585711192226c74292af8ca64bcc21c52a992524a8e8ac85728ccf132c130465b8cce196a94ec41910dd499e27584f9023d48c602183c4a33b13e409047998a7e118a25fc3cf08d50af61e485d508c509861308bfd180a300c2a384ff057a12fc5ff83a30ae2232c44f8891233a3024933811d00d248741f644bfa462158425f866d057a09845fe8c051806151c27f85711192232c87a889f11224a7425e83a121c230041e787991812488c08e8069243a0faa3ccc9971336183c3cc529da462158425f866d057a1ba48f983332491499e163823f17b21f56306923c8f33158433687d50eda1e62912c563243343ec0a84e55879e4baa433c51d05aa48621d3c4bd10ce1bac60442bd897e09845fe8c051806151c27f90d11192232c87a889124623954604929d07420e9c1d1922517fe19b48708c01242a0f3c9338179180a151c86888c921ea13fc26088c7114603342558567157202d447884e30579499e3749266a53b300c60284ff0a8e09845fe90d1118e033446490f511962244918889b097a1ba495183ed07ca138494e8bff02f22ae42b292670c9a110421c80d1262d4a7694e84bea547300c60284ff0a8e09845fe84bf21a2232487a88cb112248c472a921d18114a76336856124cd49fe3b9929ca4cf0ccc9814e559caa49fc1d083a3244a2ffc33690e118020f3c93383eaa1c3123c870527f87da499e035823e9cab1f544cb899b0c02499c1d18bff0cda1db43078e54a4cf147425e86e90e3a1d52918cc05180613fc1308bfd21a2232c44f88911816467460486eb23a608fa916c6bd0f7d21761ad87be857b232c44f88c70e6a22dc07c80f5057a03ac40a885ca3a701ac30691d2a4470acc39d921d8c1a08fa90cc71d0eb1467625f82d50e3a14744cb899b0eb1460e3e0876d227f1c743db4867897a1ba416a88669e5313a427b8122922702a48c18488897f30141308bfd180e300c27f85470ae2233447d88d31022232c448823f00d6182c1f683eb01b61abc1d183cd079e02a43438bff1802107c24443b78bba23ba130c4bf180a300c1db807100de09844898f28a21f15943368499013644fa489c565132e266c038806f21f601a42a384ff02f22ae44898bff0ae2231c46980cd1146204481e910f0926300420c80b508da0354270809102b60554097832117d5443e2b292a3115f024405380d5010601f445749139572488c2b2854709fe15c4469881101aa024495142619816301425f823f0a36300c2a384ff1226098460486eb0ae2232c44f925924162f62130c913076e300c1308bff00e201bc28d8621233a124c60084191082) (ReplayFast.packedGroup 6 0x5136394944ca8c715941cf84b328c304e43b98542a8bf147c237545d8a221322a2dc76d073e12cc2b294598266150aa2bc39f073a470a619cc331cca3ea40e58fcea66f0e6c1ce9336a8ab143ca29c55f0991514628784c8a89f1474259839d0e42513608184fa9d9302d4764544b840619faa24ca33074628e2a23c7c9227d51169e5867b0c761eda48dc4931235510e7ed91368f13154c26446418bda19042d945218f1214843c753e58ab24f925e5c0b501662f2a91bc507246d242602185d5121151065cf8b990dd62e82a1fc2d1024150f603480dca877272c4e685b2a87302d46414b2f816e2cbaa1bc199032e0c12104c081041150d637385b291870634461543391c60dba9d1c041274550c62cc9148a85f20dc3ad542d8ba250ae0209148a85317cc0e042518dc20942a13c5d1284b00f48a454238ffa20caa10c5f3283f1b0c126541d881201caa0dc099004546068c0917aa83317cc02c81c6a82f18d40f35415906a1bc432a499d933a0c4aa09c5f90381504602f81bea81f18c432b540d80b2070aa05c059037d502602c94078be6070a8dfc0b701662a9a170c2e1237d50162828d3ea7eb01349fa54038b3207eaa00c05927ff17e40e153fd845201ec0f341b9809a06e29fdc5e30c214fe6027823127e94fde18881b6a7eb17a40db53f38d4a4f2a9f8c6650b654fbe04390dca7db15cc2ba851f09a611b29d9c2c90e124eca5b3d1a102c12a6e54d80b516cd20f645e883ca7d70cbc0a853e98bf2305a9f3c609057240729f2c5170b054f8e1a4812f27a50a2e28e875c85130a2c2718288a7c3076472d53df805643129eec63f040646229edc5c327ae4f668978656a6d7178c2de936b27af00c486253d5830205329e9c0b527a33a040af53cf86424df29e6c68f08dd4f2e31c867aa79312a424047018a1e157438084c6a78f1a6c1ec8480a78b156c20f848f0cd20efc22e53c38806173c01f83c8a76714748db93b309991d562e585d30ea94f06282937ea77f14142ba53bd89a613842b891a102b94eee2b180a502a94ee638c860d0e6d4ede2848607256d4ed60fa81fb010208829d9c72102061d6c09193b1807e173c20183c6a75f18fc2eb82070cfd4eb6304860717494e6e12f827aa7070cb43e3818105a20e3288bc1fb04313f5e2838e510ae939be47d88cc9ca34e0c466479b8baa17643cd4c33986607640e68e5098674e6c7244c11847e304488b8c329ca739bc0ec81cd1ca539be7eb81cb1cdd1dee283877aa75727444ea91f6a75307347d153a78d6609320b2c165010a03128d1c76d23454e96545860714a54e8e2eb91489d2f00d401c80311d2d4e86434912d22f53ffe16f8ffea73f15c49cec0dd27332044469417382fe05ca3edc2b92731061e0c387daa66b4cd4312539b83a63e629ccc5070c124e5e922857082af05ec0ab53958a0e15c29c9c46f2723147c2b8538f8f761ef439391baa71b15242b8538b818603040115389808a13229c3c5a50b561a8a9c2c3370d0e4392147c18d03220a3a9c1c8fb0d594e062af9352a6ff152c2b84525904a229c411856b016a0f3c272852508d94df609c8152a6f70e841f653798a6614d4181537786ea071a2c4c50d0b114dd631e842aa6e703a40115371808613220abc13302a505360a6853502ad4dbe3b3878aa6db01f4064536b8c224da645e8834a6cf04cc2b18150a6cb3d247a682df1e794c7e09f8174a5074c7c9415363968e0eb290dc13b24354d862b086790f3d4d7e33c8464a6bb11ec252535b883211ba337c66f0f3d4a5e0849296a5f714d4299835725f60d5c3dc4b498dd62d229a2c55526894d6632987670f194d5e1d18b49969212f29aac7f310b54cb69968162a6a704e418d8150a6a31ddc3df534fa25a20022f8c219221a0882260c54d098117be2f885ef09f54cd62e69334a69b122c22f477b8e6a1f942b8430186021dec17e534b801607da9a4c4950b0908261048592a68f07bc2d953078a061bac2a79306a68b126c2c2534387a6124c2095341868203e4471836aa67f04e4604533d8776162a99dc90317f54ce63758734a66f1464310840aa4f31c743dc92790f79001e4448006a66b172c3cd53338ca610fa998c59510fd4cbe31f9152a65b4b8c238532b810207da994c48f090946a68d487b6a3e348a419685650f8e1db43cf85d302720d44872830323e218e40cb84f123ee4c9e1cf8542a64b176c388532380d6036a990c0cd118e15ba98fd1a121a14c7605980daa6370c243c553178bda46ea986c34b01660582984d1bb0f6d4c0e09788c7019a4a0a979c649011a07da96fc34902bd48a63e3876d0aca0cb43ce51478c7216ca893c7cd245144861a58bcca1ff0a9c13b82fb05f942ae45c88870759301e0058c069817094c604c7790601301e2b1809b226d300e3f19126980302d498b846e97ff03540ad8bfd812204a40aa4beb8ac6150a5ecd17b168f222441a4ab9a08612ec790499b8d421a7c2d949978baa0f1a44bc7b70f721a1c19b889708e10e9e09e80c102e109865a383a704c24b7c4cb899b0aa6145c26491b30bb22ae41e389112606047255cc5530a2e46cc264912107760ff455c811d014e04dc9784b479336265c13092df074e154c28b91b32242132422883c11573145c0ab90cb020209bc09043a7a5be098428b83a721fd))) (q (ReplayFast.packedGroup 6 0x4a3240ac4170832234466c45eb8b36097a260c55f099d0e5e1a890e480a712ac26084bd116e038c1d580530bd603ac40a8396aa13197c2d954f983b6036a083c135020d4ee637490f6871f14cc3e883510f760e3c9bc823b0895225e44b92b71ace4a042a4835f1976141c2b888cb113e05e409991f31ade5474a7c52b781fe46f25cec14f00fa24e2542c9f113ea008a44bca851ace54245ce86e927722a146b388971ade2c2495b9509173a1ba428385491a8615c44658891085a0e8c19982c704fa09e44828253095233f49d7908320e204bc800872f05ba4ef41f24b9d8a0e15245ce5509950a359c58488971ade542495b531588224c5420755098a36040c2b28a41147e0ccc163812300e201bc87d9137020e506ea0d8260a7732d446b052b79976141c2a485711ab3231c0668c0b18d1225e5428d670a0e1524584872d0efe1f84a8e93b91976225c5cecd4321ee15c46b088cb28ea0e8495b860d1739225e28d8103148228fc39482f519fa04bca8484b128ea45048b192690bb20f341ea8d59237602d444b550985ea33f4a848d60a7732a14a8e8d672a364ee2a8ec6eb2a3a14446b053b98a0e15246a185711196227c9dc8b9caa372a1428d951b2a3b1ba437591411ac1546e5428d670a92141c2b888cb113e53e692c8b9c950b53e42a88181150a2ce4283951d2a362b9c165921116661bac87b8b170a36482aa8ec507122e45649c651ed830247b2a8dc50712ae25540c0842d064a0b449ea811d0076544459986eb24b22ab2a8cc72906aa040c165818127aa047409095158a365452542c181064a0b449ea811d233a2a14081920b0a360d54a8a55178746429aa8ac03b055e544e02c8072950b0c949ea818105a2047401d856b085a448ca898a87150a339c697812f0ece54446df85030dd6541c48792591771541e74290f50aa2140c37584bd2a0e52b287bc3a321ed544e2839123064a4f540c082d1023a00ec2a88571118e0334a89890318163162a89c42d13e227d4655950919c2544628894b32406529c87d550f890a12241e984a8aa1b174ca85d3cb26a219eaa84c5510a0e15c4255881d0dd6232474288c70ad61544097876710de541e2178786aa0b105c86454f9a9f237345a0950503020b2c9088dc7085a0c94905851b1b321a2c1d184a91f0554162a48cef0a0e15c446380cd120634dc891c351063604e43bc830303020b449ea919d0712020495982012245540e48284ceaa031e7c10a91e8a9ff064c13a54fd966653ee3748b50a9f310b4a7bc181065a15948f982d127aa150409b811d00761f1c3cf91e929eb085405353af8aca4ebc3d085410ee20554040820503f153ce059815ea9e3193437487a0a433534419792188ff723ec43b468ba4620532301c12f06162d3211ac0b30686538c1b784d709c603e407b887110ea21dc066884b113e20340af873923c6036406d812d0c12180c04a806d0ff61bbc8a681b9047208d434581e8a9df0da45a58520a9db1cbc1b754eb8d1e53a43fc9294a9d31a3c9ad54e796960db2a72c00900160312a71c0b306861d7c0b0524d825e0cf492694d8a9c3106405a815b29bf4b8c23648f991f21ce2a6ecb4b06e1536e82c8f5b0afa412aa6cc12f067a4802a6bc43720753c8e83884bb1e4553561548786a9a721bc47a54d1813e533e197814ca99b04dc04c8152a99702d458254c9873a12cc27d528d8a064a32a63d4750a224a3c8a0499589da2652a62c259297d530e27384f3023d530675684bb1d2952fe07e80e8a97b139c2798120a33b13ac8ce54bb8202019aa5cc3a30c1a42a2816c199032a0ab278bd025205a12ec78b48b389d222caa5bc5cf11dd52d602a803b00e552cea3a855f0a2245042ec83c712224dc408e826f029952c609a819904be16bc87d54af8a3651d41fe811ea95b12ac2a688988e671ccc26a873aa9571534281860707464a36946873aa61f04bc98754a984fa09d4371825e927305440a7832f014d24de49b89390045529e080806f023d52962af94a382720c740a854a18a2612442c0544b8aa20e8c5a453e18ab24f8243ec5510dd60e8c8d6887d09794f8628591b2a7571ca49d553b985724ee23edc7190fb54d662a89358a56b141495a447f8a6211fa5a6c34316994c3631f944aa537075c9f04c0b81f24c3240ec4ff253510761ad8c0a87330e6420e47f5873220721e8c3990fe90e5e1cb83d0a74f17b49d3417381fe05ca9e7c565279d527e04381f28343062c0d0434f81fe0d3a3c4c50b0f114f960c193e4830f145c0c352a58aae4a92a4ec25b11b5526e413815ea93304cc0bc8150a92f15bca4ac8cd292723ec358434f82fe0d3a8b1c4b122c55246066856b0ece431c09784dd10dd523e2a1847f811211fa155c729055538e60bc8e38a91b09f413a86e30e21522e1cd9452a5631064958548989660e7428e94878e3a13eaa42c30b26b1520ea4189b3068a2772a41c33b067226aaa40cf4f06ca3d2a85cc609217151fe2b281528f1f15443c3878f0a4e0c2421f947d81220532a3dc2d1071151e60528464a8ef1bac86154758abe517292bc39b073e495aa39c50b0aa6131aa38c6eb217d51be1918390a8db0b5c38e87cd051551ae1cd945ca24f0b5c28e9126a8d315243bd53a5a74a2a1aa33c39b073a146c20842f785ee150aa32c4b3073a) (q (ReplayFast.packedGroup 6 0x1424aed8cb925da357c1d186eb097a22b498dc0cd1816319a976ccb90e32350428494750abe14448a094c7120a1ba437e800d26e246d467d89032636208c15992eca6370b643b3890304be208413a8e852635576e5468d411ad615442168103058e2e6c30695d91abe0e8c37584daabb3157c28894c72baf2444091537b922a51d4449937aabab1af4ae9c72906b64acaae8c60905764932ae7c1030e520b1c8b183f321f957362ea83c2a5bb159496e44db8a12136aae5d2b32b93112c18155c7866a19baae2c3330299570e1b087b890fb54ac5d98ba5177a2dec43e91af1715537e0d78c96a5bb04e41908154a36b04e48da50cd82060b1c0914b4b8e161bec2d948b9901a1f9a458c4e302c12286303924c90df1064a97475f8c56428a346c13906660e8c2a694ab23c61ba4487815524fe226c96e4689825e0cf43af815e8af7537c0b044db897a22c487a8893121e433226cc6090e6513462bd8734895f0c2c19e91ad16960daa256c649085502f620a85428177194c20c85510ad604bc3b391ad1116247c494892509a2136426d84ad095e228c43788a1113e1cc4236868d0d1210e421f8605017602f445c80330fe1570605787e2ab7f0adc07c94e2ab7b1544add91ac89bb02d420c85510ad604bc19e876702be538441084dd113156ee185833d29cd4d262ac9348ab731d9c185833d0aa256dea73878cab6b21ec1b655b38d0e4acaad8c0b501b156be05487e6ab5b13c43db55ab8a260f4c248840ca2df0e748b755a98c9a148297ac89b1d0a4bd2ad3cc0b18bd5696326843cab47056c0598c4cab4317542e5840aa617227c448873b26160f92acfc34318b1567688e80d8ab3753a463653498f9e1a7424a93490af215faa70c56b29c1566639487b6a9c3106405a94e102b61364acbc8991041565620c888aab270e8421c5111a222049a028c051025604b4ac8c7ed102e03aaac7c719056e1cd2ac6c6092499562e06694f2ab1303e43cb5571867a55c2ac3d4e31889196e19985650f861e7c32d87a2ab0b46bc69955838a6655b2ac0d4e3192d523613e85d3291955fea718c56aafb1c9c3df51a98a7e05523d1c76d066615943e187a32352469a387c70f228155ee1a18341188955e6184836aaaef181c357466f8eda1f0c33754e9817e53a2abad0dd2a9e55ce09b854290df1064451886f09b211aaab8c341195155be6af833d1a4d55b62a08154aa2f545caafc343067a315aa8bccfb233f0d246334a8d8e5a060454681870ab2145c2c08e87064a0b448f694a30242467c9ea803b020201cca5883fd04f209d4a3a81930bb643ec2d78710a9ef14dc244478f8ca61e3a9f3c59d0b4a18928efc53b09f542be2cb91de9ddb16742d28622951b10b4a7b8a8c8b4f167c2d38624951b0604216955f064a42bc16893d507224f9c5478a8d1b863bb4ab6868b1b2a12a4a8b556da7aa47b40c082d12ada00ec28d94a7004602641204eeda3da00ec168818104762ef40538c97002601f405980731dda146c15c920b19d54f9e216818105a20c94857839127aa47b4ab6955f06c61cb49f388972252194cab790c32856448ca8c9568aadf41ec374872f04fa42eca16c20d28594f9e216832527aa42bc0c082d1072247b401d955f0e5a08ec053801300e6146c90591232add42be192955f03020d8c39690af05a247b49ea91230fa2546444b956f19d6325c5de82b927ce06bca0c8fc4aad701f4ab050af85a20c94aaf818106c610b48f693d500761f4444b865322465464ab8827904fa54fcab98099035255ac0cc872d04be168c2d78625215d55ce01d842d014e006c12f859b229155c6396842d030247b49ea956f0ca600eca9e95232ae202640fd926b0436064c13585db0e2216bc8578135297d42be216802300de12a485755718e5a10b401d80a7003655a42ed9148aadf00ecab69569041a50ac8a485eb04f155b601d956b802a03f4090851b00e555a6a4685eb04e9559e08182aeaacb03f401155078ad604bc3b39506aac7080c340556180aa0312aafc1812702157ca358511085a5584216955eaac34cf4a53832524060b4492a9511296253faaafc18129650ede02283b6aabb1ad43db555b87b6008a8abc1af22ad5566204862aaaaf04d412f555580fa0312a98c04302a947162af84cf169e54c48e25553837e07040318374aaa30ff448883c6aa9f02340fd554d87ae458a220c193032e086221ec43d0a3e1102333c6671205524e3e39520a743524c4935157a2ae0a42895c3fb22550c3618680390b924e82aa5c5032411552609c87790605551e05980d8aa8b175431e867a875f00e42e483af110e20cc86255438c7e19ea8efc5a10cf543fe1a691df04a643faaa0c783217554be05a846ca73754bc10b939a85e70d54179553f842e1a02a9ec5990b521c42a15c5db041a50aaa9dc20f0d0154e61009528aa6f1764a9ac04311dd548ea979522a4bf1544220925f0f0d54ce2af82712a054eb639487bc91171d9c987888aa253085434050afa75a42ba0fcd1290102150c3bb81f8aa63174c2ea84ceaa5f166c2d4867aaa5b30cc11f530f8ad64c3aa95c5030a123622a6ad4d50e6954a604080a6aa4f07b41815503969e540aa92c0cd1815548e2e98710aa431db43cf551f8abe150aa8ecd090c1a2e2aa8dc3d322c54a36306854d0746) (ReplayFast.packedGroup 6 0x536430480f917011e8e67780f929b11d7e657834101f248040948151065e2fea029c57b046a4f943e785590a2e060c029873b283632ac4e889d5295632845eb94a724311cee11a868d8ab2060ca51457b9d0e08d642f873b0dd22d4411a857b05762eca2bdc73b0dd22d442bd82351b12217c3468d27025e22846df875f0aca1db43e18c8b0f3a0c245a6475f846a1cec3748b510d1a349c42f8dc30c06322a346c73b0dd22d4411a885f235e337c07c94e3191508d642f857b0e7608d415982bb174a0e8c39786e9085a1cb4346876d0666469c13e87c3120a12a43af468d90be1cec11a82bb0af60adc3748b5110f908d611a873b0dd61ba42bd885f085a1cb43469571102a1c6407c87a3074624841468249137a1db419991a704f61f0c48293af095218ac841900121460b7ca8e49bda9b234ca40accc513da27ac6758ca90eda228432d8ce68d1b1cec37586e90af6217c216868d07460b1c4de876d0666469c13e87c3102926f664b958501661a2240ac4a9120a41c2346c6e9085a294c5288d95058e1db4199865b04fa12a44828f22846b1cec42f823505760adc93b8b7a846b1de439d86eb0af6217c11a871901f2538c40a89bd137e56042b2865b0d1a324a490c34110ae21c41b7481581f21e8ea718c70846b46bc3bc82d9046a1cee2bd885f0e761c6415b834101f2538c02987a3102a14242684815856e36246849165246a36523d1c42d02721e8c18f953119151e8e09c842d181e142439a8919184e21ecabc953080a70d0415b87190a0615349ab80528e771cec5bd873b10be0aec40a473b8af6217c546842d02061ca48d7873b0566576481689211b1255bc6938a79025e56f46e18c8b0f4602cc6df815f0c0e208c41293b7101a23ec64149218af610b4081873b05665764394902d10be0aec4904db182be2ff406c49218a9a25f45d2887d07461e8c26d860717711cee8d7857b10be24842bd885f28363424a8e8509251a01ac39d937b1a4d24865d28b6b0a124c6a2bdc85f124222b42bd4cd98a06153425e4c83a43e03622bdc92110be15ec6418b7a988b1db432d405381f21c642b585030a9a1cd4486890f019a215c87a805302c108d63748b5110be27b44f58c4519be08d43758ce70cb633aa641c0f929c62daa40ac8152af64bb4ac3481589c61c64ac3457b9242217c2bd957106de21c406688150166302c3448ca8902b31144818c568af7217c490851b02b20b642bd80b30686538c11a836f09ae138427180f919ce21c443a88151146227c236873919b2180434e88d1084e124c9a1956121d115ee2bd86e916a2322c2bd86e90ef2248428186eb188a26f44df8c970aca196c93f8c930c9a23e22bdc7790272248428d885f1b62135c26985032af626f44df8c8b0af612c499e855f0e1e53146418543084e109401191f7020255326d8c85f124255ec622871909a1248628d885f0206519439491af12420acc15d902d16d602cc1a18b8b025e180c5a6815f06122094406810321fa2ef4034807100de15940698091226d24868d7885f12422dac0598689171524868b186e916a246bc42f95171a4e1a2492680a9016602d43048db12aca24846df551790be458c8d787290a365194375951701661a2450b8d33046a1e8c69755178dd61ca428d94650206315c9268609058e40b464987a3192d458eaed91632b9e2eca8b1c85f22c6506ea0d84d729b1458e42f95db235e1ca428d946502062a3450b8d27096251d48b1926907720f341ea8d1f237602d420c846d115621ec1b783372a2e1efaaedc85f235e140ca0d8c5726370d0c98d94e2a8370cf4a0d5517aa2e0dbcaef887509ae134caed55df86de134443a84e309be576e44f94e30af61ccc304956599261a746415531a8ea531c2af9530a9c33abc73580d11dd1506ea6c931b89c61342976c4d709a149de3749143863a450a8abc72b24ed15ee05a84190af522b615d82b716f521be102952890bf2a345cd8a8d10be15944378139064228f451d87730cb6107465c8897115a1ba491a8d5f0a06496498d890c915b48d46af850325da49fa437ca8d10be48d46af85030666159451e8a3b10de1db432d8897115a32e48ab86e90f424bb63268b9b11f31c6430482b911f1455e5468cfb10de217c2b28333115a32e41a392351abe04bc1ef8b9b01f21c642a685030ad6496415c890d121e033442b90f502c6014e148828d016a014a456ca3d1476040c08382c721fa2296038806f283644da437c85f151a28f451d8d41246a357c1d1854d06661594216872d0eda196c44b84a90c0e136c37482610f421d7c33a83c290bf2a346b588ad10de32e438c80f910be357c28186eb18ce0d2c5cd82b922ae496242fc51b147a28ec258855f22824cf4387885f19f604e418e8779236a53142a1807f00460404037954d21fa47dc13286490609217e28d91410dfa1ba4387933d096203e42a88a3d147604bc3b3890329c220844128d571d0a229c1e9899b0f0e194c6b388d109261094213848723ee217cab292ec90df22b428d8a8d1ad628f451d8103020e0b1c87e807100de43ec0118729055633ecae78d5f2a0e208445295db09c25774130809902aa14bc934886eabbb0cbc13055db99f604bca8b815cab9f573ca3a52ed8962458c93483cd10df21bc6ab48ad951a35ac2a8842d1a82))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb42a786eb095e48be05d8d150aa62fd25f6c0531b3e154c61340d397da034c66bc50726fe234c43d878f856e48ba069ccd705660aec08e80690f1e141c9bf88d310220c740a6809116ba02cc0694cd78f1e335c90ec5632945335e283937f11a621ec3c78cd7051e232c44f921d0dd61cd426f8713118e228c396836f06c60cdc1a192b325ce30fc34387e108d61a74620521d9142310a66bd4a50f1f26f490e8cd70a0e4dfc469887b0f1e48be1a0836e8f1f141c9bf88cb113e2324742889b118e228c0668ca717ae1bac40e8553125e1cd439983a11946137c30092b525d632843c78ca50a36246c6554cd799ae487615d82b716e5335e2838cd706124874a7d8e14a43b27544e88bd729a2154ca884cd78a0e4dfc469887b19ad2fb68d78bed058e141c9bf88d310220cbc90e4bed97da3c8e15d823e97db2fb47918309058e141c9bf88d3102248760a69125823a0244a1e4f23858e0cbc7b24bed937a4954283937f1196227c5f986eb0e66482c28d921d17d9335e0c4836b16930d0c61c4a0b86862f0a4dec50726fe234c43d833d2249247e01b95908e770d847c04553814a533a147c5170ada4b44147855300a21cec74389bd19ad154e14785172516126c2a9428fa5a2145c2b6828f00a23a1c39d8cd7168a15546508581091a329405a922f16e51cee375854f235a12bc48f82b3019a3c8c863428fa5a2145c74385530aaa16042468a0b025e0c2c8b1873b051d282e2a985170aaa16042468b4525a23a1c5058d071a3a14946534a0b8aa61cee28b85550b022d143c48451029a0cbc97645538a2e4a2c743856d141604bc19e830b22c6154c0298ccc8aa7145c2a9878923661764aa8811f023a03cc39d4a0ba5a215b45a4856d25a2145c2a9946b0f1246cc2ec9551023a09bca5983bb00a6282ca884cd78176328a5a4c0bb1a250a3e653925f19ad0146375854f0a0612ac2b58719056e0d0407c958f16924c1c4868395006e033442b88b721a605841478050a617204c07552ed8e5a0d8c12392db8c5630466088f54a5a31564a51528d8b9245ea93bc6872ba5497e05a833d293510ae03f842aa43f017c0624827904e0572902c343017e526a8e8c50726fd2e4e18f8b92a39713bc2a14d798a9e46b25d1cba31af218345d54ba38c12181c5d151658c1a49328b1c2b722c943a6185876729ce1e2a838c0b529353c8e0798120990746349bf485b90f245649df47f38e3203e4146885b22b21fcc6414e15ab1e243448b80cd22b2320e8698c0f8a4615c25c9c0a502a52a3633880a508c528fe3038c3c93fb0bd4aea87e093d70d0c1a08c4a8ff31abc3fc84708a4b02d42848719068203e4292816093cb474448c49bd8f9e4d12497c4d725b524863948103256611dc27d48f98686317245ac5510f1a149c21c48a186860dba445c6070a12227c98584df23c5217e19e91f8902b04bc19e93d289bb0aec1b74235866e0dba0c4c507056e4d020b1c69d2ba5014e0299235046a014c0c1842d01762a34a598517030610b4a3a85590b02472c2ec9551023e040408e86e907420e6c97c933d29464bc413790fb029a280451f8a4701221d9c329925e80a708d40c191fb151a014c05d823503061564a518cf9025e3a1c65b834701f21c6428b85810ad635940c48d3f0a12058c6b086531ac234fc2848e87196e23e45cc416382b212546aa94cb0a4a058a0c4c1830ab2528c67c8d650ece154451b8a390a2e10b497c94a1294e35845cc8d552432194c30484190d02091c70a94d30d6102ee11a85170ab2060c2c0842d1d0e528c26e947525a2472ca59946b267a52bc1fe86e925f25284a5380f3023a0acc978812921f602ec1a09200817706244fe89d113ca24bc05d89f089bb08d40c191fb09b91d7e15d82b716f1137611a81830ab2528c74380530a2e16049f284dd0ebe0adc6728ca70ca656e23afc23503064f9428b85590b02014c74394a3102a137442f86a50ebd217e66188a1194d137642f82b719c2125426e485f8f9e371c67091651a51205611a81830ab2528c74380532942137415b8053046a3a1c0c185592946528426e92f90ebf03e41a0823503061564a5180530ebe48048b2812927d62fca26ecce519ae137465347a3868232aa3afcbb71a5a56346e3473b85661e5a333c3a319b115ee40888b480a708d49f287cf0f8a140c28b855903062a34029857b0e761baca518d6f197e34043af8d470c0e199c91e8ba08ebf291c52494a710291cee2bd8053046a4f943e787c50a2e15640c18a8d0e760acca51812102021e8c42f865309b61d7c15c8b9303061564a51854d095652845c19595172d217e51f8a41102b486413047a3997e0ae45d0475f8a9a12ac64f8cb11116528420c8cb489b715341d1860709b51cee2bd8053046a4f943e7854d0a0612ac28b85590306160454694a30e761e8ca5586530ebe194c2818c9f11f22e0a3d1c503197633f438c950724091d7e3b3888b29aa106438c8cb5092232c239dc57b00a608d49f287cf0f8a140c2ac8183151a35bc65f94ab0e32351c39a94a1121a3574451959a80a708d402982bb1d0e0adc15993e50f8a156428b8183024203cc080873b0ebe431ca8388208ebf08d40c1855929462dca39dc9fd13fe48645f44053846a4f943e787c50ab2060c2bd80530dd61cec3af87a3249a) (q (ReplayFast.packedGroup 6 0x4e418e93bb04c10f860c0850707c2273c9049175195e3854097833d27a1482665f8ce51a01273e1f085630a0e04e418e91b52776273c5f4917581f2349615b89d3868250ca4e7c139030232fc3bc89cf1aca434446380cd181631b24e7c563096245d4a3a43e183021a9421685070ad6152c9bf88c91196234c87a889f10220f8469289bd19ae274c4e79293194e482440e86eb006e1cd439882bb0b764b2407b80f501d6204c40d87e3111202ac1d683e301b54a4e66b89bd0a0e4dfc465889f16a216243748ca10e6218345b94d258a0e4dfc4658891113e231c45180cd0d4a10b42b595e901f2578c4818cf928ea2d442c483a10dd2349439a82b31caa33dc81e83cd25263ca2af4c50726fe231c06695e7993e56e696f8c3a93af029413043e18a0e4dfc465889f0ac604e418e91b527760f8466b89d72b721cd43758be0ab73335c048842d2b7203d45f0850726fe234c40888cb113e232487a854b2412207437580370e6203ac2dd881b11120eb41f180dcab730aec352842d0ad61d7c964c50726fe232c44f88c921ea231c37595b893af04e42b189d687c30604283937f118e0334352842d0ad60f8407c95e313b62ffe6058c6493b704e42b189d9a36a275e258947508924b221f0c563236a028404d8091063a02ec283937f11a62044465889f119243d4463854b13ba276c4eb89d90046012408095e7196e482440e86eb006e1cd439883e101ea03ac40987e3015603621f0c9d913ba04e406686a50ac610b42b583e103b618345ff8cb1270a32d2af3c9d913ba04e4448889f0ac6141c288947516a2162405e83a10dd232c465a8735079e0acc1f393c780d2048a994c41f265102f6258841f091e4f1c05e55e38a0e4dfc465889f119243d446386eb2bc5579605a86159146033429585270c2913261e084c8abc74964adcc3e10e612ffe05a8bfea4932dcc6058b5e916f1dcc38695b88bcb158c2f248818ac619e492493ba8bcb14fc0a2846480cf13d403343e18a96141c2559209103a22dc01b85bb0bca0f8430883ad1102237aaf0c0b31dc1577e05a9318abb743446e355d59b8e434446380cd1816326aadec55f236956e62b18139096246d48ba84cea587107c245959508c61a1c961559d81661a3c98c559b89c211c2926d24d02a94b7e09792deab2b107c24592c6ab2305840598c38aadb159433c80a52ada1e7a9c8c825019a229c463939108d95496a9288c6ab1b1edc3dc8687066e4e4c0af85230a5215c4ac5c6ff08dd4f166058c4c817b4f1405e5385891e107c9e383d3259a476c33483b521c1476e2d9841523b5300605a80cd114605849c28c00ab0f106405a8614a727209406688a7118e4e4a96fc0b325bd56062b19580ab0b0ccc8f75581897a0e84abcd1a908bd55c63039496a3ab13cc08091d4aadf0f6427d554d8bde1892a8ec2c70239545e304923caa2332ec4818cfca9f71db45168a2b0cb545fe3b687c322fd535667c8347196d534e2ea88ee946f1db451c8a370cb5533e44b8d4ea99b04e4a1b54cb8dd2563aa62c02b295f170c862419f8b86067aa55c343188d2176394885ca51f17ec1b648eb862621ac47551b389924a3c8d9544b918e228c235543180a62ea29bdc6cf1eb9207e40f937b06dd22be4578878a7d74b5486c87a0a75f03e41a08160856306640ca82b096930d045a4537b90f2148c45753579cde1aba9a2c1a704314d0e1b28f4ca6833e3c3d78f76a6731824357531ba9023dba983c199032e0bf297cd1af19994bb619a94cca3c70d0c627510987ca44248f152d18a661ee2957c3cf07cd2d4e07c834b16a549ee2ea85d3098d1fe634787f8915722ac414815aa4bf0c949ea4917922e45648e8524d8ac614fc93d90faa40314fc0a9518f80c2463a692ccb1120633ca5f6c05500451fce28193388fab1bac26d47978aa24aba2c0c50928950aa6281854f0dd6563c15491ac892f14243ea41418a061bac92c40bb82825312028c79700a22edc3cb8497025e02ec028924d0a4a2e04304860d19de4be466542bd857a117a292c34101f2480224bc0bb0f2e4b4428b856d00a232bc2ac80530b02346c24b848d1a1e149469247979d0e02ee0288797017636a42a98c308f2f1e5c3f9833d025e141c0288bed056e15d446380cd02be38560598c4a97db0cf4097850717da3396740890297db01445f4855319aa15245f647f380a227ac3f98bb785760adc5c047f38a0e01445db877919ca06243f98e15061209243748139029a09ec182916580820204102943103ed3396a528ce523fa43425dbc50700a232bc07c94328f2f01443cb82bb22ca0cf40978bb6a45f447406d4bb7a4aa2edc5b890d12b16231a8b2d1af058e495469690d1023a21f64698c5d00d2204498e479780a21e5c92a80512416146c19e812f10fa458e2a38bed8bf60dba43ecd8f22ca2eda3cbd1af24aa34b486888d310f61e5a42fc0b519111e5e47c836e895f56740af428f8a9e034e37591ac80a321f4069828f095e217c028879700a648746cf485f80a648746674797851e034c43e94a5095f12bc15b8053199e154c5f144af8f2e217c2a786eb00a212bc654485f99be458c6934797aae248bc097830b10be1e5c43a8b51113e1ba4497487d81a60a3c5f682bb2416146c92a827f10fa2ea42a9823e97db46bc92a80d3051e) (ReplayFast.packedGroup 6 0x191e1a180912b6246bc62941bda35e19340de83090a4231720dec6690cba191c12b81030e520b1c81691af020e28fc04d80a1135e06f251fc56302aa56042a08a3ea21f45bc8d7850723be443c09789bd27a636d434e932901524f42887c5631a5a4dfc46380cd17e6029419793bb025214fc0af910f091e19c423151df86860cf462a516f82061ca416384b10a2251d42c4916ea21f02d468e44d9857613626acd32504e9349619a956c948f51d41d98d46947f1b24aae49d7a21e33e240fc5d908c919b65238cf2828f04e40a380a52b910aae283857505560f840c088c711962334066889f11f6275c3368a3f0c0e04bc28392df0e5231b4199876d103e138c95d815c947f06044eb88c70cda0334964466d93ae232c44f88c7019a0aac2b181810a0e19b43038a3f236a340419981550252207c27195a28cdb275c46490f50ac606042838a3f236a340467e9235066619b467c81550bca15041d087a10dd24a9a4ebc2ab07c20604692856313ae356446380cd25be319439483df058e040c258851128ea45be09183c1121601ca692c8cb1122227c15585630302141c51f91b51a4a474c5c14d258dd21bac5a88cf8947f06044eb4605833253fa155c5070aea0f8416381030ac6060446380cd0556181469295dd02aa04dc51f93ab0302231c0668a47055528fe16381030e5240b40838a3f148e0ccc28d916f23be0552692c2c70206041c04d80a10e5240b4523851b21fa51946924a47a5be317a302c8c7019a0b1c52342ab8c0a233447d88d310220f840c082ab058e040c2b191b519e643f403480db258646ae05a8cf68c0b231c06683e1058e060430291ab25934c3c19992c8a75701c487e530fa5be31b2964d17f25be31a28d5c8c7019a291e2b1876713ae291c6ac910fa5be31926acc7670a96232474288c709561bac40e930f0f0e0e848d54a478206158c2588b510a2251d42c4946b0dd2048c1e08a2b15761ca4184890b226d18161f082c70206041c2b181810c0a0aac8da8cfd19e6340488790fd00e24b2251fcd471492291c6ac46059192158c51f82ab236a33e467e8cf309321812155c2c70206041c04d80a105564b265018a011ab233ca70cc06f21f9356687e8d2580de008a51fc589235e33ca4ecc32f2775274e20f84848c0b151c74290f50a0e1bac40e958107420c24ad4846087c3181407c85071a4a0f824afd0d117691ce615b86738a0e03e44e942918e3203e446388cb019a215c44f890302c20a4439c8313009e179c9fb886887c318141f081810a0e15d43398507118e232c066889f1206545c4e78b82903f1cc4374888104c119ce28386731ac2356486846738ac648d46b7937f118e0334a88813913b11986197870d110118160c083e1103e257c91a8a3f0c0a0ccc283867911024eec2f286e902520e842ba88c71192232c06690f5113e48b40ae892f254e1d7a302c333246a0f842b1842d0a0e2f942ba88c71192234c46680cd21ea21ec47d8e190252150496487a10c9a19cc33086ad0d621a1c302860727560dbc5f0815d0e5e151c46a80f5097a00dc1d680eb2837205c44253ab866e0cf49d587bea593150428383e117ca15d446688fb0302056496485e50c9a1e4c356868706c21eea964c6e90a0e15d446490f507422f84953c547097948b619e8b489c33141c2ba88d310220ccc2b181550122551c5e04bdb883e472c2444a3f92be060491a83e1103e327c65b90d1118e0334adc495f83020f840ac856d103e141c39687e11c3248b42ba88cb11a6227c43d8a3f065e4eec2a0813512be570a51fc50707c2060440f8e190aea234c43d8a3f17b60c241b6833d17ad2f6e283922d0aea234c43d88cb113e1cb42b687e10ac605542a081352592257e389872304be257c5a8827905661cd41b7833d254d257e28385751196227c39686e917b61cd438882b312bd4b260ac95c297b7141c2ba88cb28ea16241d093b7199626f46504a3f83020f8440f8e19028a051c40f872d0ada1f8451f8b5117b64a9c4de8be8a54f32bc3758ca697b7090c82c4a3f8122207c91685070aea234c40880d9016a0374aa388cd11f6232c396856d0fc2158c3748bdb2a7a4a9c96492090eea1c442ec85db08ba28fc159941b17ad28fe034872d2ad23ca407e90fd094e28fc4895209a412150a964c41f17bd2f6ea3a858907424edc5ed522d995626f46774e19997e32ec64f876704c20cbc9dd8e190dd21bac5a88cb69c33141c9bf88c91d0a232c2a587870c9a17941d093b7103a32c42c48cb6903f158c09c91b5063a48b43b980a5103e1e8422a845b0486384240fc563027246d418e922d0ee6029405d809b014250dca31802304c204040ac92930f3e207c2a1841f088a090c0658bcb1dc1207e048850709ce13c4ae583370f5e090c70c8e1717ca1a9c2ba881f11a60acc408943d02454a4e3b9845b0f264822916c563236a1cb43bc856d0fc2029409c8563245a150c20f81590486032c5e58ee8a45b1f84904c2431c390f861f09175866645fa70ac41f091e118a1f0c1810a0e0f84271871922ea32fc70a8575118e03344f58160a2eb1c6427187130ac6141c0ac937f118e03348ba89bd24122f5c33880a5065e4eec094853f0a82057423195c3066e48b2904c139063a4eec38c84e31e46538c5e05175918e033438c95e7139f))) (q (ReplayFast.packedGroup 6 0x43f4a3288a48cdb15b4a6785070a9215c446380cd0eda0ccc2b289d70f421934ab8866c93af1ba44eb84db0cd928de1638729020640b491a876d146e196c887c51b28c939fe0c087db0a0e06f432e8e2b0a9215c446380cd22dd38ae91a8d4b21a2231c066910e946f15243b687c3146e53ec9dc91a69b63010c9504d1b8c3a36c23edc1810cba0ccc0de85070ada04e43b99463286e48d496e8091235e196ca678d1b0a9215c446388d3019a204471587db18162d82715d5471875346e6a590d1118e03348a9486f808221ba620c3a3087638ac8a24b5f81a239fa4d6c3092b051f9e1a181608e670d2464f444b8ef204e41819111089613c4959465d837a06043f38733135a141c6208343235e2d7c2a48571118e234c066887b25be19725afd1af1a364b7c5af80cd22e2368a620c507190215242b888d310f6310462e833d22c713745b84c41a35e26b25c2c549137b4a7c96f49ad93d6141c4d695bf19aa15242b888d310f613745c049ad93d6141c6408c4b0a9203e415b81890ae2238c148c4dd05211cce3f387331882040c283937f11a6204443d88c7019a26f416389ad068602cc26e815f02c204b409580f716be458c06d806921fa2e2495a8b84a2c728345048a3e935b0b1c081850726fe234c40889bd135e26b4628872916be315495a8bc3189e0cbc28d90fd00d201c403780db288602d4297926918a53106283937f11a621ec4de8cd718072d2426e8b728e6746bc3994bff86861d7e0598edc883b0c7420e47338a0e4dfc469881110f6232474290f51136231c06687e719ae152c3bc8733068602cc0af816106de14ac096812b01ee2ffc8b180d918061bac3af4c038f0e10dc66c875e97ff277c4f08a3f81b2036c0138c028e67141c9bf88cb113e232444d88c71146033466b8c3f22c6310c40e86eb256a0e8461e851b16ba0aec26c8735125e1ccc62384df25d6180448d8c408fcf141c51f88c7019a1f9c6368c0b25be32fc8d78d008fcf141c51f88d31022231c06688c917fe443c8b78103058e2d7c4eb9507256a313467980b30fce43f28b7d16f120656e28b7d3c5193d2ffe8d787790a0e28fc46988111196227c464889b118e228c066856d22a6458c5ff881d0dd64ad41d0916f0e6a24bc39984df0e3218049758cb1196a146c48d8b750c12533a5ffcbff196d45be2a58e850a0e45d461d8cb722de02cc40e873109c6056c29580d9086e1e1a8bacc0b05722d828b7cc3b016653e45ba5163827212c42af9475236a150c1d080912a09454e6308c0b1965443e63092df19e9438615d91629b63185c2d94b5f858e040cae795d8947f4dfc2b885491aa523ce08081228c8f4b741f0c72906b61de40a392b2855719e410f41bd8a0e15d41f081bd0c8e06041638729020640b451f83330eda041c155856311e6242c6d848f396be151c51f812f05560cf446380cd02be431c27184e11196224444f88c921ea06f432381810666141c0a288f304864b7c054850717a22f2c8768bc70c0e1cc41f283eb0dd20344a6048f38cf2220447985e49b63158c0aa93bb013602840118243025e0cf446380cd02be02a45e5841f07b6150c90484890f5e382a5afca3f0556231c06690c71196227c323923506662d7c44086e9125e0aec96f8b6896bf231c06692df179928fe3238333037a0f848d782ab0ac6141c1639235147e19a486888c71196234c46680cd112221ec40888fb16be04a429f814502be0574270850727a602cc62c8c532586313c30383eb122601a47944b5f8ac60554048836f0576551c5af46698cd215d446388d3019a20446d84a3f87c20b1c3948103205a191c91a83330eda06f48d782ab0ac60cdc1a182af0f7e17e462a8c59135e43449f588cb0dd2227c26c8b5e921712cc99346478556191c28389bd0aea234c43d88c7019a0cf41b782bb25be2dc247cd2df17a9191e1f091af0c8e0aac283857511a621ec47c865d86de0aec5c846478e5a0f848b78181037a15b43f091af0e520aac283937f11a621ec3238309065e2fcc3758abb0ec21ee419b865c8c8f141c9bf88cb113e232487a88c7019a152c39683e122de06040de856d0fc246bc39482ab085a191c9dd81290a821ee419b815f02ba138c07a86690dd62074aa5892f0e6200dc07582bb0b76206c44483ad0c0e2e32334c0b318a9191e1f082c70e521cb48b78181037a15b43f091af0ac62fcc40e83a10c8e05542a085e50f6e18e48a9948c8c8f141c9bf88d310220244aa38bc2837b45d40de46158a961e320dec2ab07c2141c88790d1118e03340de812f067a26f496f93d302be02a4644869d265106f61f082ab221e4344469881110f6232487a916f02061ca4163902d0ac6141c0de865d0c2a191c1cd83a1254e1ba413e85dd008a44c41e480a52776146c87e91370a76242a323c5630bca43843234615a35e141c33886150dd62fea32ec30906d9191e8d7856302aa4eec04895b117e1185686888c91d0a46bc32686710c2a0c242908bfa8c2b19c432690d111923a1487a88c70a8e040c39482c7205a46bc0838a3f0136028422a861528ae556c81e461597f62f2c5f886150f0d06f61f082ab221e46bc1a181bd0dd631720dec3e10556443c28390d1119243d495383a106860cdc46988111d0a151c3948563037a4384323846508c214f43df86bd0f71) (q (ReplayFast.packedGroup 6 0x234c408885d81b202448da46f7817a06f40c0884d028e207c42e86870e3a158c09c8779121622ac081835b059e0ac415781ad0bf21bdc4e785730aea4344291851f09ae11bc6da49cf918e212c451823713e63222455c85d0d0e1de44e785730aea4344291851f09ae27bc237c0b5115611ba4e7c6870e3a231c45189f319ba0d044e749f3816a517c51b485d8e3a1de442e92b3066e273c46385730aea4344291851f09ae134c0ae8825114e54bc4f7d1cb0b1236d24e7c0cd0e7233746058c88903f051c0de8181017a213428e87790272158c40f8d5d153213cc2588d6521a2231c46980cd102231b460580b3197e036c16793c6903f1c743bc80b5103e1a1c51b927f0a3e562a40fc71d25660cdc8b8927e828f46bc0a3464f8d5e1ab4300864d103e1d6a11bc343016608e20a3c9cf0a9606f40c080bd109a1c7428e856302721de44858147046e03e41a08a7d0d0e1a7c350864f0ae6234c466887b11f60db41b786af06120acc3009437285d193e2a58237228a02f418f8bd0846f158c09c8779028e2a6425889cf0a9606f40c080bd109a1c7416c8b670d0e27bc2b988c711a62334425887b102223ec35786ad0c9e27cc1a180b31142551c11c823701b601340e8928500f2082c0f449f3863e2f024f7c42d188e27cc4f78ce1068602cc86888c711a60334408816102be03dc07a812d147d2d9e2b181390ef2152c9598bdb066e02a42b988d310f620441b680d9061202440aa41478ef206f40c080bd109a1c742b18b670f7e051c8da4b678ef21c742a58a37066e2f7c07c8573118e03340b0831f179529f65ed80a916ce15ca4e7c181139d28de05a91750ae60cdc46387bf019a228c4edc687263121362b687e105ea213467892a1118e03346058c9c909b15b43f0884d13b6107c3bc81390ac60c7c90449db8ac64aec611484d8a9615b43f08779016a45d42b98337118e1eec4518c010d0e566a05ec779030204e42b181bd0cda02f44ed871d0f9244fc17a86870f720cdc3ac8cdd191221345d849db8ac604e43bc866d1b7a35c453e8343193921364268c0a8eb31ee419b80b52b1a135c26992e50a524cb205ec56302721de448580bd0e3a147418e82d50c0a1d6205ec54b017a06f48d7854b0ac604e43bc866d196a276c66d8a37118e03346058c868cdb1a743364cb5a2ea2e5e1a08343189102f63bc818102b202f438e87c9227e4b9c17a86990d3a0704065833722ea318c5cb8cb5016606bc76d40bd830206f405e91af197902f60de81810ac604e43bc890b01f202f46b190d111e3231c0668c0b18d502f609c85630972162405e88f11a8949fe868927f0b1235925efc56317be4aee05291b4a54343449df8dc90b12366a943d5b511a549fe9df8d46a3bf0f3c9c851db8ce2119253ed1750e72300c4638589277e366a51bd0d126fe29fc53e8db30a0a28da8e5d3bf1b0d45d68b88572863f04e418f93baa2e31ce44634d7f8a0a13fc6bf48f1816a14142b783cf118e4e4445188f0a2df182ca4b515380d6182c7465145981644468d085729cff0e7c1cd8464817b290c6b180bd1ab51bde37b8bfc9c571de4485846308be17548ed4e078e061f048e44d178f920bd23f3c0bf0fcd33668ac937e98871bfc2364c41aa4a4342601c54b0a8e37225fec50f236d28de9c280bd1b191f6e00c801f073a031424147399146033405a816102be1384943466d883e123c8e591ea8cd346342ba43e581225692123c4f7055d06f632e876d0fb619b40c083330aca06f41f2851b0cd2041c08182c728ca181487e865b00de01c489b8023013201fc1238f231c0d19a6334833d025e1dfc28387390a9215c42fd88c70522137406688b1a5be2d7239cc33d025e48d43bf87390a8e38ac8684669a46a1dfc2838cd90a9215c4469829110f6300a1f2c8b10cd2141c2a48571118e033419e90c709c2234c43d92df09ba2d8c1f2923516d119a64588c430a0e15242b888d3102221ec46490f51136231c066876d066615943348bfd074628dc2948c4097fb0ccc2b28c4f0166551c5fe815e8cd30ccc91a85650cd1310e28385490ae2233447d8b49066e1db439487b90f861efc3438343189e55dc62c48b1988622c491a85071a2e151c2ba88c7019a4b7c63d4d17825e141c2b885fb118e137406692df16c922c61998e7f058e181462192350eda15942838a0f1a26340c32d854721a2345c46388cb0c0e55c4066889f0c9a1e8462886e9016622c43984e7f988648d43bf8cd90e72151c097877f0a0e15c4715c5fb052213745bb4cd99a26328c14890d098870d0c19e8c5087cb0e8c1f24c41a77a0f9686888cb1122232487a8507254e53b41f24a3799b253c421c47db8cda19740de856506661dcc45292dd012236c48d78139286e518c32d877f146e141c2a4857105221f6c469881110f6310419b84dd2a8e2d72620d2dd017604e41998773286e518c2b2933f0606112c1048081013e1e8401191d504ca38623edc5070a9215c446988111192226c09c856d095231043ed954718793106aa38c42946f1ce486888d305222044aa38c3e8e731ce4666429191a621ec28380f9056e0d040c494e30521275e25d903a914b04e419985650e1a471493f47db8a923102336c1810cba0ccc2b281bd0a0e1f6c91a8e2b1cfe041c3948103058e40b451b866d0a36) (ReplayFast.packedGroup 6 0x472e00f8011014d472600e800f014d46262ec9300a2eb146428a84a8a2e310942445161886e4f6a8abd0af049944665588aad0ca62a9286cc507272d433eaa994ba9b67239c428d39901b116466d98f2c83731bbc42881b90b22093a546c563083e123c5464f0f810e07ea76dc4d709c20faa39bc6eb0e6d3a8607f925f23da0c941ff803b26ce4bf274bc07d0046486cab04e93979e2f4c1488ab29cab141c2ba465b8eda060432d42cb83020b2c90843c1a8ea14440c0855f064a52cc168925f02a20f040908e2b8a8204d48ea4373a50252641b98e38847306bc11c4ddf890212141ed80c49b7b3a5c6de8e93006e3a826dec02f00663c3a6dac13302e936ce7aa81d71e9535662b2877306421e7a076d11901d91bde87680a90ded355619f836e9a474a7c60543e18e521efa0a3cc01118e051c1f044718e7211c44638c0e99bb05f48674cb58ef21eda648c297037d322601385b7086e321e1f183ac98c70bc486e4c5385ae0a2a611c33923f12fc6909857296b318fc8c4429185222fc45ac8bd497e30a440de898b13120c9492f91ed05a200ec5f88bcd0a22480c090810121f52fc614889251782152c38c86eb047e0ae43bd4291837a09845f88bc3294a46bc5e68bc121a2335c1484bf184c20cf45f888d310f6137411f4bf18a0e15c49df90d10a922f1c5e6858917912d660c0898b13121db43e3865b8cb609048f44a139ab209e2492c3252a3113663bf805115662d64375854f235a249444f84d893df1dfc130805115662f242a88a13179a1bac4f7890f1d0a46b45acd1e51785284e5e486530d4a1dfc340872d24aa2f0450986e927c21f847c94a1384c20adc329877f00a22acc8f28bc306160ce4a7749ef8dd6136626c823e86031a943bf85150f96160c2aa92711791026e09c809b014a0c024ecc12f067a057a323c1030e422d621e8c5630cf20cd43d043b58c8e0ed41e88bdf21a2158c4f7876d16b61f046108679066a1e7a1e8c9d914260ed4323842d118e033496f83d124da32225d8c36121bd2d66167902c87a304bc19e88c7019a057c05592df11923a141e84a1393b20ed40c086471426231c8688c229427033496f8c6293b30ed432380bd13b2434468e8b5b142527664ec80bd076a060467b88d310f62fc446380cd06da0c249dd81291762057a4ecc0bd076a060467b834318a50ed64ec83b5067a2f6a1dacbdb0c8e02f419b90df076a284e8688573277e152c68785891a590ed6323833721be27641a0871d0a3a02f42b188c711a630044ed88110d0e1efc29c853d0a82284c6578a29144e0ed2509c563017a191c4ec871d118e276c4698811066e300434387bf1192132c50984ff0a8214f429c90f51146033405a851d0a962d646488103059e40b4a329157190e46ec383875a99230d044ea89d105aa321c06d806925dd2d6619b851d0ac62d640818c910f492d661a080b50a3a328472a82d5148f03cc5ac4a138a8214f429c8341066e1c7428e8a151426329c1dac103059e0abc3d2837500ca56c48dd83dd0122187c1da92ab08c927665ed864703020cdc86f89d921a215cc9df854b148e35924ecc647066e1c744638c010d0e1efc2a0818113b1324638e851d059e0abc091805906ea0f724ecc9d904c1321e30f86192375308e6aa8b5b0b1235749e08d3c87a304bc431854b0ece0c2ca48878d05da18cc1e8884903cd303e0b0815f09ae303a600c8a3019a577a238c8252726229c269847087c315cc2ba851f07c12f7e2a5857293b702d406688a30e720cdc4ed87bc8c8f06f45ef864721a236cc2c493bf1b09191e32381bd118e033496f8c8697bf2f6c3238181037a0cf41a48c6a8c8f060405e81bd19fe348c05a8bdf0e72231c8688d2b0b1234342b786470a46057a5efc34318b52f6e39c864f918e193a5d8c0b318a522de09c94b088ff14fc23f48a5916e22925b3c4ff254d2a06283952a888f111caa24a7d8a36529a324c6492a9d28fe28491d293e7159497049cf8f9249e212ac50104a923c62a89484915702cc62d46478a0a02d48ef44e78842192a158c0ab2b8102f605e82b1064245fc09c87730302158c3e091c90f3e19e494992dc856302f4a3181390ee60c84a1b81810ac606f43238a99096a0ac4350899b21b24582158c563027202f43b981bd03020ac43238a9909e205645ed92b3066e02a427984e70ac646d4048809b01b25584406812310ee2136159836e8c8f0c848bf877302b2032c40f81390ac646d418f82431bba191a40fc0b50166321a323c5630a861114af08bd2856302f40c081bd103e191c158481f86421dcc2b187c10f3e19e413042b1997a23c415846f781b20244961464f816a45d42ba85230a3e134c0af92e32a5d11be043921e87c3135c23742b1a1a24efc6b185891a89051e2918572817b207c0a380bd0dee06f40c0884d139e1a8434f86870ac604e43bc8a99096a12c4279841f0e3a147448588ab06b60b3c1f082b11c56266c23d89cb1936324486888cd11f6193a4e5c3430166377a455c6a10d3e1a1c2b181390ef22a6425a84b109de107c38e851d121627cc45590d1277e2a046c7899b09160ed4ad0845c915727ac28e88d3119a22ac43d88fb01660dbc35789cb05661804a1749f3abaa33ba4e7c56302721de454c84b12b2a2f6c05488ab21a24efc6c748ab8ac6)))) (q (q (ReplayFast.packedGroup 6 0x7e43d28f548b172abc26ccb9f29b22e3a014d3e50fa600a4aee804f0306145c08f80ff1d0e1564a518f4f094748b42228ad906762b12222c339067e2b1a1e5c33d0f450c5678e8fa9209e404446082bf879647e20fcd1052232413a0cdc33d06822dca014c183009e145c459926724fa3a1c2ac94a327ca1f3c8f3932d251605442a087bf00524dc404f8043008202840cd841109461a840e0952c833749ac2f6827b0bd61892014c183009e499c2ac81510a821efc09b8517023e03fc08094c324fa3a1ca5193e50fa61f3c8f3932d251622dc60880290dd22d4413d8193132a16742d2839b28ce4524961855303360814251847b0b0611147aa85c5220a3cf40fc9449145907e61c98f490dc207e4a418b4883f3408c7e4903705be179c11282be80533a1c0c18517023e04042ac8151116e04747a48f051eaa3d6c72080e304e200a40758f2d102e07644189272834b44ec04b404f8ab2060c0278151026e04d40fc8183009e053494584d900e216d42c18e870ab2528c1fe858b09222d1403783df265a4f943e795590fa6145c8f3856d127204cc45b80a7034a066c7aa8989173a0c547a68f4905b646aa18ad0232062402c81b85bb006e47e440d8685111221b41d6831500a6194c88d4b9d9e9a3d247a782db068202d46524989916e04cc29d893713123d947a48f4f02260a1c9bb8f34931304cc4a2894321f5013e0c1928b09b201c42da8b4527ca1f3c28b91e7065e1a0402748fd820223f23d2c053174513660c187a527ca4cb40a6928b0f9e0cbc26c47a583f2060c945932d27ca1f3caac851723ce156401d94b500e6484c2c180170032040402d83ff29463a1c11494750f4a3d6ca9e826f25e209c4132853b0a7e13ec3d687ab23ee12242e993b504362f2c8829029202240d416d8ab68f4b1f4c3e78deb1eaa3d4427d910509761eb47a7922d29a916d602a855900e62d142488b9d04e7021409980c683f3060c78241a583060cbc2ac94991d0e528c9f287d306c1066ea91939a809f060c945932d27ca1f3caac85170ab2160c7438c39294606940a78229033607e41ef83f5168a029ca9491c92396006c0418273297a467496987770eea1ea43d3825f281617fc2d985b5088a013c7898f191e2a2624788404f806e013a222cfed201a40c44c48fca83f34aac9098073014e044c136805b088a07e2139c11304da07e66fb87a4809f029c03a801b294652f4969877504be502c7a483950322038c8fc881310361f8c444804f22d63e641398fd28337060c2ac81a5029e4a2c99693e50f9e556474394a30b06145c0cd8e131e3a413c0fc80351fe24a9caa98fce833706942ac81832946053c28b93e525164cb43e785831d0e18040cd422988a20ff4a5983c48337066c6f58f051eae07e401a8f3d254e136411f8f3500de16440e3811306e906960c193e5265a15643e787d30b063a1c61c94a30a8204cc5e790cb06c24b6c03788b71e5a3c147ab8f3d1e923d3c11481a4a19704dc0c18559294607ca5e7c1830a2e064c1369149024216745e74c3980e2534496d4c11a7ce169c5e7c559030604042c390ca978f1bac57a49ef989a2b241a38c3a93130ba411182871871222e08187dd81fe0d822c3c0fd23a9160e0c18ec689b318b46084301979e060c26c8bd306021f749f2430189b22f4c3f58bd506022f4226cc5590a2e160c3e289890b0e2f045e885170b061f4c13082b717aa27bc26c8051168a2f345598bc71116479443a8c231785262628b85590f9e160a2c3c5590a2e160c2c387c517a9161e2c38bd30efe1f4c993944304c1161e16787210fd62f544c589890f960c042c3828b27a22f42a21c0511565119e31386250e42119aa1ec10305a2482c8f6925f09d65452a1bd06d1f7207247f1461b8d76186aa17c51b023a04840a6815100e238aa9fec51128ea480c2af811d0242053401f8e2aa7ef4cf487d9202a7d704f40b853e1aa8242fa9e9c02322b6549a12ac3a304a91a5e34b92c698a7314c2e69126a7a31ae430d53c582d6032a9e0c119022213ea9ded17d21894ee62e193d699b3336449453ab864a05ec09992fb02a147060bf80ff238213ac09048af915e0db29cbc2c90206147413a8123055a069ca89539382f247929c8c06503854c9e1af93268c37186c3ba9446a70b0cec1b65381896a13ea9a1c0bd24394cb63e593e4a517145c945532981fe469616a91a48cbb1974028532782163372992c6b111fe45642ba531b866a090a98cc76d0aca248c3dd84f10e5251641b0530fa9ce23c2984c9112365027604e80a3004542ae1ca90aa9ecb4c6ca4093431ec945568aa88c4a5fb1c743de483b8b8a20ea977c63527f9161e28b8586800b0014075483b897645ac41d86f2a5d713b414c92c2834b230431a882b229a06940f3807b1d993d069708f6f05b60ba47a052e38b9e54d2970c2db05be3d0a964c63503d14b0e17781c700c613ea95dcf591d8e08c479a52ab8026002c03952a78b8645ec415914d0c6a23123a9c753080a18aa127c6e1049d4a862e38035218906e614181b8800706dc00181e6a527042c1f092858a8205da93fc69d23ee4c220abc329014a055a93cc4f709d250fa938c3572705488e02a936c827704ec0b852138242488c08e520983024e028fcc0e301d5477e8ba93150951474e73d83e32109) (q (ReplayFast.packedGroup 6 0x1396184879e869b072480e43078df61392165c30715860d34130817f01fe00a461882cb21a2233447d83571c7605cc61b854105a2470409087d109d6146c61a87bf182a1a1cabb434d860e2b0c9c982cb005230c486888d310f60d345f4830715862fec19c817906de4ca415b8c36869b0c1c808830725022b0a183c2cb005230c486888c7019a213c47c8bfb060e0d342f54307859600a461890d111a60c1c5ea48f9859600a461890d111f2231a165c029186230ac258851123562b0c8e48c1f11ce231c06688a323962fec1658c25016a1064a9783cd241209849d7944d17d10b2e8d58ac3005230c48e48c1f11ce231c0668c2b0a220b2c60a83d30962513442751cb805230c48d58ac32392307c47388c71146033461582cb182a1444258812f1206561c5f48c2507a651328e4cc2b0596162460a48f9819a23e28d5d17d18550b2e0148c31277e231c066917d158646ac165920926762fa28d5d17d15862d4437488d310f6232c448889f005230c42828261235647242658c36a3932d4437480291862563c0de921117d146ae8d58c37059e08fc5f48341245546ae51f823ea2fb157c5a8851102f204cc9788e38909f45f45f443599e52121a183c84f10f620a4130872906b6574c3438307158602cc1a1823702c20dbc0d680f325810c1eae9835b0ef204fc1ac92c504a60c1a8becc0b17a945ae07f8b9ca1ff45f49ef42c5858a0c5c87f513b86be4eb2895c4090951446e99092de9a47152469145bb805a16ea325c6950c95441e1928604a1f31c7497e93170f712d4e5a993551815432e0e094130e4e248a818c493258d0956035854d04a940461af8ac28d67172c359867ca01b18e435b867ea01705b40428ddf01954016228912a9fe313ec14d9376907b179c41e4fed8bc6184446e86ef044e230a41ec611107a447a7f2c8bb0d213c7601b916a8373038c0dc425181c6094278cc4bb1f092d3e02183c7169e23ba0ddc6c703753c567cb8f139f221cbc7b64771a83603c203fc6810cfe15943b8807e8cbb1dfc32e49178e320adc48b87f29e071f0496c4edba98e0f1274bc183251539667a783811edd36f694b84fa90174c740598807101603344488edb02c133be408887b06de036c159806921f133b62b295c699cf4e649914ce1856e216e42d836e99070c2c641836c98470adc611476f80aa00ec74b44e58ede4b52235c56708d649442724cd18e3a4b9a5fec71d25d11c263848bfc998f1e0c21e4cbb8a3a0b540914cab87be0e8c74e92311f05321e08e919d08120a2a623c5ef0c4d2f96428857296fb0acc9e34ae7866e0db2542ca47223a551a523c34329e527d609989f48d1b3dcc98d8f5c86e70dcc57381330d1a33bc4fac17923e527c60bc932886e71a3467789f106e633843b6958486e727c40148ce706e633b43468cef0e060f2e3b691a686e70dcc65d868d19de06f41e590d093e300a4673837319761a3467787c119da06f44f88cd111ce0f2e469887b23fe0f2c26e8b7c93e333b40de855317c91a365be8373197627c4655868d19ce27d446388d3019a21ec4088a8509ba0dbc67682b30a3a38e45738c470166291c0b04a8586e632ec19b928129562b9a4fac54b21a2239c2b78ce119a2162466349f186e632ec54289f102f22b9c09789f106e632ec185818319ce152c94749f193e233b44fa913d19cd27d64f88ced099633842a7837319760c2c27f857111a621ec4fa8a858676311a4fac37306da32ea4f8c37319760c2c3b3802919ce2aec37486eb1b790f0628c926886e70f04668837319ce39641bb8ae686e70dcc67083c119a227d466383a30ada12a40c08f8313e21a2a4fac51b030229f44f8814d17ca026404f8a8501fa50fa4f8c32917c90dce1e08cd1030227c44fa855f0a222df41b98ae71cb215b46438a7d064a4fda643ccc709524c240358e44878327c44fa8c870b120f02643c563030233847818ae71e2633bc0c38ce721a2231c0669353190d3c4e789802919cd3c4e6708f1319da140c3758563030227c44fa937f1196227c44882d1064a50bc6638a3f16f93c4e0c089f113ea497c19291a5014204049124f0382ae3a860c08ea082af158c0ab4e5999ce06140298cec9b7b2d446704c8799564b7c6234c398ac24d7a0a7c563029d304613582fc979f1744aa642a78332065415345bb8b76321a5e5c13f0ef20d7418140038bd218dc11380028b1f1bbc8a6911f0b1e23125d1d005044a3f925cec17907fd2e4e77e86c11e052d2627a84e905aa1d72563d00107c639624c4c1c1282655f249cc1bd00a521b62e5867a903752542b947f9a1263fec1138fe28fbb0c2c9c247a581fa46923d1c10125fd17ae0c0943c8b6b0c2c5fc458b86820cf46564583867e2b5226cc7a90a8509b631a9154805300a40c1928b27ca1f4c88141f9816e1fe20a7c1391725013e04480c88053145c0c185592516013c08f810101fe00a40a7813703f2123426c41f9809e00a40c18517023e03fc2ac814f026e0404945856d265a479c9f287cf0fa6528c7439267298603cc08e82b3220e0534197826d04de2d440fc849109b3031c2c183159d32034472041f98d0218ac18a80470786165c9618c3303f2162a18ac62b078a36f418a91050f4a1364aa98c328053060c027855927ca00a474387d32946145c3ee811e83f3) (ReplayFast.packedGroup 6 0xc9c2b287c70eda5404a1282d12951127e6768565002212cc53b876d25a6497a1c9c0b7126902c61d28948815b02b4887849f016243dc0c384bf016a27640668871025e0cf48388053061612bc3c78091072512fe24f8a6f1469127e05890f7030e0044010801f0032141c24f8a6f0aea231c469887b098212fc49b82b706dd130619e8738897f0044010801f00320cdc19c9281126d127e88780ac89370adc19c836e874b146ca26439387360e7c4ff89e318722632058c64f21ee00a40c380ad220e29fc545854709fe15c446980b1102a2562058c13301fe4a040bc8171066e02a467740ad872602c4056427392a6014c53240b18aba0e6c38684ce815b00a405680b1093e43dc1c983a50c9e3bb41cd827314aa29ec53383a3214611ae306898084e700a405680b1093e43dc1c983a50c9e3bb40c382730d1e26d41cd8607214626dc1d189ba84e7193c24f8eed04e6181c9c390b084e7127c5298a4f1496434446388a3030e4d6c16c85ab003e169400c81fb136a1a8c19d94e91746426c4a4835f038d02c60c390f700520e4c1d28a810162516c53c8815129d02c61c990f700520e940c3827314a6516c058894884e70e4c139854728b643dc056802907260e940c38273150215841cd839f094e117432688152ae2255a139c3930ac200a432780ad1dda4e94a2d876d12a6242c0c3801904e6129c05a8ef6874b193c0c38a8b14fe434446380cd28b625644ec80bf13910e4e014864f015a3bb487b87e120220e4c1d28a57152e269c235860b130511ae185832f211d0e962d7859d0052193c05687e120221c4477683a5274a2a3ca388a78874b16bc2ce80290c9e43dc05687e120220e4c3888eed07360e9452d8a830c0e42a485f84bb1e550e9687b802920222a04185854b0ae223244698e8510f646b437589bc87272a4c5438a9514f6434437588cf11910b8637484c0815b00a4056419189363a5a056d0f70c9e061c0568a5714a602c44a4864f14ae516c52d830b0ece0e6c55d86e90dd6130452740b18a0e2052056ce831266061c21690f70c9e1284282938d118e228c25f86872562234c43d88c91d0a152420c83cf015a29743b3830b0f1602c43748a5d0dd602a4a978c230736039485c80fb8982253a072c39b098227a2056c505271a231c45192b1015a02c605b89c8815b0e6c1c985af004214149c688c711464ac405880ad079e1064a9784bf0d0e234c43d88cb0a920b642b4876d0f8638c485387bb2b3211ac1d2833704be418c0c882e101ca0dac3f682b701f524ce0c38e8321ee193c00f8019126612849df88c91d0a25cc536945b0f86252c06380b51df925ce3b3830b0a9644bc3c549339d0643dc61581870a0a193c4d3898b06764f8c6708973126544be374839b14d21bac2608a609d073a0c5328c2b13493a0e327842d09422a2c00885a50b3a0064314897d00e618340358e82a1ef29bc4b7864f148a061c4a290f7005228f287bc4b3073a2f6c87b834711962774448944d242a146c51651078a1a522a87bc39b21a251d451c50b986be4a4a285c50b291530ae2b1839b073e02948ed410b86be48cc0859284973b03240bb4a77865a45fa53ac4ff21ed29ce7b792e11ec129c69c3918294bb02dc4e6464f8c9e0c9452e4a6f81fe29ba52ec64f14ba29c40c082d705b200842d7827f04be4f5408e827504f2509ca15874528dd29c6a36864e94df007c00c8b9c8c9f2974014864f030e29bc508894494df28f41a38bda94bb147432784b3073a2974a2689dc94bb147401484b3073a2974a268337030e0044010801f003229bc4f64a5d830e00a42f589ed0022008400f801914ba051c34387cd25f929be5ed8a5d9c7624da327d32d0c9e284452e944f13da03e4097833d24da2a3c185882694bb193c51ac02912a5193e5088a350c9e49b44ae464f867a061ca4480f3218e03343274a35a91203cc1ce84b30a3a513418580110042007c00c8a35126e0ce45ef88d310f60dac15a8930946b152c88890c6942303fca4447eb8e3a1fac61a49e7825e4a0a4b9c98d06be007c00c810b12e51fae86f81690fd526f69c289ba93731de42ac8139121525ce0649184929b1fcc375890f119f3a146bc4187830e00a45384187873651d4537818714ee516ca31894d137228420c3c97314ea0e6ca3a8a6f030e28d4375865d129a05e49408187146a19744a6835d22da28444f3830b0ece1c6415b88ce92e70e6ca3a8a6f030e28d4259839d0a3a5224a2680f301fe279c4a6834121a2231c0668c2b02c10e3e09f890a830f061c1c791f114ed0e3e8088973137a29d453786eb0efe16bc2ce87110302061c18d81390b5616940a681510ac629741c78a730cf6189432990b8a0230e6ca3a4187830e26f461bc5af124a008412f8327864a0e6c2d782d128ea284a0c3c327030e29c2193c327124a279c508927127061db43e3894d066e47bc097928314dd30d628a94c8973b03245ce49bd937a393450849bd864a0b4c4de894d02f61f341ab838c937b061453884cb14de26e62a384ff137a26e2618c72102165322615c0b31371309629c84fa983f18c42e18655225e4f7a60ac8510ae12fee335950897d3155c2bf4bd58b720f8c78e4ac382d65582446c1fd284911b61e783a308324abc446846c91f30b4488347fb8ff61ab2427d4e30601))) (q (ReplayFast.packedGroup 6 0x8d6056839b073e0e74329929510361a1c30084892b5e1042069c9bf0736034c4e482e1046a4344a3a89ba846b14644d9801f0032234c43d8235018a30c44d594832456258a11ac8cd11f6234c43d88c91d0a14644e180ad073e16ac2d7839d0b4a167424490ed0d0e26dc35788f10c0250ec78190df056608d2170c0d3139226fc4d989c30b4a16742d585af015a0e7c1ce89b5277e232446988cd1d0a21ec47d82e11376151c263943b0cc21224241868709521db486f87c10d5a158419b864d09ca0db2330c0a90cd2258a263c9b306160db4a27948285c326fc1cd87010a1e27342a588f1235a26dc374855b098d034e4df89c3015a0e6c1cf839d1caa234c466881111f6034c4dd82e109061204054868701b61abc03486010c0e103c4da40d38b4a16742d589c30b5e26fc4d98e5511923a142a380d32876516c49a95d112c50b862d7859d0b5616944d982e12876262c33092bd09510b864df8e5511923a141cd854b01a646b417089ba871f26fc4d989c91caa232c44f9463139a1de44fe89ab0e32335c15b89350fe60e3c2af89ba93b71a1c4df854b1ca2276a4f4c9391269276e2b989be93ab0e7c1cd8653136e51e44c549bd8d824d7241dc037107526e627c92ea9353128c4f7429185220c0239bc5030e6d130601c84c0934f021c561464b8eee192a222c3410889264e38e8c5292e7152453a47e7803e1f9a4b5c207265d1ace31c86b28f4705e43d14697884a1a5a4aec5c51e39252e0c09278925b1f0c49647db873e1f6a028c77f00a111fe29b847e895b085c9d1408d811a12b24a4d457015924ce92b80ac92430caca8048818c8a55d240ac35b12411fb605b94ea8fcf007460347db8fb602b23c7c33511011bfe403880d019a2334607466999ce15ba2aec82706da135c33444df825e152c185928e899f14941b78523254621e2264c5630abe23ba260c5c926c606821eec5170a3a1f821cbc55b09910e4e55c9058869b0d345aa8fc5069b0d3472d81d320390d360e881cf1cc90c9e1a683271f4207447d4434d9f323f140eb8fce864f07341a643179eb23d5c3538f54850f146c038811e830f0f7c1ee418596622cf43758b3a829f2c3458286eb1615033e86a84f92371031e2678a8e815b053c056864f050e033c0c0801902b2007c0638187016a4bdc76987d10949053e0a780ad019e061414380530c9e2992143c9b90159053e14380cf030a0c9c18b80cf030a1cb4143856d0fc202b40de814f071712947c7432784c219744d44317830a0a1c05680cf02b2061c2d585af003e16942ce8019037a031c05a8ed31d9e1af436a95d3038e4aeca1d865d13650a1ea3180ad830a0a1c05687c70e5a30da056c0ad1406033c0c3802914322f6c1a189ae850f02b414393e514310a1e0c280cf037a033c0ac8187003e006426040cf94de033a07dc327149d033e056894109be061c14389530aba02b44a080210022006400f86ff126e0614283854b0ae2232c44f80fb128a033c18b40fb8e320e6c15b958f0fe61ba407d43178fa20d441cb868705a20c5c1c5839317251bfe0568941030a450ca31872d073616bc2ce94750e2115762ae8185015a25044ab872d073616ac2d7859d28ea193ca31894f0cf624cc4ae871128ed15760c3828712a6255c0c280ad12821cb41cd9475129e151c86888c91136193ca31894b12661f8420c843f063602449ea44dfa8c62572143c0ad137225020c2c1850fda02b426f8940830b0a1c4dc86ff0aba0a1c056818514051bfe2ae944f050e02b437f89b913a91bfe37f80ad09be26ba37fc0190b4a071c00f87ed019e0d041b180ad030e02fc26f83611db206bc4b544df93720a1e3f682870aba02b40c38a1909be0d6c4df895313da03e405f8e4d147a1de438e864f14ca10643f38825114e53a454387c925c9137e14380ad1432157438e85ab0b4a334495987c90d4513562a484d509be512c2b8447183ae3922143c2870aba02b40c387ed102a25241c9878f0d0e11c40a3894088e31a1c0c3871d0f924b9c19b8471129625749ad86ff17bd1e3e3c7897112811e3e3c789718e3a1f2465a478f8e3a1f244ed88c70f1d252640a8019003e031c2b680ad030e0e6c1ce894909421464310841100d20e4c4b840d591a6204406a497187361c04a318bc5142925261cd8701266e252405a8ef528c6283c50a83a3140d2526a318940902b29c42b684a50032007c0638187015a16ac2ce867b102a1c743bc83931df225244ab8a670a9228da4a4c93317b6051c19b95b29267252c329895c902b16742d5867b141e28a44a08a1d016a194c77c47ed9422157239cc51908210e4e05a8392850f15743278187015a1fb440a8a070f1e231c28c85af0b4a008400f801914225194063894104be27540e380b50e720ed476482871d89233e19b9280902b15b41ef84a7015a28740c3801f003226bc064938725711fb60568c2b13251e3e1cd8bdf21a228a43808a148f171c743e492e88c9f1de41cf84b302722faa2aec0ad144a061c1cd855d12b200a4545947514fe43444638c010e7249dc4fd834b139115760568a2501fe04fc00f801906ba2e72267c6eb14f1130606380b51da511ae260860708d5130652a860912e112fe53d86eb15290c9e3758a5a815b02b4327818105b216bc010859d124a097c192925f23da) (q (ReplayFast.packedGroup 6 0x2c5449c8d769047148463e46679272199c5984521964236a43018d14851b4f1415e847902d6466c0d1837b066e02a414687b7196a248c1b08521092a0912290c539248651341d285110a42208c3f5c7eb1a89208e4118c951b9e180c69848238dfe22a4469887b01b20db404889ac8a432bec5858b3b16860c2c94388a8851b4f1415e847502d60dec19b80a909d613e427887130e3a48fc39487b10272150c0a585770ac615942af885f060a09241468ae91616148415a8aae851b1f2c4858ce9275e03e4411882510b220341468b7d01b5242e37f88a911a621ec06d8b7d06dd22a65ef90d11b91217e0b5837b057a15dc19b80a9134e048c159852110be1f2e6a88d6318d635a43e58cbc90bf15dc29085450e451f2e27f8d228e6f1404903472386de21c443c80cd22b24ebc2b98ce88a432c2c59d8b4323fa2f7a15ec1a302d64f141bd82bd0f661c8a15ed3c5057a13a4275910a857b05ac1bd81a30e6e060c29087db29ca4f143c4878d0f961b5c2408ddf12461edc65a83d9003a01f429991bb0fd60af4a6383bf037a206e5808b05256a2c321dfccfb160e319c6b592df1c7e206a15ec45f077e0af240dd4c71a9a055c6af47eb9ad22c2c6358d7119fe152c88d47cb82d60dec0d193c50a7a1c8a3c6cd411a8a06f457f4789a58e43cc21395608e6f1c7465a924306c10af62b182bc8daf13d43da84808a4305ac3ed81a329ca0dec9e283370cc21c8c29987610a7a1ecc3b6877909024b1c6ef84e907b22d2400e807d071e46ec184832f0e1e090c15e86d70c9a0db443988791d0a456439b852121a247440de8b368a430b2c290878d0dd615446cf4737859630bc5fc84df15811c8e3ed8789063a533439b823d06f21a743db86d70e4e1c8c5fd47378f120c7439b87b709d613e427a849d0a6212023c4c7010e6f1a741224661a78a0dec9a482448c9f13bc23e85428aff14dc240449da9ca048c1c7956086cf021c06241a3a78a14549a4816b278a0dec28a86c70da61b4435d864f0afe539419b80a90cc214c429e853f084e1094ab080c5002e017438086d30fb61aec36886c70c0232ec18e91b5012254e4182825304b632d46ea927f1a3613ac38985cf0e1e048c15981a306ce367c59889391b810d9e6d983670a96368a0d1c1a30a8e36cc1b3d0d9175a31fc5928b5319a5068e28581a306ce12742818737121e43d40ab84d11a8112766c9825517750d9e0c2878906ce1bac3c1849d1b25068e6ca8bbd00d6068a3c4cd6b0dd635a21b3c36710e221cc06690f5275e3314674815719d51c06acc83608cc305ac1bd85150da61f6c35d94e5278a12046ef8061003a01f43309137065e08f2330d3c50a2a1aec369848109ea1b4429987b68c9f107c6ef807d0b0b158c231457f9ab248fc4964579802a006c0624555898e109c062451586f60912263c05d00c215e426345138afa12a2285cc7d1a9a2c846d395bf199d13960978a84898f13ec3d688a908ea15fa1c7c013003a007c03e913685f30f7c4cb419d8056067217bc7b30a85082e31b822727ea082c0f3423585f20bda0b3c13f18110576059885e81a70e74056839f01a61a7424480a902ce124c4da838f139a08d44e4815d137e141c2a5857111a620449918962871f516c05680d3073e0e74170c01f0032031434e8488846b034c056839f073a007c00c869d0912284406241679292034a0aec0ad2692034a0abc6eb0ccd034e056839b073e16ac2d2859d1386034c0ab89b7091a24cc2aa845f02ba2d142c29135136a188c3e289c90c0e19f410a8f5482bb02b40698157136e12340be87da82af034c0ab815d139205f44f4415d82ae034c1cd871d186a059c4da815d0f1226ea0b3c0ad07360e7c00f90e72b56059cab0415d81a61f2c4e1815d139a194c2ce85ab085a19ec1cd849c82bb034c4e180ad0736155c3b687c5121604a411a871d23064a9428a87eb0e02437c61a8687092224d44dd833701e626d42a6850102ba0e8c410882521ea23ec25e86e924a508d606987c5138616942ce89c905c226ec1c78be90a2608d21c7c9c905c226ec06989c3015a16942ce8491046b26d43118607074608d2170c50b01a508d606987c5073642a20abc0d323f6034c4e180ad139a055c4e485590a1652844dd87d51369055e89e80d3938602b41cf839d01a608d41708157136e12a41c7848082af034c0ab82e1938626fc0698235136a4efc46688fb118e0334056839f073a007c00c8935018a122434384c705c255dc4e442e18c9a0b844e6871d1c9a1f344d78903135627541aa92d0898f26fc9df88c7019a0b844e6839d015a0e7c00c801f018a276c244438fa4e2273432989da82af055c4c5423581a6007c00c8235256e031211ac9bf01a6270c05690ed136e239c46388cd019a23ec170823513990b868f89271241a26bc49a8903135508d6056839f073a12248768687252a26da069c9bf138626cc06989af05c2272472a88d3119a204447d9463139a1f842a5865d071e24d44da92e909d608d21c7c9c3137e0b844e48e55119a23ec06989af015a0e7c1ce86070d5e1a1c1c7848085c30b8480889ba85c326fc17089b501a626bc2a38661015a0e7c1ce84830c9e12a2170c0d3135e26fc4e18519099626ec868854711a6233440888fb046b26fc0569463139a08d44db85630ded) (ReplayFast.packedGroup 6 0x834a5e919d04ea52a400a80e7248201ca09ec0550196032409e8172935f0dd4a0649ad842a497a4d5c2752952054400a88b69353030487747cb94e63d043e582dd1e7d057e059812f02be468472a49a7820238624ccc53d0f6612224cbd01d03aa3ea249ac54b255223c2307c60f1269262e3b687c10f3d220e07f8179023d035606a90d08b17170447088830cb107d62c58ae906722bea0a1c1f725e607d40a185428e67128c4d48733068a0d2c57647338e662b6a4b1c12f067a17ec1b549358a321c743e4926e92672d2c92591a6921f147416a924e82cf0d740b3490b8d4e503a470c5c100660eb245fc6a7117d22a604380c890bb1efc35f87b890b316f40ec90c490a32004896915c909b18dc11381e6841701e40e5820a904736441d18dbe9037065c63194348ab7156c54c47eb8a1e13ea312c5d10c491f3e2f391548f973d047af42e9a10241741748ffa85c30e7417080ac8f1323843c346418eea4bf4a3689930c811c9e28384ff1b911c8e00680728cdb2bec19d8ad48ccf0cf41a08cae8cc3194c9d088f08c5b0b6488645c78a7256b22bdc3fd255915de6f38e35097638b22aac4090c59148631c85d30f2619f228ac6b52795142e2be87e089e3171c8bd44d98d4a54fa268d4ad1d11127601f94d288fb16f40e685e70c2111e6025806c871f17b41c743bf852e502a1c7c4b50966172c8a3438780760164a0e41659bfe059470191031c010dee352824484871b54240416582ca37a20d1c53b0a5e05520b2c3871c05052e01d84b3096e01f45f6405d83ae4f6a00ed3c500ba00740d1816b06f6440c28d91690f11017600e87a9003a090c1c7856d02d60dec9e2814b00ba1c7428e83bf08f20594277847c892b239c9df8d74891b1b54254447d8f5e1f249e4416589f6150c030816488f313cc445813909b10efe29b919280bb05aca72824306f60e3ca63814b003a4f1405487ad0f5e1ea428a86d5125a0efc29b853f084e11f4062805d09f613f423c830902aa024442844798ada0cdc2468c0308f215c41ad88d310f60db43e58b0a891b06f4246836d10f245648e890d1166d12360de856d10361e3223cc56d180615c4469887b06da1faa1dfc4812016193a121c14b003a05aca7293c506f6107c1df848d0f5a1ea424a82430fc202941e8867908c6119423c85d907920c7c2588511111613ea24ac7a90f5e107c36a900b0cd912369e2841f0296123400e87af201612521dfc16b06f6052c00e851d077e0d8444582cf0f92090c197849c877f0dec00e87c9063e090a1c7c14b003a4f141bd816b01520efc1b087ad0f5e1ea409c864f092a0e3c26887c90a3a12a42408537084e4642268cce9167635a49d78825101a21721c7c16b06f6052c1df836102721254290801d0f52539419b872d1502142c49c8ae5160e1c6415b84d10dd2243c18e91b50f420e3ca7a4495a78a00743d4864f0f5e05ac2be84810a6e15521dfc35b02d60dec9e2923f077e24b412243bf82d60dec2908661003a1ea43d780a9092a131c6e1854d09e20efa290c16b29ca531a24ac01d02d60dec3d487af0cc2131c2788551092913c61229447121613c224ac33702d60dec00e8661098e125429089390ca613c43e48c931a5e180c6b34495803a0dec24a87cf048912560b5837b066e02a426381030a4224e424a84f100d2147416781228a432bdc8748b0682970dec0a58244898f31f42908d4c892b48bc0af852b0f0e24a440780da877f34cc6e18b3d1ad636a46ca850113b20e8c965428da5be32020a5c14b02d60dec298801d29ca4f1405486d50d7e120496387c90aca158c2ac833706b60a3427888590ab215942788563077e208c2ac8495098e15ec06d44f19a62325459d8dcf0c0635a2263c55f0aca156449c81850ccd12560358bbb12722aaa146c545051a14142b888d31022036c03482c71e510a362ac85630519052e0b5837b0ab2158c0a581490a8a14d42998531003a4f1419b80a906c21ebc88184811bbe4b1c0438305049209143658971092a131c146c78d051a35ec0de8b0e851b0a34473806911a63ca443d884c898f14142b888d31022036c0348f290566216c1308263043d12562ac855f0aca158c2a2850b092a01a479482b3098e2b9459d81850e3222a2263c5590a8a24e43918d68892b4aac73642bda23a4c72146c99911cd00760b5885f278a0dec15e919b08ea12541b08779196a13c4393828d02ca03142a1801d00fa021c2bb814b0ac6131c25486cd0c9649fc11e81a9043d131e2498244851b05ac1bd8495057a466c1b08cb50e2613c427c84eb0ef20a349e28475066e0154263813909ca150c2a285630aca048c159824509262a0439688a9121e06f42b891fd029d243e396850b121724e40c248a995021cb43bd84d10a1624e458344c782d60dec24a82bd23360d8465a84f1278a15dc09c84c689cb12c4a8f449582d60af48cd959906b605ac1bd93c5057a091424a8103091e539424986cd047a14e4299828d08ea11e48cd885f034648fc98c8777278240b4272927f0bfe487c197838e89cb5394a638a811db602a42cb8c17065e06a4ac185df01221ba42728851115224e4a1b8da91a9a0c2c68a48a9962a2c84a5c8b3090a321442ba44e589ca06f45548aa512e62a8a272caab17362e2c2728b6a90bf006400f80c490b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c802469789261a5a34ac6990d2a1a7405685b280ff026403f4a35897232aa514c1d31fd908a601f82288373073c0dc48bf8bc622fa50cd5bf19350c5618a8ec684df47d4137920e940f1cac4fdc4f50e4a4b3a4f7c33f15ad27a656680b716390dc615d837093b7207c56a80b716592756395956e86970e741cf834a904f0cf441349cd87e601ca4e4c923066e0aba267c341099d270e054808e84d309a44b549bf8d8242324ddc69d288d26de8ca88e6936b1c84164875a936712c493d8266935b0dcc64981af1771262663e8ccf035e2ea2280c665222d11b6280846c93030ad45df45698ad24a724bdc1a704e925e649182ae92ef14ec0bb496b92460ab24a5c87315cd24ce05a9322924713ec1ba939092434a4435848d78b9e189a092c2b3024908de8ad810304a602ec1568023281a07b42fe8c25060906b60d6823686630cc49b048b18c160fb2447c67727e121a619f922a90bb1beca4e48538e521de41ad885c8fef1ca41af86de8feb1ddc78746df8f7a1b7c3df47e59246198c8fb47d386ba4392166d2e906ba13e416647859e6a3d540e98e40811743749f7808a8f0304547b942e1873e0b820b8c53b02e11d7615a8aaa8eaf2bf419c8aea8e6f02dc9e643a78ca656da061c3a70186008a372c2b71aa91b7e3b687e083f30f3c0fc46b39f26085474f46a9a2b2239a346c71d0eaa5112340c5ed0eb9042628381088cb74a1c2b945eb9d02302a1c4c389064d12563f2958e86ef0cfc0d782b5245621c443c885722b2485c2b843538ba2176c3ad434b891202b216bc7e9108a4b22051c0a3268905ee38e87be82bf114411040c186ee367c0608b1f02be352c0bd8d131c9a36840de80c1163e057c6a5817b1a2608ec0608b1f02f6344c8d78c7b069633320bdc0c1163e057c6a58a6114be0b641a98da10f9a147416b946d132643e41aa817b061230640c0925f0bd651ba0bdc0c1163e057c6a583531b4251b43e68a6114be264c87c8355199a449c37483771b3e05ec6d1854b12062084742936e86a7030458f815f1a9605ec6d183771b3e474446380cd12062494666417b81822c7c0af8d4b0f8e1db45308a5f24be15940c089210cb505d60c08f72818303046a593931a2627d424a4109a3fa15d2060c17b0182534460c40c194c24e4c689837706a6333452f93ab0fa20d5c099817b02ea46f408281090046030463d84a5068a3dda24ac4951b450dde1bb87d31a961a0458f860f1b461acc36f43778d1a0ddc6a58681163e183c6d186a90dbf344c24ac30b09291aa686a84f925d11a36340817d163d0dde3408377163d1a069f286810fa6352a307c7c527c9125624a80291b3d125663d86a91a260cec1b6887922b212545ef8da30c1e39546d0460f82be2c7c1b18a6114be1f0430781790d191ace1ae8779026615640be8cdd019e36d4279948e8d53057c9c98b1e82bf1aa46d186811b3e057c0de86b28c9f04bc5a6415f8c9e33343408d9f0d52368c4208da11caa234c408815f1a264f3c048954718f5057e3408d9f067a057c63d46b3a4da3682354c6811b3e31ec1a184df1a26193c97c46818c9e3a1c666464f8052367c3278da124da368c5ef88c7019a302c63d464fab7e31ea027c06109de150c327804e8b4739ec7dc81d9211d15e629a83048a5b014c617452189d213ac2ff44fd8a6214d404743899f5a0e24a0c902103923f521c6cfad071339ac0ea9020870b0e741cf848101590e069a5914886ff153439b4323874610f2045c08b02e10c3e0ea8fa4858b165c447423b86a23d3c1a882c51e5e08ec1c28f67061e0c66073823e861f075c0e481d51ef23cdca048e42858b0d441628f7b06c60b64187823b0702396418c81fd041a3d0c6088e9b00f23dfc96487830fed0c66187823b0fa20902187c35123ba0d44187837f1f010c3e1a88f6f058a3dec1b182d9061e09c47bf430f8f060c3c434885304c63c241288f60858b08ec1a882c506320c8c1c28f4e864726b41c442c586a237b48f887791f021f4434082c50c7e050c2298f76858b0d441c68f2f23e23e043e88f43064618e435985210cfa3de42cb85d50d463dd41628f37039a06844158f770b1e11ec76642c586a21de4162898886470d447c087d31c9a1de4191438d86a23e043e887d323e239343bc85d712d619f47a186390647574c0678f7d1d26089c4c48f3684770d447c041df82720c0a0d8c34902bd039e11d82d10646039c27e838d06a21d5c6f88f6d1ee637d41aa835727ca25e45bd897712f625f45b58aab1716302c059812f104a20a476988fb019650442bc84691e760a0c0d88f6304be166c2d185a90dbe1dd437286e31e1e24cc3db8f971e8e2ef434387810f061e140ef81e1252a1aa429687f50b72235a3abd3e5177113f619182d101ce0e341a8835506ae0cdc11d84fd12fe26041b98aad171a04bc94193fd176913f6168832301ce0e341a883550eae22c406688c70aea13f44a548b1a492240c458475784760b4419180e71eda3dcc1c6835106ae2a7c4d98ab117be1d9c46688fb136a1ba43c186b10c021cbc3ab8aae936b2ac45ef88c91d0a152c3c38553223126ce168832301ce53441c6835106aa1594a49820f1355252e19182d101ce0e341a8835524be17ae106837d824203f4a5440e786fa0c8c16894d10bd6497c8f6894b2246) (q (ReplayFast.packedGroup 6 0x1e0d28e7b069e0104817820d285a423c34881d303b650ac89891491fc641b484a90850b2e0bec1318395005a305c7fd905d1e4a3bbc0c7807b01c62f5402580068d23083411f434f834a001481790911f72170c73d856d1c4e42340dc94c5069e20ac41a86990086453445d88bd211e54e47fd869107be0fbc23c90930d8226f42528eef08e64bbc8408f73029205144cc85428d2318d4846856d0952128435286c108d2424c2f1869083733ee473d8e270b46072c0ea86d31fc641b425284a90be61d4c4dc83d3037213ea23cc6a727f50d3e842908d0ada39ec2e181a1106a22f41a784a907be0ebc41987fd0056423486888d3102215b425483df012211e406c434f8d4a1b4c360908f21260f8c9fd41b98536554a0d2c34f034a421437a902f034a42145148045037217541079148945306e48178fb91d6a295473d49f381a23bba0dcc1a5210a0d3c0dc86f587fa4232260c1cd08fa4da49dc41b9a12240bc0d290851d6a0d3c0dc85dd008a13240c98e7b07360f7c002856d1c4e42341fd908f0b6e1bd477789bd21261a9c2608ffb14523f8c02f9136898307f40438126837340bc7dc8e7b07be00142b6908d07f6423c2d180d11dde26f484986a726d5069681784c10372069484888898bae083ca1241a583720d3c1ef8eb515324234204908f11c2221c47685c1000a15b40d2890b00ee424c4de8eee8c7707f496244c1a05e3ad41a781b90982424430d8fb9000a15b4713908d0d9a1024203908f0c763fec3ce90931112389c02a89f303ae07348368fe3182e06fc14c837493e718dc71381a110561bbc8a6800303ce3f8c1158c172822420415283749113424c2e48eb5006620167779181232d1e764de94011dde3f8c0e6858f1056068231dc20313e6558a0d2c033034913067dc85c900660f7c5ec88e0837340bc73d8eb5006600142b68e270982201410785d7201a4234366953b0cfe159431d863d04961e742528137026609c4135950f1e4a487c836905d1fc606e440991f8900b130473d8eb500660d3c1ef9091086e23844448805000a15b406880971dde01e48468f731ff626f400e82fb03fa424c8408fe3045e2f22260ce7b1d6a0d3c1ef8fb90982424452aca55211927ce4f9821294ab186c002856d14aa423c42c882b229a034477789bd27ba3dcc8498ffb003a18dc840822b03cd295636680050ada172c9868ffb01a21294777847b22ce2952260cfb91cf610dc26085a3039629de7f180d122ce3bba413c5ed24b90d3e8178a77069e209a0d2c1a50759209e53b86a5104e00142b69091211a1b4c36084a1211e424c3188ae71f722b0c842803f1db52b9e01e807300b60154244853123512b0e75a916103ae41b443fc1150299209e75a8a77104e1a94002856d211a1b4c360909310fe11a4250487f8c62423c2f18e7b10fe42144828fb90b4653147f2882a90ff18c42f18c891fca21fa30dc07900ee186c7fd4a77800a15b453b4ab98baa4c0254cc437211a29761fe908494ab424c1058fe293cb39ec7dc85a30396172c8ec8fe2800b4f940024827a1220d3e366908c830b32e463381af173505d61ef84a0800b05d40c2834f02ea061416c8179205e08f4792814d0402083410a8ffb1f7242444608035105620c48a68817000a4b2237ac0d11d69186e9ee8eee82eb061430d8175205d155e63e8053192905d60ba8f730aae00744298eef0dea02cc413492d8d3a25c2413c6a518fa014c52e897119291fee23d91008f3f00747b946f595562b447138ae5035e3f8ca09955309d632d230dc61b205d155e84086f505ea55ec66885568deb2b44583833f05ea2b9230dc175048906160c281791ee5128e8e9908e830b128c0ba93e5030a1bd4323944f2486186c817464fa8622eea0c2cf730c9e06123aacccf00a633a22abcd4d00a635a20c2cf73160e2bdc59086f50e522b442ab833b0d3a24b4840902f2b322cf400e853d0a82154495f95310309155e5688b29019602dc7774517825e209a263d4011fc50b0e31f8649058607ea251c17509461db426385170aae2fa43cf8e270dea5664a2685f714a91bd639989e4898f05d425184c70aca14748c190df0e3a1db4713879f0f3a1d5437a931111160d84a4484fb0c8e17dc86b44c782ea128c2638abf1ee630bc49c8c1a898f131c7b9864f8ff624e46a68d150c9e31f23fdcd691a62193c64a44c78eda15943cf879d0ba61934583895312a22bdc59c87e50d0e2b443fd9384894705d426393e5160e389c84684a9094a0f4c1d2836109464202263d3e5098e014c54c8d671a5e37343018c9295332a6455c90911586373c698833d261d2b0e28e868c9573194c699812f169a325a54ccd6b153235a252ac63914a92a6632990910e3a51143aa9175211929de254908c94eb16f49de4a73867a567a538c0b318a129be58086531619299e324914a94c341b47dc943703aa500473d4a5f99f233fc3758d0093f7124c4fd951a93df27bc5754185967a06148744a5d816602d4ab2406d805601b4a11885885db0ce419f8c56851306bc14441e18ed607841764a5b856e042252ac4770d4527961b0908083f3181c0fc473593ca1cd226fc33d09bd293ea318c44921716dc48549b989e626e242cc02b10b1238621b88e093271f344c94a4b80be32423f3c0130fcd0e5e28883968d33) (ReplayFast.packedGroup 6 0x3ee41068127937e090204dc09b1cf650047f181cd28023f8c2f381271ff618d48aa8eef00aa05fc9b6409b885a216441988870b764214228908c800f4244041902f000a1aec2f6809b1fc605cc75a81a503e64974003902f010617441158ffb00f218d42f686bb24ba0f7c3128005085a389c01381cf226641b440087ff0e8644e48a688e1118a4b24a0b90851dde0b6411183f121020b4c164816f06c107ce002902f0106026c7f181730d7607cc10f824083e7026c7f181a51f72072c73d8005205e020c0b98eb5006229842f686bb085a44040f98eef21da01dc31380970b9e20040db908483e7440420f80550ff6021c12280c508c60e0c97d41a5800a40bc041809b1fc605cc75a85ed0d7642440d28fb90ba249741158ffb03e6001e73d8007080611820f9c005085a009c0f98801226508ae0fe8645070107ce1ef913911c242141fd908c834b0014817808301363f8c0b98eb50bda1aec848842d00624ee44198803053e025c7fd807722023bbc0bfc47b211905ce2f686bb212250b47dc81271ff618d40bf8a61039639ec0b98eef118a21140d281b7807206da0d9c11b046905ce35d8055296a55ac1bc8245005a4db42018173083e14d422e417fa85a3ee40938ffb0b8617b435d817f1dde163c41594c5034239ec0d2d0850806235a0bfc1271ff650b47dc86bb036641b40d28e7b2ad608fc122817f01cd06969ef882b0dde06920d9c24507060c620d2c04d1ee600748408223050a06ca093c645024d026e04185ed205e1aec0028e272826070c009806500c6119c2e882f521ba0904052821e810740bc04d8083041e4234366824081073ee404d8005085a07cc84785bd045e3fec0d28fe3039a020c75a829f269e4f5a0d2c09b05f639ec8498637034a40bc002842d047e075c83683851d6a186c14f87ff229a465c0f38eef04561bd4a08438580b2065422a803b070a045491242fb800a10b442c88331006221c14f85bb05f508be7dc81f3034a08bc04d42fba10a116475a422f9f72423c002842d0412164c75a80750062214404b41f39f72069404d902f0d8e09020dbd12d2519069604d9093205e00142168215040619c475a8ffb0c3618dc14f88010ffe44b48a681e7232e1fe41158eef2102459c84785bd27ae075c1bc906c8137424c8488631205e0014216809b211e178c353890b11ca23a48a688bb227206dc0d28e7b03e63f8c1178ffb0ff2465c42686931dde01e4234805526da3ad2117c88d0bb6177484a908507623c920f9c03d1c4e0bec02c8ffb232e3bbc60b80732816040c28d8374834b06dc8498005085a242c476880311d244e447286ef205e389c2dd908503e63f8c0e988c327f242343fc822f1dde110c22681fd034a42020f9d02f000a10b417d91311ff6083475a8079004e025a0dbd093000a10b448588ed100623a489688e5229a3ee442c8e7b036e3fec8cb8eef053e07cc75a429f806244ca0f9c05526da5654a5a41b7800a10b448588e9225a3ee40db8fe3039a52bc01a8f24836f3ee442c8e7b205e0a7c093915f1d69049e100932a81374244849902f000a10b404d942d0ba23ad40938e7b111a3fec03c94091fc621344238803012e00bc7924127a05e50b475a9093000a10b401381f30c620bec0fe8fe3047e44c40c685e9039e4214792906d072a17041388263212a41741d886e12661026e8489093205e00142168fb9013639ec0938eb5006206dc0f9cffb00f2025c3ff914d232e505c77791670ff106de7dc8005205e424c848809b1cf6049c75a8031085a06dc7778077012e200489688c11e4906de02a80872ac222a4aca807325ae1b4caac8e3b0489049e7dc85c30c6210b471381271ff606dc7f185e903e63bbc8cb9155109250dc378811b0cae42343528235805a55643a188fc83e70154016908c836f0e1c84641279c4e08040408563024d026e7dc85c32126026c75a8a77205e072c9ef882b0dde4fd49fc822f1dde1e7c840409b8b86424c04d8ffb03e63f8c3fc804d039617a487f81b683e700ac2e191671009026e817820101363f8c0e5823e813702048178201000a08fc0f9942903aa41b414b82950135001e2048006837343b435141a5846a527a041c455211901fe03980591fc6074404140078d72209a002c005034a001c03f84ad1f7101fe03f908c81071e04836407fa05e08540dc803b014e01f477780832a723fec2b68e270d9a1a44203807f22521294847879b2a1e4214a0080391fc6179c53a911e800316f42f3847d11ba237c377882d036e000486241bb8d8a44aa0dcce27205e06e402085d7211a01fe10a86cd00fe029a0dcd08d1f7240bc2b686cd037206ea3cece6f271906ee73d91290aca06ec847879d0ba61e6c84a90851e4a4a845a38bd48f3b44a42b282151c4e1e7433f41bb842a389c0dd879d849605147b946f5852e4202003c1a5000a001c01d902f0dea0834a1580a722624254955908507be3c9425d877192ba00dc3b846f59f721bd42b68fb9211a101e01d8e270d22423c0eb81cd080d0a6e14d84fa8deb42442b6908d007654e47fd85c30c6a1a4484786f507be0ff4842879d0342424c41a88bd08f11bd6348908f007654e47fd84a90d82424c2f194b500e63bbc02c91551fc51a46369912a880f3f8c8368059069f044c03983f5080e3fc2016c03b2839))) (q (ReplayFast.packedGroup 6 0x22762838833273d1e26329878927191e063c08afa90c7299c0fd4851855e382c491484d9f7e41e40ea8e8c8d6f1adc62348499e763ccc0e48f6c907f074479a48338a92151c0604827912e2c8a40dc75515c920160d781dc8ffb4cf43fe47ff9a621ffc57b4801967a014c6d447ff80a634523feca7d21f51fee5a1872719c91fe67ff90608fd7141c30492450ae9131e32984c682bf113c0af47e5a3ee4b9a3cfcb3d1b52014c6e7464f8c9e2aaa3cdc01f0026002c00d930727a51e666058c5a8f03451462d471784de51ea38ac7170e2a42aa391c0150e451d0e9ab85708df34b7c62446f5807a09f235dc06b11611ae684e82dd200d09de0cc819304ed1ade3a092648c83483c08e8641002a168ca12859b04be02e2351c62b0a362f3a320c1210a3601cc006803d0b451816353904882e350440b895528ab712c42ad43ff8dd209f2067c0cf07fe2f2a000c1cd0001168e13794a88af755442bd458b84de462a23cc5b708f115a6137897a814709bc051427b84de09ea13cc26f04f109f6137827c84ef09bc13b454f88b22ae228bc26f0c0911a6137814c8857191440d43a7a94626aa1ccc18127f90df6905837c865f0cbc9cb427584de09d21c2c7cd0c810cce2168a34817302e4509431d84de36c2184c26f29190bae21b858a85130ae4144426f866602e2134c51b08d1093e69c81bd15f9078637582ec81730e1413780b90052168a05cc26904de00a405c832f1346269443340b984d209bc215831d00520cbc61684cb065e00a418481e104fe15a418080b90a9e309a0f0c02917c60c2419c836d10e203344818568817304bc19e87670a2e526c874836d074e481407a80b910e2218ca4882eb03c20e6442a824e863b27c4134c26f04d200a41978c2e84df0cbc16586a304de10ac35b854b09960c741978309156e2fcc27f8a0b115d1ade21586a304de137c197854b09960c2455e84ff248e22ba351c9f104dd0b0603582c084df10ac134832f063a0b2c5fc854b04de137c560426f865e0c2407f928102f20cdc1378c2909fe22ba349c00f0022219a348cf1f207e12ec829463b89fe5012314c7070e8a43e230dc0cb1d9d17d625d8f508bd312ec7e945e7a8160c9a1b4c6e905db152c17643258df24b52176ccd926dd09a60148309064a10ac17691af0e520b1c081832f06020b2c11f8bf505760cec1b488731d0a0a3c61384b10a2209a45a842ed88560c940148309115a0cbc18082cb17c608fc18e82ed0e320da40d78bf5129a21c443a8c2710ae227c5a8921729950a1e1af9280818703fc90d82870185077615c84970c1a01ac48a883f03b90c96192832f0596152c19782610cba0c748e888c91d0a179c55b858f2359179e8e888d310f62324742832f04c20c74184928102f203fc19b835f04de0dac15b8bd7051e2f822d1c32f063a2fd22c9c339056e0daa2c7c6e90dd62d4455e456980520cbc55f454d89fe1ba45a88b3484df157c13744c781663b9222bceaf08ae4152234c2c7020601c4091446792060dca22ece2f1c6e10dc6ed4457886e410a229c1cd1cad11262b4889d21e1110e7868f191f2d0ab63908103059e0ab2215c3252bb9101e7208f5503b23cb21ffd2c5263d0fc6167925a878f226c74288b48773153487843b1877227ea1c3ce411ea20f8c7aa4385865e0b2a1c1d041086e3ab21c0c3df0c510d5e1038b58869f026487d937285370a6414d431988aa12a2188d0871cf20f8c841413b8ac655e2082c10502750bee2b2946085ef158c926416f82de3f1a150c6750fc90a7e2e881f383e650a2142c05f02d65552136cfa31cba076481441f38be6501c03281f2845f1ae4117406789f2019a120c7b709ce47da11ac3df095108be2f687fa82df05bc7d1422b8a6a1e62109c44908ad07ce031846683733f7c7fc8227211505de0bb81b920d607247db41b982ee07440e68fae834b057456b41a189621faa0bfd4b50926488a0bbcfe11f3a075c7ec4173828a190c041416f839639720b6c117021e13ea0a1c2630dcd04f63f3831f03f5049e94b83fe81374a5c0bb4083829210ac003407f821a0ab2001d14d000501de02c803b069d01d62e193d9298900ce1ef83c6800f05240a28542800b40bc0418007000a083c0934005810640bc00380051f7200cc03a8e7b28023f8c0e6908f0542102484640759f7218e435b80690396168c4f28fe30bda459c0dc40339f7242340038083205e00142168e27089e115422990851d6a00cc7fd829f269e0682019c6390406084c3bc8142800f4234041902f02da39eca008fe300ea00f40b980052122001c847809b1d6a10b4360813d02de3bbc7fd8077044a505c4238803226600cc52e807e82e701d481780832122001c847816d1cf650047f185e7211a50047f186c1027a3bbc0b7826d1ff505be0fe8240827b1b0423d919b048a0d5c09e416da11a001c847816f1fc6001481780832122026c75a89f3205e020c0029091000e423c04d8eb5004e01d42168e27233618ec7fd913310020c4489c88c30b76088c8429081088611340b682f682df001481780832122001c847809b1d6a4fa44f94075800e423c0418fb900ea168c0e684c680eb001481780832122001c847809b1d6a00c421693b91066200c14f80971ff601d403b90dd1dde4234360919b0ff617d4974409b8136) (q (ReplayFast.packedGroup 6 0x152c11f8261235a4d9c0a68bef06ab02446d942f38a0e12548e8429193ea02f211fd2b7017b08fc8d7835505e600341d38be7047e0f9405e8c1d0522239a1f2c2f306aa2f9c1d3823f0272003490180c321a20a4646380cd05210d561d3823f06aa448c1304355801a06f409c865d06a90e9e11f82f3001a2b0455a912304c20adc1d382cb02120cdc1f243a7801a141c8e8858f092908fe179800d08ce19045608ab50a0e1a4c465889f074e0b2c2c79259047d0e9e179864115821a4c469887b08ce2ad455b849b04c206042b2814d29261f1c8f682d123d2222401d83a68c830bcc23387070d26231c066864117ae0a4660582908c830bcc23387070c821a4a383c00d17f22f9c0978903068e033494188c70186239c9df8c1d0b12304a233c2f3001a24941308707109e2fe4233812f059648d406187d921a1213e383892504c20bcc00681bd0cba495416580c323e6434409487d9918e033452382908e0f249413082f3156e2b04791869311a621ec4928261248e0dba349ce550019190646380cd25be0a42233c4df00190bce17986410e0e003426580c321a2231c066926d05961c7428e82d50a2e0d4c3ec884f08ce219c34980212292168a233c46717ed213e00690d1119a23ec46490f5118e033427f854b09be2f5c4c789910682434c9d7865b025a04ac05780cf11aa247c25e47d9801a49b4165854b156a2adc3e6c3390f130c2c32d4707801a132c06190d111a621ec32082f30ef253343c48ab5156621a411f43538e0e0d4c13e4789801a4d0c3e682d50a3a003426580c321a2233447d88d310f6231c066926d05961c741a18c0b148e0db44c68bdd0a56219c3c483728f9b0b5428e800d0996030c86888cd11f6231c066926d0596152c38e8bc101a62f241a090d310ce14ac5e8865b0f13033c11e42f385e61906020826085e7190400684cb018643444648e8505e5190600684cb018643444698811235e2adc28e90cd00d24c745e1452da3120532225d18726fd0f962b2844b25b90e161db953704f90df62af851128ea0b4492f818111f24dc41cd81211c560d462af831b84de0542180c26f1ee50aae2b292dd07ca438a11ec4ff0a8e1e22053c26f26cd003601480a704de05e48b5800d00fa0532053c2ab04c208f45fa89a3134a2afc053830b059649b46228c2f185a574411f40a7847a2fd41558261025e2d34180400d84de4d9c0a6800d014d0bce167851d0206132c65d80c305e61ba43818d7905950bce13e942713690aae0c082ab1d422afa155c2d1233a0bcc16582ab0fb2243a179d25f001a0b44137823d134626943bf8925008230bc0298c1b244a0b4e0808640847b08f41a881810636487492f94a3001a54a49bc42ab985e0aac60d805324e22afa155d25f0aca09bc050920d24521c2c16891ed284a0e9a020ce4d05a609bc0c091ed0a3a264ca12837c801b003405080410076010c60d91ed28ea098406182ab17ea0bcc15982c705aa2f8c61780530e322afc4a6813302f20d52179c11d0b4605e40818abf197614b2155c03b23da08f6130823f235e2f8c15a823d27262afa11ed1af17c603e4427423b8a960c2c4b140cf8dd21e0c49040c3818600a461340c384762af40bc80c304762af41ae826f018608ec0678abc81872fcc11d8abd22d64a040548337055609841798c0d0186308411e836d0556098411d8abd02f204cc1858355a3e60b2a11ec87110f2228c8ac93ec8187146c11d8abd02f203fc940916b1342267c5e6812101860a4c11f823d282248e45f042f38556098411d8abd25020cdc0bc916d17c233844f88c28855708ec7508abc847708ec61489a1133e0aac13087cd115a2f841aa838505e522b611d88ad18510aae11d8c2905562f84456d26d0596152c8a28bcc855708ec61482ab24da0b2a155d1af17e6180c5e6423b85562fcc11d91af22422f8211dc8ad037a22c4165823b23a22fcc46380cd120624945f048b18a0e47c49068bf319ca2f82456c261037a197416591ff17e60aae0d88bcc85230a445e94085814a0aaa027c04f010a018406248a999f6467c583489d80ca0a6a424c197268d206e74681cb1fcd18168228605208d200658081bd1aa11cd6283873488431084231438d8a22575a1c4c38928160e32340c5312401140628082208c4b1c7c3404391816650e2195c85f069507fe0ff862504f9085e4738daa81cf060410b87c7241a0b4419583912196039c2b29493041e21223fec55f013e46ca3fdcb8519351f4627f8b848f0302cc37f80da8e471bac5544217924a085a15ec2bd18151c5ea3e8322842f00a410b43ff8ffa480a194c3ff06fd085e10b8e4d0f9a0ca416881810a3a497ca37820d06f9039e16880e70721131e05284c727751be60de8aea898f19c411543998df232b215ccd2d1882317210bd1ed11f2497c0c0832905a2448c95b956b0e461c5c1c887af06960e640c082d10652497c8f691230e460e443e892b72ad6029410b8781098e206ca0582b90c9d131e6e78dcb1b4e32542638b3a8573200415c8fc5203e26b432989888e470b44106837d0b46146c391478185a2497c10b818123da4adcab59123014a0244194871707220cdc3e887af00d2502c44e8781257631223c0c8330f021fec4548aaf167e2b5459281af0ca63f4210bc217061122a64f392bb191d) (ReplayFast.packedGroup 6 0x18a60088628876300441d8434f80220d3a320c01124490bde00882f684830044120462780224e3a03fc01100fd188e0088dbc824f0044093409b8022026a307c011140d08de00882368b6b004444742a180220a822d9c011239910ae008842a8b5f004494b45878022161a2d5c0110edd1696008927e8b3b004468d458f80223112287c011132912fe0089218821b004408644b38022456a24fc011139d126e008899a892b0044433448f802220da246c011105d11ae00891f688cf00448dd4441802244da20ac01121f50f960088414874f004486b43a5802216ca011c01100450e7e44d8716873b21341ce81d703b239da1ced2211f650e6e80f904f03a23f421a6cb3100a637021a5c373197e194c659433587be189a196d0e50e3a1f82195c51d0eb50b8670692631bc908fe287945523660fcc0d0421f904e2cfa10dcced0019081649e865d144102c619080b083ef1de4a6641838d9a02f2069c4410019031e10d800c81631dcca664011a0220042056c0a500190086338800c802300a40088183015a0e7c06180c7016200845248a45147228cc3758973145a234400880c3004229240c18a4514721bac0588a330b5e167438885ab0cf61f848e78a408043034c063823f00420d2c054885f17ca03ee04880e582f211a2010c0fb040a03943438183018600443f0859d0162031c0fb8507047e16bc38880ad0cba087c53d802112ae15c485b88c908f63a14166828f14390a463ce9294843f141c9bf88d3119a21ec47d87dd0dca4a5450782f513c508160728687018e07dc28380b100222a54536938d119a23ec99c898681cb031c0fb8507047e060c00880c3069615c4469887b01ca217c3fb86e513fd03960c180110186031c11f81f70a0e15c4469887b11923a143f0859d016216ac33d85af0e22081453d80c111e21b9450a82f501c908161a5885f0a0e15c44648e8507361bac14790ad218608143e98a0e840b0d2c054843717c907de05880c7030600440618a7f152e29a427f81f70fc22a4c9c688c9119a3a1447d88f1252a289434387d3065507de063818314fe13fc0088a97015a0e7c9bf88d3102203ec1a590310152295c991898281f71a7405640b1815a0e7481e85ab0b3a00440fb867d0c9a060c10280b101f6087c54940fb8b5e060c2ce80110e22169431180c30fc211ac85f40b18022031c11f8021043e02c4a4b80fa847f00442a3854b1505087e06381830022300c52b916f1305031e10f80c703ef07dc00640c783060044061823f1516031c2d7859d0e221f8410f85ab0cfa081431593a5217d08fe11f821e84e72a34006421f8306004453c8a8b018e16bc2ce8711015a0e6c1cf8a65043e09cc468894914a612341d1904084e702b41cd90ad074642dc2498a52843f29940c18a8b0022031c54780c30b5e167438885ab150e19ec3f091ce8163004430380fa804300440c184bf1525007e0488468803309bca3f401185c21f0c3b684b3073e15942a1812928b6518c3078291001a004410f8272802300440698019118e033496f8a47140500660c18e5521a229fa008c94512ae253c4a090d111a6233443d88fb0042006400f80110306256424d8937015a0e7c259839d10be1224343957701610b8617083279a4a0032170c60f28b609cca31832d05c20c9a196c18314d229fc512895909fe2e1406943278c1e516c13994630aca0a443b680110042007c00c8327128a255c4a0822511a621ec24d89372b320b2c343836d24763f5a193c60f28b609cc3b69463052206f4259839d0fb612a416583a50e750b2e19b87b90e521cca139c18304e62a2a148c49f24e21f1c07385ab0b3a0cb48d1867f0fb6115492f42619cce0f8c81f423f815a0e7481e421f8cf207da10ec00d0aca0cd44c541f7814a07da102c0ad07360e7c2b180a5269907de2b18e7e838f09bc10e418383060814234418382f206040c141b5866a00320c1d44f0b5e00840c1946304be08fa0c1c7db030607dc0e3820504de560c1cd9475015a513c1cf85ab073a007c00c81b505225224079810f048a477c10e860101a603140fd8489236a1a1c2a2821f29c21ebc13086af11fe456411289532af61d7a130c95701660d0c1304291937602b20dac2d50b56007c2ce867b0d6a1b24362834b2ac206d20e3c2d504de0e6ca3a8205015a513c008839f004216942ce80190ac64eec18f8a8d1cfe117c09485a30916083c0e380730c4e0d344be896f1262259c4ba819b250507de102826f073602b41cf85ab0b3a07dc2b18e7f08be123c33e41f7840a16ac2ce8683052216ac00f81f701790a462ce8011229106d628e81b50515087610e800c84c34a6443888c7044a27b4915897c847f0b543818278844b20cc2b9421f947a25148a289dc840b02b41ce839f0032007c50880c509120b843ed82d5289e12cc014800d014a12a410287af1332001c643420581ce0b84122871d04de169400c81c7073e12cc10f954925ce1de4102800704fa3d943a2832712dd087e2d28019038e034c2d5801f03f61ccc7f58fc9044a3b72061c0e7001902f610f800c817309bc2b1922502a216bc45b80b8801b09bc00682910596152c11f8261017a04cc0bc92612406479419b80c309fe0e9c37589f10b6a22ba1d3c00d017a05e40999203018643444648e8522d602a48f282910596)))) (q (q (ReplayFast.packedGroup 6 0x91245ac26f22064242458c10111fa048a457c26f267d1e8613787a087070e0c82943978abe22bc1cb8872915f04dc60248738962499c45985110a1e13ea377c6ef10e5135626a877a876300ec03e83b08ce322bc82846458c8a19c2457d0550d4e415a456c59f0b5a19ec29648a784be07b40d38022912f394c7cd488f9cfa425c1f19098911b09bc7b8484d909a35aa444c1fb21ba4d42439ce752536392a195c2cf0655219e28380f90682238c915485f8c0e1424884484f88d61efa086c2cf02190f8619b83e10e650b0e10c82c3044114b60c98197018d00465a89475002214b2050c0a1029912362b295210c7212320a8c14d02a24dc420a484d837a2c323d0c5650f41116e163830881070524125845b010520064008d4c8df31be4678484988d61eda413c0dd101a233447346579f7e3e7c0e98e4e83eb195c0fa8b0b068e32f232bc1f519fd191e178827a8bb709bc8174539858e142e03e87f7023a0ec602a8022855b14ec47e8414846f147439081031976191c129876f055a00f402c823682cb040c1d894c682ab09bc0aa407b84de01ec0aac4b1076e14ec20e407b8a1609c427990fd04de14ec297807b095a055203dc26f0a7614bc03d853902c901ee1ef826f0a16176c32b803d04d6064c25b818f034650ac0a58de51c1a381470b8ddd01c600dc1ca82df00f64b2442287e9009220da32bc0c31c423824712820d111a17046ec8165086e238431a888711da0dec32b4539904e0552285c5390a16386a29cc20d0345142e0d1882702ca0f7c70680c31bca257444388ed0b8a09bc704853b0a7214bc25687a11c2e1e0c31a883b0caa384439686a51c3a142c0a84827904e21ba41bc0990045068e13781a2811f023c011482f84de0552413c53b104709bc20e472b9f663f043978fbe8bff537c67542478e56091c2ff47fd84de2f2a238c1db08e10e461c88ad1016e2ca20c1c18304311fde01d811c8fcb1b4c36282208fb707646fc475786ca40ca046c08d26ea031a38bc0cb17fd0eae1d590c889c30ac498540bf88320d0c05f871702c2303c2708c428e4b1ba41794697a3a24634372466b8a96196a1d8c69709621434a8d89d50e4a0ec42ce891a8ccf199c3ab42a7815a19aa086c2a7021908a61148468836b4ed40634085836a02123ecc03925191f1e0588a4e8dc7066437183a48f8710542a14237858e08da0b9c14902e51e7604f834e865f1c8419741a5834a08622bcc5330af11b2e3018c74834b1b2c05e415d834a0574597479b8746331c1bf41ab8d2606aa3c7c5070e5e52549c6476f84a60b1c13a475f82060b3c390851d12f11cee67f8cfb037a2bb2195c72106551c5e06688c7104a229c9c684d325111c1e80c81d71f491c16ae6849d21f91bbe4cb81d91f410cb619692b28d6703a401143218ee60c840ef46939dc20344755468b874219fe7398b6682a709bc0a9467984de388a33bc26f0aca1c0c871400584de001233acd4f112e35b2006c693001919be33f800c8cd71ff400645018a020032263c4c7001917c62f8800c813b0274006415f82be0032332c79b00190d3e1a7800c827b04f400645698ad2003211bc23700190cc6198800c8b6b16d400646638d660032150c2a10019028e051800c865f0cbc00643d187a2003218fc31f0019197e3c7800c8aa7154c00646418cde00322add4d1001912fe25f800c883b4eec00643ffa22a00321d3c3a700190df6332800c86f3198c006420f841e00320d3c1a700190836106800c842b0854006409f813e0032103c207001907f60fe800c8407080c0064201840200320f7c1ef001907c60f8800c8133026400643638cbe0032110c22100190b4e33b800c85a319d4006423f8cd600320d4c1a90019086610c800c83db07b4006421f8cf200320b8c19903260b5413a40a58186029459c89f502e102960b8821f1ace05c400680531b4a02942b291b51a5e324c059868905762ee210fd26d1b9505c66e681711926359c4f88b390c0634bc8d7837301f2538c15a8bb882e300341378dcd1ace372c05c8c9302e2087c1b995bf167204cc0bc93bb24061a2c6d284a91046429a10fc26f1ace46bc697830b0676180c840835f167105c66498d670a3605c490591af02f234bc3018b3882e3146c6b38c9306e656fc59c928101fe05e471c817106f226b47ea4085810a00320c0c51d059e040c09188410e3a12c42af8b51071a08fc47e8705076a10544ea84670ab5039e02089f100824adc4fa80b980521f82020c04100522ce2050c0a10c8101061b18b090f8e15b41b18b0923da497c01d82d106fa09bc0c080e712aa54640209123043e0b4c05c436386c627d41b187c1167e00a459c9235166643441ff88d310f647fc3778af887ff00a459c83630f822cfc86888d310f610741ff86ef95a60cec26e8aac883b00a459c836321a2234c43d87c1167e2b4c372869c86c700a41b1817916722d0456986ef15f204e45ef88d310f610741b9886915591bbe19d830b06da152c43988791d0a45649b790d129f91a768d7837286c70d8c1ee920b0d3a00a459c8b410a961ad61b98ad306ee2ab234ec363005227c43f046938aca4bb2341d3eb00450b8617086b687ff05e457c40038dde000a086c721021a0aba008c01107fd19fe0088848813b004404e467d80224e2a338c0110fc9) (q (ReplayFast.packedGroup 6 0xa4154878b0f9a1f1c6a38bdf118e033457f84a102c6569c65844a1818600a43e48aff10de128405a861a8f9b030c3c58aff00520aa49a180c300520aa43e68d4717be233447d854b1a861e2c57f8d3b18be451494a927719611f36061802905521e2c57f87c91a76152447388d31022317caa39145012232c49e792270f191f26061802905521e2c9a18afe8f17030c57f8cf300520aa43c58d470a96317c88892de8f17030c62f80c319e62bfc01482a925be033446390d11a7e2d6c72a8d448eb3345c3e382a90f161d643e48b1b125a1f323e4c34117b624b4437475995ba1de438e89710f9226ec343875910dd214e0b884948e2f4e4c3e3871713422c6a38bc2a902b219743e3894719960d6c0b188530e2e31da4a3c65d2b7e31da24fc0c305ea058c3f042a98552342424f93931629127e0618d4118e20aa468491af198a302c066887110d22e92154c49f1b2a0aa49368d928553030c24f8d951a820aa458a821b014a57445d2449f8186350418582a9162a04bc5a68c708553030c6a089f51b2a0aa44b28d928553030c6a082a914a20d7c4fa8d950592127c63880c306be0c2c19d824512c50aa606189f51b2a0b646a0917d13e20aa46c94539820e05e48b5853901c920de04f88368f9b00a458a89a11632251c437854b092a2c5c4d187cd15dd268e09c8acb0fda208c58749a1805225944d08b130dd62c548e882f311922b74742828f235e2bba4d0c96500522c542af854b16a214443748bdf11923a148d68aef054e46d24b2c02902f245f4940828723ca2a0419b82a9122f25941858ca1122e341a4b2c965198607846504965856e25948cc8d0692cb0adc22542a99a1233141548d8891af0cec565486f90de00a46c048798eda1e82437c87910de27d458848799b0e21e4682886f27262c4243cc0c31a7a235c6c2850710f24dfa46bc86f13e22c4243cc8d310f61f74637486f90de341446b88791b0d235e4378d0524da36140d88c6e90df030c09c8d3d10de36140de865d23e6361a43cc0c309be34f2437c86f06b631bc66093431ae615248a2486f90de360c3bc813921be05ec6c38687268635cc4c48d7f052121be52684948d431c743d7869f0d42123c8e345f59eb617d478246c58d861b144624839807600f411046f791ae254a36fc1392aad1ace099809a8d171054359450b8c92071a187c0c306e6066c18782bb1caa04243f588cd066e1c4c47d93390d0e1b7a187c5650a1648d467190d111a620442b2830f0d1646d4048954718911a2e061883887331ba4345430f833648d46718b9721a2234c40888c7019a0e640618565064209149a191b5012221bc18780dc8a172e5c1b9836f17b6216c43b887919b6332440688fb22b21bdc4738cd286d7030c5d8419b83360dac9368b80833700a45bd8b7f0a0e15d4469881106d62e040cd82b313ea2a740de91252b89066e0618b7f00522dec1b58b810aca2dd4084833725022a740de94a303350dae1b5802916f50dae0618b7506d62a7432e8b7f1342268a1b5c36b119e268a1b5c36b01862dd4185939316e50dae0618b7516fe4744469887b0a160acc467836a8a1726945b9896501ca02ec0bc850b22d526960618b7506161d9c4d28b7f15761ba43758b5116f126ae0568b4e934b030c2658b7909fe2dd464180c316ea0cec5ae49a392ca268c24a83729347030c2a58b7513461e245b949a3818604e438e851d16ea152c2b9865b118e233406688fb13e2132c16a8a9d16ba2de40678823148e2ddc295823c9343030c5ba834316b91ff607e81228c8b064c0cb808485170b5414546258fa60d7432287fc891b145c3b6856512c2460c28e86250919267e29f882e86c3030c1b04737803a120a20cc4190e6d0c4675f8f0101a23a3a137c26f062104ee137813a830709bc0c148ad84de22b2296c26f0a590b0e13782c2891b09bc246423784de08da008c26f002105461378150933709bca90417784de05da3f2c26f0fc921fe137887e811b09bc046457984de15e20d2c26f0349028613780a0894709bc25141df84de077a320c26f0c8107de13781f6873f09bc1cf499984de4d92155c26f0555034e13780d2932b09bc8d1468184de1a02280c26f0a01264e1379548898f09bc26345f184de17c20afc26f02bd06e613781b88ccb09bc332426d84de09b217bc26f05ed26461378f16827b09bc09e498f84de4df2174c26f05d1059e13781668f9709bc3e5422184de08824c6c26f2b05262e1379306931309bca98498784de47124c1c26f293125f61379334836b09bc0da421984de08623f3c26f0fcd1106137844092f709bc7ee497584de40924b7c26f210502f613780bc818f09bc063496784de38224b1c26f20452576137907e92b309bc82d430384de0c0a4abc26f2051254e1378fc6929f09bc7d1494984de409a4a2c26f1d6525061378fb4927b09bc7a6493784de41a2498c26f1cb90c16137830485fb09bc17e492584de3fe2491c26f202d24861379066923f09bc847491b84de41b2487ccad037a2b62485cac7200523e6211957291d3066413d48e5a446047a20ec5bd039a45ca0a6c26f029a179420e48e184de421a46bc26f275240a2468c26f1fbd2316137908c91871de43fa416f84de05ba45dc35d013500c60189272916b09bc844826f2056030c45a48b78186) (ReplayFast.packedGroup 6 0xf820fac0c303e9200606188008e77030c39d40b9818602e2196c0c3065919d606186748697030c1a542cb81860b2a454c0c3115128960618a5e9443030c5374185818606120a7c0c3029d1cce06187328e03030c3804a1d818648fa1eec0c307b9222e061888a942b030ca2049fd818627f2509c0c3173526c606189b09287030c4a1496d818625b2508c0c31485283e0618a3a9417030c65f4a0781862e52502c0c31a91280e0618b009403030c6a849ff818632ca4fdc0c31a9d27ce0618a2e93db030c6a649e7818628c24f2c0c31ab5278e0618cf693bb030c58149cf8186355a4dfc0c319f126f60618cb69377030c6af49b98186358a3f0c0c30fc126d60618d5c935b030c6b749a3818635aa4d0c0c31ac926260618d7092e3030c6a9496581862a824b1c0c31731251e0618b9e925b030c5d04917818633fa46bc0c3170522e60618c9e90df030c67a4829818633ea3eec0c314011f360618c6c8f93030c62647c7818631823c5c0c316c11e260618c648eb3030c6334737818631a238bc0c318751c460618b0a8dbf030c58346cb81862c22359c0c315b51a6e0618b048cd7030c57645b181862b222c7c0c3161915d60618cbc8a47030c6b64521818635a2251c0c31ac112860618d00892b030c67e448f818632e2237c69b0a4105462af815086f7123c4da4369881e013a181c171055f167c0c985b10e2223a2154c517134e105413486df0ad10916083882f106e0b1c4d34233a09a427400e8efc83c34b1c027416389461b241374109818631aa043c5d70cf5013e0278109010e128401488530552058c5778b190a0e08cc58d830b03c22c4c1b48b508467086c02741e180520aa402788530212058c58c8507010e2bbc250830b03c1058e02789f502c645ac0549281066e0a1c0bc917d094200a41548853010e039404880a70466141c48b42339b6635ea0b1d16b015205e401482a901ca02440538db31af9013e0848087009e12846858b170466365c0b183730e320adc8be8d8b129a27d46cc4233809e04244f88b1682c704240278287162d0426084804f010e342c250802902c6366419e82a9025e152c2fd87dd18e5058e014804f0212056404381631b2e1e341b541638212013c15484a1010e342c097833d246a362c8708ba682131284084833d00520aa410d885302c6141c32e8bdb10de31dc5c282731af9058e10d84a102121b2c6cd4109894200a41548087140a1254686865d0b1e343a043c029272604e402782a9010e31cc58b93431312362c8d78c4106e5021e25082a9272604e438b8087163231d49a189891af6363405f90d110de231c0b180cd18163322043c7590941013e0439393009d021e027831f010e12840848acb00520aa4587854906ee2a8a0c0c0a90d65013e043804f15de00a48be916b02f20aa468380a9014e13fc681938d11a620448f08468809f013c0c041ad81860dea027c04f035a1284084833905b2296c6cd87370cd5013e4fa804e835b27c4027c4a102120ce416c8087009e00a41548a5b16320dac58d854b0f1104260278c3d009e0424650808727262b72084c02905521284027808715ba0cec0848cc309fe320c4fa8cca8213013c043917d15b9021e0c08087021206b412291451882152c11942458942021c26782b516c508ce2658d8e835b042425080870682296c6cd854b228a31d2084c4a1010e0d0452d926d246a36346208c74810f013c61e804f010e332c01482a909420d0c05986ff01b202449368cc9037a11a2043c04f00520aa42508bdf0cba231c4698cc9019a21ec28e8c3d068602cc3c088a102c201a415980f30245013e250804f010e042432e818180520aa20adc6531169021e043810980520a1c02782a90a9612842b988d310f646bc57787dd1595021e014804f09420aa404384df235e12848f182a9020632ec0348781189d021e06182a9009e1dfc35284a10fc20bd426f8d0c809f00a40278287010e2c6c0598c76810f0a1c3c68087163202cc63a40878f1a0a1c1548507010e15d446988cd10f623ec0848aca821b20dc220410989421a948828aa30d5e08cc26e40878166030c15485070eda0a1c250857511a621ec04395d307c213745b140878552141c2ba88cd11f61a1c99c8b62809f013c14384a10552021c0868b1b0f1a2c6472a88d3102203640488108821b040c39484a1055206f40ad8d9b021a0b3c86888c7019a212c4ec8d0f2ba60d6c34382af035a31da0adc2a9037a1e340ad92351b19056e25082a921a2231c06689d9235e3432043c0c30d4a0914763404f850e0aa404388d321a215d42b98e5509ae1514291804f16361e3458c404f82b6013c45c8824809f1ca41548103021a1db43c68d8d009e12c492a93c1229d043652c8d8f0302366a043c0c309420a1c352882910220364048878b16362764687877905ea04e41ad83030172021c23794e502191e2e25082a908d21e343c581bd13b24b74686478b8f1a0a1c3c58b188f1b0b3c246c7c109191e2e14384a102134b74577810905762a8a084c28709420aa446b81088e6f12846cd830b1a1918ee185800482a7054c10a8f5c8c3713bc29b8def1c521cdc70844a1894204cc30d831b018600a4154855f0c761514250861b22d602a423480911829186e0bc84a1818600a451587cd094212543c644a18186))) (q (ReplayFast.packedGroup 6 0xf7c03944a787be129a1e1c3df07850f261ef83c8878b0f7c1e2441387be18aa027c413009d102e205804e881b103402743bb8776013a245c48b009d124e249804e87f70fec02743fd87fa013a1d9c3b3009d0fce1f9804e87df0fbc02744098c42013a202c617009d0ef61de804e8807187402744018c32013a1fbc3f7009d0fe630f804e87af101402743d58806013a1e8c409009d0f2e1fc804e86631004027406f80de013a038c071009d0c9e286804e860f0f5c02742cb87aa013a154c519009d051e06688c70996576a020c147017e2d042a586cb0d6a0aa40208004855302fc5a086cb061646bc57c40bf817e1db401480e1066249b433a40bf817e1f1407040bf87961ba437d870b0e0602fc0a3c029014902fe3b69585064e0aa40a38a911b561594150849b193202fc6dd41479066141c2b888cb11a6227c43d958f06e60bd4acc82cb0d0e13740a3897f0935051e2b6814712450aa63b682a916661f44ac242a9805202943b682a9015a087c1e886e90cfe0e840a642a985520dcc39c836b167e1b2c15b8b23005202942a380e1005202943b6856512aa266c15091a705a21a1c37486fb0936195a154cb23005202942a3876d0aca25549368307167e1f444cd82a1234e0b4434386e9093625cc595804f09aa0acc15447d18052038239cc02901c20c9c5918e07167e229459980a50a8e1b2c8d78373056e21743b6856512aa266c15091a705a21a1c24d86e90caf135459542a18542266a1f1c3e31d15114e32b881b03b2114a34ecf5d0d9e101a2fdc7fd004515fe35287e089530f644ea85f90afd0cce27794f681c3038419980e7014a132c25190d1118e03342548495046e17961b98c0b0e6d12a626584a321a2231c06683c1a5be1cda199c0e7066603843e0826985660294265824506e60ad45b68c0b019a231c4af42458e3a1f0c28e90cd00d2041c08184cb02e202942f2804f04d2269c15680230fce12a41228dc71a6e1f446d64245814a0d0c5ed86031a420f0429782448bcb4efc469881101b602cc254cc9b09be3162070c7e1246a039c07080a48667029407383330fc248d4070c0e10cbe208c2a9821f0dd217940de83a10cfe3712199c0e706660dcc07c8341014a039c26594e3191a13fca1943338f82029407393b30f860ccc69490d112623162199d3b304760cf40978dc70a8e326c2fd88a081c3029433a87e101ce0ccc4a780a50fc2039c33a8333246a20cc3b685650a0e06f42b8846929460c6c463831d025203348698a4706e60b1c7838f69120a00dc07080eb072a1ce44e082b110250cce2b28675014a0acc28b869d037a0aec15b801106e611a418382a901222eac5da804f09520cca34ecdab11ce231c066869d1a6a4b7c64c469d9b56239c46380cd1932302c34e494f9b5632644738931a31a2282491c159094a36740658c851b7624e40598ece920b141c2b888c729c603348638c588a273adc5af8ef2870b15941c2887f022a0c6c2a0923506390e1601f8edb00de159428b8441246a0e12207c40f009e144c731488f889e534a1f1d0b307c6429a43cc45111dd13ce27989768faf103c52047c385ea08dc3f044918922013a341c9230d06255a2cec64f154a06f45d642558c02167412a804e8f7b02b40a64739a4163b2c08e851b88d2146ca5a46ef8a36013a061c0c3131111c64b689690616261217fc6ef08e2265c732427585aa0bfa12cc25904e91b1609c83048d87223c1b44699996a0d843de45a78e72013a2becab106162a7a130c261209d144e81d83e32089126626587e08823104402744558aca1f0a1fac905257a0eda18cc499009d09b63bc80068497397c75380d11db906ee11085d3146905be24d848880ff0d8450e807e82c721e43f0410584da05140a48163020a06ec2e586c3042a12b405680990412099c3c987d714862d3c9d3862b2b5605bc87541bb842a259a082c26d02c61b0c2e58149028a0854256851308aa0c6434c81bb07be04144b3894f12ea099c1d787931321058e10a81630d9225220b1c16300760fd4039805b005209b40a48145063219e412543f582c608541368149028a144c364857d07ea259c125c4ad049605b42d3871d0fc1169e3c988e905a211aa289c2151291058e1368163042a146c0b189490292051422a86c90afa4c5428989088a9f1754235451393661e4c4c34163809e153c0b1826f08aa144a136c215127905be36185a6820b12b40b7826d28421d3c491893103aa253a03ec01300fa0412341c1d112a5169ea5a851b007600a42e586830fc2507c2d38791147a17ba341d4b50a361adc0b880fd0761058e362816284df103c137804e820b04143414a45a2f21f62521c0c7011a1e442a14a4187c6013a155d0d11192226c4b983a30dd20aaa51ec1010aca10542c3882e94774af40274a398202008a51ac2212a860862519c31f10461f9c2d1853b034e22c40114a3182e21e968d284690f4a28be0808836865f083c230407b859e040c28e872104ea25ac03d832e945b00ec2344a2b815a071a514c13306a116262c4804e87a70f4c02748eb911207c478746558782013a153c55f0a2212c408182c70e52573c15388b1071a1102154c2a9048916fe2df878311d61952314c71d05aa0a2c31491c68a3f14a428f929f21a5213608388368187030c42643e18186) (q (ReplayFast.packedGroup 6 0x132c15c401580f600542888b5722fa34e41028afc802b01ec00a81d1068208e42b2831310ca09245118a1f1a5613fc86892830a3e231c46481290256033444d882f10464ebc0488d1907560ac2124c34100f606f443391f302524a0c5c4423983a201ec69c820590ce2e420e8c07b03a234b457e90d12502234c19b887b24562e420e8c07b0aca27d457d82b70e322a7c3f586410081062610d804081d31dfc03d827f01d2158c0568823130604a40a381d10a2246dc0c486e90566149411c41d180f607441a08cd7250634aa0e8c77f15f62f1c11c4147904604d40568563099605c428e82d51466168c27c871b0e3e069c0d48cbb0b6a11043de83c900dd03a600a807b01d21e0c0a384cb13e207445068a0901822bc486888d50cfe0d0446380372506033409584e1275d0746329817790a601020a3c07b002a03a43c182f30a961dfc68c88e7118e03340a387990471051e8be80e522d634ac04880a909fe3052074c07b01d2051c68c8cd70d2e0bcc57886eb22fa31520a3c0e900f6132c4f880c115e213fc1a080f911c648ac5c340e980f6152c47388c71192234c46680cd11363a1443d88fb01d21cb426589f1028e1e1c29585270ec21d8c3b290d308722bd449f893b07460ea427f885300820a4435886870bc605ec2ca833711ba48ac309414781d20b5428e807b11ce233447d801510a61c74067804081d301ec2a580e9028e1bac5c7837718b5051e03d88e711923a1446380cd0a960bcc3c3861f0a56024486980e515f503a603d88e711a621ec4648e851136152c07486e905e61e1c69585270abe564ca2e40e980f62d446958b8919ae48ac4678af4802b03a48be814701d2157c03d8b510dd248d400a82b303a208140bb882f025208e41a0958884732bec1798afc840b51d408a8229111907461028a2682ef03a4a3a855f0a224dc438780ad00662d4400a826509620e5c088879d060e4f04389807b002a0acc0748b510dd2051c39a8445136e346200ac0e90a22051c2af827f00f6145c0c49371002a453c3fe8099147100562af851126e2145c91a870f28ea12c40a885a3002a03f403983d526ee05dc5c78a9f0cba2e420a8c51116a209ac0e88151021e1e720e8c55f0a224dc4a3a806f034302b4019418980f6145c5a886e90a22157c13f882f025204d42d19389088204048a7806f0a0a4efc46388cb019a227c869958f15f5051e26580e981d20ad415b8b8f13e203a40a382b51711051e15a807b0a8e196c1a08a9e81d301ec0748147031201ec2a38bf0831309fc57a8d2d03120dac6954147814e01ea074c07b0a962fc2053c17925020cdc8cc89b7014e030203dcb8b00f621c4425814715ee45ac940828701520cdc6548c5704721a1c0d08d31230603a20d0c14715ee0a1c654917d1a4e01ec43a889f028227d4699414780f621d444f882902b2051c69887ff057655fc271892f0dd2197c5a88d330fe6349a0a3c82902b201ec43b880d10e2228c0668a170e3a1474429804118ae557c45b8c0b0166567465493231a3e040c16783d310a251340d08ddd1a4e0d4c124407b9052051c57b955f1052051c57b8a17245613741b78ca91a620acc39081030a3a214c2658cbb06a6349c62b88b700f602cc428829d04923ba476b8ddd03a21adc771424980f6095c42988b7020632ec265851d2ad6032c02a85f1131a126c06281a704d61c043f388ef05c20caa0a3c9f501d3315c1438ca922fa349c940833701fe45ac0bc8a171a6646942348d310282201448686ef10ae220c14482490b55039e24983d3081502962af882e81170f4c2444041805201040ac808b014a039c053838a814b05e4020408b808205e4020813323e602940cb8041028e0d740ac80e701fe45ac8be87a30602022c3fa910d1e1e028489f8f930b3254f42348b4f08863e5c3c18dc6814b01040bc8469012209a402081330636029c2a28099013e0dcc45b804102660c6c2af80a704d200a405288ad018e049c2d7867d076e02a4074826b1b6617d40604373813e02640488041042a22b409380a900522f9405242698aca260c02042459046129211dc04f296e10320a3d281008103860998822817f02b44174041808202fc01480a501c226b40a3852323a2231c06685e50052029405f80e1135a051c29191d1118e033402087e105ea0f0424a421787a6120a0a3c02901c2010439b8147118e033496f8c0b048a12520a3c029014a03849df88e721a227ec2c484a281c308ec07080bf042e34dc01480a50082326c0a392de8477010407080bf042e34dc01480a51ba206f428385530ff636b210bc0e10052010405f82170fc2374417a8a1906e5085e014824501c200a402080bf01f2326c13494e281c300a4052804104761de40fb80e105ea0dcc07c834117b6085c3108cd1227e538c30e8c84842f00a402080a50476038417a83730cba326460580cd2686231c10b42458c2e0dca11dc04114e6010401480a50cba0914301823b193218860148041017e09a2122c02901c201040528bdb0cba02fc50d8d351a421c7416a86290c3a091434c461f8aa24bd230ec2d50d4118660cb88a6810705140414617a44e1f0a2bec57d12c904fe09f88ba872f0e5c008406d83b201b228cc66d0e2110a63be842880fb002c03e450d8ac623e226ac04310f10f7e0c988e880e7) (ReplayFast.packedGroup 6 0x8242344077844201dc12b42b9a2ca11a2157c29d127a076ca0594132822101c18a8f59095a45941388f57062e26647ad86310b7d0a760ed829504c6502c20341db855e3d547a581db053a3902157cf55107e3d2a14ec591007a016403986ef1bd6502c08189ae84af181436d804084931f2c0f8c2fd0025016e02d804083a314c44cf414d8632008436d41298122027c04c818117c903a61e98493238503562058385009d01ee24d848080b70aa420482c920e9004e009802900f5005636888b6802715b40098129002a016c4f8824906d603a202dc129002a27c409480150e42147402d806f277e234c4088069057223f202dc129002a05c4426856d01aa239c46388a3002a1c8408181710a3a004c0d1810709f60f3402d807107a60fdc16584150882008c1bd85310aca03a4579928903e2270a02dc015099615b447388cb11220b3c034801300e6016c37a8af50e0603a206ac013002a03542b68b8715e20534417856501d1053600a82cf020605c429a8415071a01c44198a710cd10356390810302e2147403485630882068c3f382f700e200f401f84fb0a0a4efc0a683cd119622441f5860124861b2445b850080b714144b983a30dd20fb4300832a802b095c1578015030e14e40e890d111a6204443d8117058e041c08180690026016c037883703460a740de8a9f0e52272426e405b81aa095c1578015030e14e40e890d1119243d4163805b00e600f401d803f08b60ca40a682e080b7016c12b82af002a061c29c81d121a2234c408811700d2513415ccfdb0345095e00a8069241611a4377809104ad0abe288855f122251d4258801502061ca447e89cd09f5035606a82af13ea159400a818700260b1c91a81d1241612fc8ce86ef17120164ab382bb066e216a157d2351a55035603490d111a6204406a89f5053b2bec98e8c5a81ab159400a8187130603520c3c2c70a2d035686888d31022159403480d50602061c13ac06f00e23f6c2204187837a4344465889106a5035686888d3102201a47ed8468802b01a42b68013002a32b406a8565246a329c86889f51196243c448800d13a211a418d803b015a04d40118ca300de23640cd40d58ada004c00a8cad195e197456c916b22fa05e40548ca7003e0352094c56d002600540c38129195a0abc657865d23a209d456c88c922fa43d4653815705390abe2b68013002a04a44fa82490437086c187412982520ae4a8e830102f243444658891055e06f486686ef06a7236454f42af82520ae4a8e830121a2232c44884ff055e1bbc1d18b8f0d760622157d51d02f22bec15c90d111a621ec081801302460acc157430182f20b8410f865f07321ef2170cd19037a2bc215cd51d025205e491a81d0855f228462d424f8daa22da0e8cd2b037a2bd2094c01302520a24a8e8d2d02f234ac32e8af48253074425c82af21a2232c448889f118e03340098539219a5474377824f057201041708d1915f6208c0948a4718b50b862a3865d2ae22074578864d07421ef215cc24f057219743758a3f153d0ae668c8afb04e60ed20e8c4b9055e434446988110a724334a8e86ef049e4ad457d8b8f11564c8a0c3c1d10ada061c009427595b2038465141d18a3a15b44f890cd0491004e15c856d00261cec0e8866b099609fc4df88b921a2231c0668c0b0f91004e0e887dd002621bc47388cb113e11a413a80a181fa28ba009c1d10fba02840048013020221cc4df90d11196227c13ad51d04ea047c45c891711ae125c37741d183a20b842a9886e85c31f740e8842d00220b844df41d1857219ac2b6873b060207444374301857215b439d84cb137e0454034835300e20c021a9d0d11196224427f897307461ba41f6860104210c0615c856d0e76132c4df90d111a6204403487dd00de105406e8091105e068c2b284a106021ba4192c1150e3a08441fb816c860315b433f90d111a62044465889111923a14463854709fe045c08782b90e7601a433580dd012210dc0d187872bca1c744f1823909f50b86234809100d20ae433580d501661f2215cd17d137e4344465889f09fe1f744fa853913e222e448b8a2524b2235a14ec6ef11050a2628890cc84ff14741f8426980420102124c66b002a2b62123c5d90791081618384fa81d301ec0e8818701d2210423480910491061e03d81d10a3a056400a90cd1976328c07988e7118e0334399959081d301ec07481d10a9600540878205030e09246528091131a1c7451b4187840a01ec0e882d5099605c428e81590e42041c1a98269131a068c19284fb1162061c03882cb0882008c1d281f1019613f20c3c7210a3a13ec03d93bf030e23242f785f70bfa43d419582470dd20cdc5ed8d1106fe3472134c069012220dc0378257a73a4efa102c07b03a20b540b8851d040a024401d809904921c8408383b10046016447e95670c3a0cca124c069002a01ec4138ca2840b01a403d81d10996147400a81a3040a328c65388e709fe232c448948704730f3493a83d2840b1474390806900f6074426584fb079a0f4c28293bf1196234c448881107ce4c7462a83a318a107460b8851d015a051c4118553131a040c39090cd064a14ec1da82ad13aa00fc2da814c81d301ec28e8015195e43342658d2d10fa434200ac0e904fe00544f881d106d62bf20e8c01513e209fc1b5807b002a))))) (q (q (q (ReplayFast.packedGroup 6 0x7f436a86c10e0207c20a6c14d0fc2104c48f906520a20b7c0fe9008829b02b40108e15029a05561f484d307d9053644a88911022232c9df8db712662cea0a1c5090c1a1cc448a889307d90276056809d0286158c2ee8045045a0cc40aa819301ca4334220814702020c1c351804f0916032c175409d8ac61774022822d032602720a1c5630bba01141168193028602761e4830f05fa1ff404e84408287090401083310632050c35f81aa82870c641ab8241008a00842b185dd045a053410681fd0da2118c27384230285053618c8357008a00842b183310bba05540c9814d080a1024109822b22ca161c14b81c484270554109850b0a85090612083578a82208a120c0210ac60cc412083570dba06ae515916527de06aa1abc0450042177411681550326114418c81c70792444c18782fd0bf5090601085dd032607f41208021041a1b0411588228287064c02781bf09ea0c1c1d2802302861ff21a9c0cb039d050e1388142866301142ee80ad099246d218bc60b20890c563f084131f210c3e13891b685fb01142ee822d020247d4138812285d701142ee8155045a433a15cc8b729c10a961ad8012834b1b54020419585f6004a061c90b06d101963cf80c30df22edc4c0405f881e065402281550bba132402f84ad015a095c1db80330bf2540c37e8327074a013c32180650829017e2ee8045045a0bac0e385d70356017c0ca81a5008a132422041a585d606ac23481a3131a0a944218369121609bc36181df03490a9615c86c5149605ac50e9411054a25aa15cc2fd0572004a180cc17054a12a406542eb85d606ac02c93ff2812081c12b42eba7d20d5c8b3825684871afc12142998532001216dc5db202a0b6c81c42e9815a19ea170c1f105d10b2e0ba86cf082107b60f680128533144c16d8eeb1d62034473841f1853207c215cc3690d8609bc16e82db158e3fd2157c17b0fc103be32480ee853b0f8c1b4429985321fe2128c199032e262c00982e904a20a6616e82db1fed09460cc81971316004c3fc82e8845f41ec83c86a720f907260e4826e845b1bbc28883c884173ca420841db80e2076a102ce11208a17bc0ff40858402083404241db80de008a0eac1010409073e1f087010a25072e11a84a505520f4c31141c986d21b0c0cf890a837f0b2c02741b3882208d41f1419d85b217c203bc6710db2010203ac4a50005015e02b86d50005015e1068091000637cc3318f330d821b4c7ca8f91117e075c0e681d91eda3cec03b8e46805702449df800311a608d440880dd01b201ac01582010daa1b047a38f95045a2d92015c0690d4a3d7436486cf0d7a3d5c1c38f59006618c42ee80751e5900562f6833480073d4c45b8f53039e3e3c00a81c91bde11a435f803b1f16000c02c81bf038601cc377810306e9000e7c381cb1e6200547c1803900ae3d1479c8fb1000620ac93940158396015c015819d002a031c22c8218833b00ac02b81cb033a031c00ac0151f1d0676015819d0d8e3d4a0cec02b276239142e7805703963cc47a2888d1ea6085474e807901a23b3c0d99167033a3ce44158831041645344358f8b03aa0b749a0402b9ea600ac23441d583d20c4c317877f0cf5069616e8012805700ac10a8f8900823e1c3538f8b2682015c7a2888d033f0cdc16e80e39326004a015c057039600ac0d28f8e8057015c0e586a51f0e3d1402182151f1218d401580e300e6015402c8ecf1e723ec43e740e38d4a072c10a8f8900563e1c7988def0662038c0cf8fb103ae06fc4d782991ed5067e0e58f311f1e1afc7c5847911be20b40cf40e383963cc47c385bd00ae3d1402a80591d9e3ce47d8883c8057015c7a286350086072c7988f870b7a2234722802b03b2216403a80e3106a10b47c686f12a6e13142ec90db0986528c18d80330efe11c420a8307009d073e3688f8e83973d4c106846883933e1c72287d71f0506ce0e581d91e72459c7c34191835a0882071c5c30f065054278405788d208047a9403d940e0644509402f8d8a0b7c009402d805a094401781db007a004c1318579294500f60ed802f005a09441318998805f00b40718f35039e3d2a016c1db005e08bc720803d018e071c2e88f532ab200b40ea80571bd61adc7ae403d807a12b40e48e41005e08bc6f58f4b03663d4a01ec02f0b96390411781db043200f46f5829d08260cd4039851d00ae17ba14ec02f07a23d4a117c22f1ea50a5e296846709ce11aa14ad5d3002508be9bd802e83b7076c72080e31e6a073c7a581db005e0a548b283151ea608bc7ac8e99127a081c7ab86311eba1d3c367841307f63d44175877f0f061f8413894da852b3904128c25103963cb2128c0e31e69076e15c802f1eba076c3a785551ea5076e7a581c981c63cd40e48f2c83ab00bc3a68f5c81df4fbc24040e3805e038c7a98deb26f60a7a071c02f0be63cb40718f4b03aa503472040e39bd600bc2f99429281a070c7a9889d0d3a1d4a03bc03b00b2065441b8415297e046c089829526ed00be0ed8f5500ee1e1479a81cd1e5a09c47ad82b91e7a0a5c2568e9904c601e47828f491332038c017825110aa200c342809701de10b425c849d0be90a5e0e68f2d05723cf41388f5b0b7224f47ab86350f06098c7a489990dc216fc1898609120d01de6f581db053a0abc14b82490572101c02c93ff00ee) (q (ReplayFast.packedGroup 6 0x57e01e832e82b707bc009410b88c200f4110406193a647ac277806107b203141d287750a1903262b180ad06fa108205ad5bd0025026e009898b07ca077a047c4b3011d01de202804080c717542e7825680bb00a4000404b8616056a01fc9e9016602d463c400182be00fc1f783fd079600041dd83b30096145c00d404ba19a066c8be91410dd2132c258826500960e5c08f94a5032e222c124404b8566193c2ce93c111ce1c4c4639469019a2dbc6058aae8037157c8a780a10299003e29f85410272220424440018036000426a859f014202b4048816b001e06840af803f07de0ff41e5803d0742193c41982251192234c466889b10f6204447d811f0b3a048c21d90f10566105c02e84ff00c62a9c2498c1501ba01040b188b71226012c0368fac80c706f4aa38b6e80bb258c55488a116d1006e00084d50b3e028401f83fd197500060d0803d0442000400d88b6800300f40d0822102d6003c0af803f07f60fbc1fe83cb0b2e042c352849301921b0436a809b019601dc18881f10002070c8a8805d0382018c151897882d7176426a801b021700f40d081c4819300f400d85d904f5026e35286c10daa3efc48f93e121763a3460f90bc801f003c00d85d90b3200f48b5809b03063c3c13d82f12501026e01f815f001e45ac249809101520c641d080d91012203444d88cd044a2ebc5d483b91765009606382f1036900060128ea51d823a441188000804b13049b58fe8803700fc24983190d4a06840af83fb07fa00f426a88ef0442002400580250d821b5406481cf00ee49cc41a88bd08fa006c2de86110bc6430200dc5b70c2211e42f081c31fd1003e0998245034200fc1f7803d091607f400d84d511de0764234800b001e026c23d816b0c4d026e05e84890c4a437203bced51c9e0344751401b83fa006c45b8e1c803707f401f83bd0b3e166c1fe813303420fec1f783cb047e01dc08582cd0026026c00d809904be0a643da84fb02d2391c76980d11d3d026e31187b5013501de01f83fb034207f403b423f88f601de45b807683fb00fc0d083ef079600f40fe859f0bb20ef40b18213047e1c74311423f81320712109c59f096e14dc33e84f30f5e12220fec1a1007a13540e2c8b70441068601f83ef007a175422781fd0926084c0e28133047e24240ec898d08d220bc2b281a1146a0abc00e8488847f04cc249844f0baa0f2c258855f047d07160e281fd0426175426a803f0926113c5a7879309310716109803f03fa124c22785d5007a068c120847508f611a40e2801d0be20bec51a41c5931a071415781370f26475c0628009111d090610985d5007e07f4249844f07de090433d87950f22068c01e92dd116e0b0a109c03f03fa124c1fe82131212223c004800b048e031415c42478426113c484803f03fa124c2ea803d026620bc2b288b71469090631c91708427084c01f81fd092622da109c03f03fa124c22785d50796084c2af84b11eba051411fcb5704cd084e01f81fd0926113c2ea83fd007a53842f892dd146907f6227803f07fa129436686c903fa223c258803f07960ff41f785d5089e129436686c903fa223c109917d0195084e7ae94e10106084c27d80a10222145a109c36308d61ec412841fd8012002c02180c929c107ee009830b0ccd07d606389090431076629f853109aa20ba0d0c5d50a29057e01f83fb07fa00f40af81a0838b26344178565055d057e01f83fb07de0ff41e5803d02be00f401f83fd07f60bfc1f783cb00ba384c6fb81d91ba50686619824f08a5057e45b86d5017f0e7402e8e330fb6375a02ec29b2aa500fe0fa805d02be06842af803f017e46d20d0c03d02ce0f0c11f8220807f057c0fa803d007e06842cc823f036900fe0af805d03ea00f411081830baa0d8c3648033007e3c3ca70415f80ba07d436686c10daa057c0d5855f16a2176426181a1006620bc4c6857b0012002c09981c4835700f40b381ab0179057e0fa86c102be1b54872415f83ea1b3402e803d02be157c0b383c5078602f400585990bb2191c0fd415f83ea1b0436a81fd105e059c05fc1a10bb22d4202ec1f5007a02b4227844d02be1f9436086d500ba02fc0fec541027204cc380405d807a02b4139842d0d4a20bc05e8541027204cc09b835307c207ec43f90a120de3eec75b909f0c5e01720fac029007a08d445b815e83e3376c6eb80d11bc5073e75e8eff01a23a320e2c0c5039d068602181a083570f141e1800b2805059e02180ad078905463868246829b23cc22040458926010201ec03d076e17740228033029a00f41db85dd008a00cc1938193099254cc17e84410142048a0a6c19300de10540a880a4828715e4009409d86ba004a03fc167002500f602281930ac6027401e806f00b302b4220403d8052027403485630bba0114116833103260e841e4923523ea1c24187826b015a02940728441055a015402c8143007a1f8445b87e7002601fc16d403d815a0394234898d23ea09ac91a8013085a064c01084c71c2a05340d5857d076a2ef4185803c835703942ed87ad054e1ccc0cd892112f60a0c4ac414d838a004a0a1c713015a1f9c072898d23ea09ac3748709246a004c0a1814d0c02182c0208021098e38540d58683038b07f436a86c10e020b820d5c0e5131a09ac0c981ab038e437403b87ad054e07d44ed8edc8357) (ReplayFast.packedGroup 6 0x42202cc04500b2016c07388e7118e033460581770ae9016e00780450192003c02c804502162d44a3a85d9074214442af81870a92239c46388c9019a226c96f8139014a02449b890f102ca00cc02d89e48217003c014883301ce239c46380cd25be06240bb87290782076451b89e481cf003c064c17714010116007805900521cb428380c9106615c446380cd008a1f1c60592df13fe062439483c103b228dc5024045801e016428380c9106615c4465889f037a01143c4810b01ce1c5c0c487cd02821e2a085c5070ae22324a8381890f99039e0738788808b003c02c81bd0006141c06488330ae2231c066872d25be042c02240e781ce0a6a085c02903120b32073c6e912e60386377920a808b003c02c8507019220cc2b888c7019a4b7c60580b3037a000c39689bd01c206240228a0b01961bac7688ed3058a07140d281c12575032600781bd0a0e00441a889b113ce2e1409c405980b206242c7405981921acc02c8943054d032602c8b510dd2042c465889f02ee1c44283925912c90166007877f0216232c44f88c921ea280c34d81770e22053c0ab8b6707420164359814112c9016600786ef0216231c4518a030b62250c014810301922774065805925124d6c1e68687289a12dc0d185c71bc202640ed82ca8193039c02283d307c601dc17583730191042e00788e71405038647388c921ea15d44de81570556282a069c60318fd03269c083a48173003c17c40ad80821b7a042c9dd037a2792030c00f1b5e06f45934041801e27b402985208043062456b400f84da038400780ad035a018477086931cc602144e980b90082008205cd1bf153501860d6800f010a02b4085837d05a6034c05c80e100c102e607080ca810b06b404280c90f5602e4056800f01a60c4443f82f7034622c2020c041001e0c5a064c00f035a413205cc0b9015a003c064813d035a086205cc0ad0082003c01e822b053a1ebc0e4404184da010400780ad043d0106020808504d202e409d86390b9609a40568041035a034c23585ed08ce1ee41c7850d0b6a09343a586e70856098c10c413b84d2172c042813b0b5a0ba40d680d282770d5c2e5837d109102e63a780b8808304ec0d68040827704ec007904c8277003c056815f043200f409d415f8052057c0b58041063e02142bf8745015a003c3168693001e162a0afc00f0ac602b40af845f008202149e18029099615fa0afc283063d010618f815f008105ae007816a82bf003c0e1815f015a02f414185848083003c056804082bf003ca16815e84db003c1c3422b801e00f41038460843f06b408541bf8dde02ec0ed81be810b1584007821f04da0214115882e84db003c10f816b815a042a007c0ad001d004e1368012808305ac02040158d4a0052047c08f002507ee16c81fa83570b640d543e98d4a4d7218fc31f00250c5635283148487090c02042e98d4a0ba20e5c6a503950cd63528334846b1a9411a425984b2004a165c2cb008103be16c80ee87cf1a94252405780ae010203ac6a500e903a60748040855f1a9415743e58d4a104a102c6a504090f8e201804083671a940d940e781ce01021f0c6c500250f7600986a50c2d0f66214801284ab095402041bb8d4a06ea155c2ab00250f5616c88ea87974e4c00943c98d4a28d20b1c6a502c50dae16c836a846f08dc00943c588de0102043c6a5010d0f0624f8012827f04fc00943bd85b2218a1dcc2d911110ed635288ac87670b641f043b1a3ca004a161c2d9058505960b2804087531dbc009439d85b2199a05cc6a50171077e0ef8012865b004c352832c873319dc00943218642004a0fbc1f700250d2e352834a816302c4009439785b222a20ffc6a503fd0e2e337801283071a940c14387898e01021c2c665002507ce35281f2853f1a9414f417f82fe01021bfc6a50d190dee5fe801286eb1a5402043738c1e01021b1c6a513650d863e9801286bb0b6428c435b931e004a1a9c2d90e650cc6352950c865f0b64787431985b24fba133c6a504cd0c4635283dc861f192c020430785b2168a182c6a510d90bf616c888a85f732d400942f58b4a0102178c6a522ad0bae966804085c3262c00942db902a004a166c9fd00250ae635290ae855b46d400942a3a5ba004a14dd14300250a66352950a852f1a94223428385b2192213dc6a52a4509ce352912884bf528c00940bb8176004a12dc6a524d5094ea4e801284a34acc009424f8d4a25f2126c6a5049909264578012848f47fc0094245a35e004a120d1b9002508fe16c87ee83fb0bd400941f18efa004a0f7c773002507663bc8012839f1b4402041c58d7a01020e1c6c7008106d61828012827304e400941a184b6004a0cbc2f1002502de129801281470b641b0400f8052003a02cc0b701662772007c05d28ea003c3228302801f0164007802100ba011e0d3804680b3003c01086ef00ba0c6402c83070202028c208414787f216ca051c05d19761ef40d182d32a9901662b180588043158c43f806f00e2145c220400f88d20084253856300ba107c23282d3043e51d4181837d08d646d4411898d0346065c0d093c1001e11ec3db80b904fe051a007c1a31046158c00788b729c2028c1ee814c834313dc23b8cbb01721eda0cbc115022e05b415683d90ad21b8c1ff402180ba00843de41838e9a1ada0b5c0210215))) (q (ReplayFast.packedGroup 6 0x3f5c0004255a6b20002128c79700010936007847e8493244c00042438c120002115c00f19a9087e00789e083f7003c4ef41f18ca200020eec6530001073e007858d0001072600788ee838b003c50341c3801e369a0dfc00f1b5d06d60078da88357003c56f40c1801e03020d2c00f140506860078b248313003c590417f801e334a0bbc00f140105d600789fe82d7003c4f94165801e333a0afc00f13d9055e0078a62829f003c4f34143801e2c720a0c6ab000104ee35680008253182c00041258c0e000208ec57f000103a6007897081cf003c5d440c9801e2a92061c68f0001029e357800080fb1ac40004077801e30fa039c00f16c9019e0078c7c80b7003c3e34057801e2c9a022c00f159900ae0078c7e80470c9ca294021918a0cbc35c401f813a04a2000c01f000245f407f916b02f200844c180e513ea27c41818531131214e40118a0b0f9a2014496401f8042007a011c6ef01d2239200fc00f00020f2c0bb82870efe007c8be883322d602a40bc80e50ab6008c0168a1512c626944a38a07256a1c64001877b0dde05fc0924023801e02440148db30056015a010c01f000245f402283cb0616029c159800122d605e40728023023a1fdc01086ee808b003c00f800122fa20cc0c4828702ee1c9c2b888d310f601140a08dae808b007c000916b01520d54072401f800205dc0118179008a0474377917d13061594181853908d2007c8b5855b02ce019c106820100b601cc03b81cf088501de8b5917d003e1bbc4c18565060601140bc811d0a72156c234816700ce0834100807300b6504410a85450a6213a42ef807704860c3c1e282f480ef003c2558469012200a40ba826f01860ec418582e705ca36a46dc83a3089101ce00794110aca00a416282652436050c33e817500e609bc061830b05be2ef42ff889680cf003c8be817908d2059c2ad89830aca0474181916b0052019c1628265243619f40ba840f00e717341c0406782f245f44c18565060614e400f80290762016c4c8830b177a373c67585ff03b9016e0148dc11766322c4028cde808b45ac0bc851a80470004441817908d200ec8b5805500e6488c4c1853101d1007e0148521003e008c019c6ef1c71008e0148521003e45ac0bc8469023a1fdc010c05500e5007e007917d005226ec4f681790566260c00f85650dde268c2c0871922da123a00fc00f056645f401489bb141e27b494080ff22d605e4441898308d20154298856500fa00ec4d1868b0526123c38c92230b0203a2000c01f02ee003c0108045005200045908023001e011401480011642369c12280c92b7e016a000c00f008a00a400080330c9e019c12280c880cf03e415a94e300b500ce00080450047180c02d4001801e1544022802912a22cec073834d096251d45a8855f0a221c3c3748001061646b4495887b0b2604ec5724001801e14443878b510dfa157ca3a8139016a010c0198023074a01dc0148001013206fa011c0430176144425885a103e20f642a1802303b610940ea90cd0382032c03340e781ce003c0148b3b0dd601141858d79125621ec1b8864e81cf00a459d86eb0a0601141228ae52b1e246443d86e515a1034e06282168043003c014818902ee1e7a00fc0d302ee0624010804501ce239c46388d3019a21ec00f833d25be053a00fc04501ce239c469887b02ee0624010824513d6007c0a7d1631939007e47388d31022231c06680211816551c37c801e81cf003c0bb8189004201146d78a6b00c2141c00888330ae2231c46980cd10f6039c122814199aa1b9464040e7801e062414640d3801e05dc01080450cba039c069800f0cba05dc2a5824519a631fc1bb8bac81cf0114010865d02ee239c46388d3019a21ec26f8245172e039c605810ba4562dba073c02102ee01145cb8bdb11ce234c408887b118e03344fb89f91892336c05988a1148e551c98e8161025a04ac048809501ee07443f880e910c20b0205bc139054607bc1d480b722ca06d2052c00f190100860bb800f01ce141c0528021096251d45a8855f0a221bf43879235021604ee08182c705120e3401983f32899042e5a886e9066e011408582e103b2038c1ba815b109d042e0fd82ed073900860c4800f014a0cdc01082e10176039c2838045106615c4469887b1196224444f824503b2092407183850342056c4f7813b0576042c56f8ae311b21bac40e87f303b609541d0871306d21ee40e2825082171b940a08ace8043003c0738507008a20cc2b888c91d0a029419d8021008a0a3c56740a581ce141c02280a502160c2c22582ed05761ba43758b511551042e00780e70a0e01140858b51246a1ba44ad8b2711ce232c44f958f054e2baa085c00f0a0e0114419857111a621ec26e81891561029600780e70a0e011408580a5106615c4469887b0312091457586e515ad029609c84b128ea0d4405292350742018404888e71192226c864813d882e004a085c0e7008a4744469887b09ba091409d8b510e4a042a09dc04503361c8c179410ba8ea00f41d4819a81cf003c0228b2511ce234c43d810b01ce0914574922b155d039e0078b25008a06245a1810b11ce23247428549235a1534073410b808a0d74122858315d1039e64180448193003c014875480b7003c0148556808b00a4022817701590166007870503550116022805902ee) (q (ReplayFast.packedGroup 6 0x1bac374811d026609443c440fb8aa2022c9ca88cb113e2324742850700961dfc08e81dd0b620a4434380fb0f0e563c3b09599158903ee045877f023a096c0ee86e9069a41ec83b902100ba08a410783088117012c56a877f023a239c46488cd1d0a23ec045828d0211022e0ee826880971dfc08e804b04e20a4c3bf811d03ba239c46688fb02761a1c04582f706c1022e0ee88e7119a23ec09d868711923a14099877f023a15444f283610ece09543c386e904a226e407d81dd11ce233447d813b0d0e232487a889b0aa236cc21f879b0152105c04542718aa21c4417b81fd15d20ddc557404b83ba15449ca88cd11f609c412d877f023a09d4147807d058a1a1c1b086010aa24e544648e8503ba1d9c3c386e90dd61cbc025902120ee083c02e872b075e41ca13ac1dd0aa24e5446688fb04e22324742877f023a2594146869703fa066a138c24300f9096e3bf81ad04b509a609d82678d0e0d8212dc03b023a413402e82352086416479083930ee10946011829d216908be2a882b3045e0bdc2b988d3119a21ec47d836f051e0cdc343832c845f08bc128817915a20b5449c8c9484a30ec4568805105aa3252117c2b306165374146422b83ba0f1a114c4cd28e608d4193411b814213ea08cc9d71e35044e0ee861e807706b40fc8029023a00ec011904c807700ec0fc825a804708d402e8022817f174c13d84b104cd00ee01481f9007604741328271022622cc08c8453045e1bbc05f41199e1a3e447998f63006a0afc9394113858e07e408e827100761ba415981790232046c229819b06220dc42a485731192044c0ee81b38c3e0244112411b823a0bbc0d983a1017e066c18883710a9215cc464889b1d0a0944089c92d156219cc5df403b84ca046c01d84f9022a000c0148469145a08d4114806f28a60c0c1a7403b835a0d5c0898115045600ec132826911fa0d3a134c52f0a764bc2115c271044b06b40dd41f98e921d2c39f828a82ff08d40bf41bf8ba6073a0dac5d5039d06862ea829704da07820c8c1ad2041061e15a84ce8303406c3ab894882ff0e1c02e83d30b4d050e1e98386814b15944ca82a10c9a0186343813a80af04cc4178091013e02640c080d8805727d4007802b066e0ce41a0833f15aa0adc38c94690dd20b843b683210f42056c32682d1109e1a1c134402b801e239c469887b1192226c46380cd0a92296c32d922b0aca00ac1898865155e451486993af138a271c294812b025a02bc91a82ad0fc6323c04883aa805746c4557400f801e018402b80a513ea050c52d802a82870d0419f8044805706840158c41246a0302052c1bf14b60cfc052405780ae132c0604057a4da018400789f100ae310405240618052003c0da806124da070a030c9f5031256fc033400f80c2003c09880290aca260c0c4878d038602dc1608310826300a40b2400f80c2003c098814302fe27d41b541438ada1cb44fa821b035504c62b283cb035601dc05983430dfe0364936809102fe06f41ad400f80c202dc030876d050e1e340988b510f420304112800f0c9a13fc46388d3119a0d2c066887b11f604ec34383b306de1cbc0d092df005504c603086e9246a003e030878d050e1db408181870aca030418f8225095613fc46a867f118e232446988cd019a21ec40888fb02621a1c1d9836f0566003c377812300d209d2007c56d046a064404881d10286036c0548485001d050e03480d11e52276424081a1008a07e40a1419197ca0374054800f00d20d62098c03702760c5c2e08131075a16ec09280db034202cc01541318ace2214443881711da19643b58633113204c407540618456040c01481b503220a1c16380610242000c11a86ee875304740fe43a5825e0cf42ae4191805206d408184cb13e2089465d805711a601a4408931d014900060c88000845f454c0004015802a0002025c22f000100fe0258000801f003c01f439d801e0fa40004315862a00021c7c00f25c501960078064871b4ccc00041cb8002003c0e54335866a000211ac00f046a00021c3c001001e0f9a1c2c419000101d6000800f00e90e0600783c2855f0abc00040d5801e03521bfc3e50001081610280008477003c11d437d801e0fd20d9c00f036600021bac3dd00010dce00794b68377000400781ba86e3003c2ce43638002003c1e4416382c60002043c001001e021a0f9c1f300010d7642f800086af000400783b48023003c0084355801e20021a6c78f00010236007808c86974c94000432d865a000211ec23d00010cc6000800f06950896007822485230a44000432f801e1e7a067c0cf000107fe0ff8000863f003c41941838306000218ec6bb00010c5e3a180008623003c3274173801e05ca14fc29f000106b60d68000861f003c5108000860b003c1bf800083f307e400042f98002003c1b142f7926a000217ac001001e0cc2179c6610001099e000800f04cd0bc63ea800085db003c1db42eba6720002174c00f060a000216cc001001e0bc2169c00f06390b36a8b80008597003ca6942c5aae20002160d5d100010ae6000800f05710a9e26d8000853300040078298852f0a5c000429d801e261a13dc00f04f6000214dc001001e1362139c00f04e60002149c7ed0001096e12d8000851f4a54000428d91e20002127c24f00010a269db800084db000400793f284d3) (ReplayFast.packedGroup 6 0x1042b788c91136007c32680910646025a020c01f00820ba400c82a90e3a06fc16a875a8083003c00f80190e3a18e4120829511ce231c06680410f9a282c605858e8083003c00f801911ce232402081d902b60f8432682d504221ba413581b28083003c00f864d0043180403e86a911fd007e02084690272010418d855f0122008404b801f001e239c464889b03ba187c21e84bb1e1501060078041009e01742b6838700ee008400c81d90e3a44fc1ce8473014a004c00f81dd1c6d0296007845d02da06b4a704041801e239c46388a30042006402080a5017e02b475d8eb903ba02d43e689a1070a0e8c4da882705520f4c034840c815b003c01080bf11ce234c40880ad0f9a551c1e5858e817f003c05280410ada00840ec88e7119a23ec4698811003202fc3e680c9046a06b40e381ed01c205fc300840107f21d14053838b0d0e236c0cb817a81c307dc034883901b64c74054813f0b1d03260d680c1801e535c82340bf801e077405681ad208d02b60d6800f003215b40ee8041014a02b4007823500ee1c741c18e170e8a016c08785a6815b003c00c856d046a0aa40ee88b50e3a239c46688fb05aa033a052c041007a0002020c00f0042239c464889b012201041d0843d03ba007a020c00f0292024401088e71192226c2a4801928a2010404b80a5003f003c04881f711ce234c40885490f9a551c00f858e814b003c04881dd071a15dc09e4097801e006438e88e7119a23ec469881113421e24aa3869b017e0a3a020c00f02920064a28809111ce232437481f90e8a1d1c020897302262682020c091001e082c034882680430e6400cc0190042010404b81bd048e003c01080970ada008c00c8507008204740fe8a0b0bd61f3204bc00f0042014c00c40858ada0042020c00f0042006401480850082141c6728b850e2e003c010801912720382042c085001e00840928019005224e418a4085801e00640148041004215249ca88c912721db40428097246a003c00c8029008200842a493951196227c28389bd059a258a04bc00f004200a400c8939008215249ca88c90eda021492a81b10f1102160078565054e0e7c374864d02c62582010c00f003200a40208109012e00842828b84804300840428a1100a1025e1228021801e15d400c80290082152407d40198052008438889f5003100860078029004202b42a493951196224444f80230b1e141c04292350d36025c007894300a20e8c18e896480a3041c1e986ef289a014486640978d660b344b24021801e008c4fa89a30a0e15249ca88cb113e021408e802114160b34496402183fa44ec1af8e1f0d3e11ec010408b8f6605ca042c029010a02b40bc800f004602144d18565015a04cc18d4085870e000c0bc800f010a01d447388c711460e142d88939021102161c3808b010a000a045c00f004627d44da4077846a050a039c00f068e4c0c473406789a2003a02dc2350caa0e1a028c1a30132076a027c1ad20990116027805d082100ce47d828e8033003c0118988802308d4001400f8022003c074814f00520064060917d16b6022a00cc00f0052057c86888c711a62334066881111f600cc02d800f034a0044074814f25be551c052813901221f041aa80188067003c00889f501d1003e008800e804f1bbc11d4011806600a40138051002206240d5854b0ae6234c43d804510d20322008c179002101460858244804f042c122806700a207ec10f802700ed0146014810b00a1019e014803301f201cc03394e3056a039a039c0330a96061c8a28072804f00cc5ef88d31022231c06680b306861e04523954702c2009c096812b012e03dc48e410b821600cc185801102f200a40c4854b0cb60cec022410b80660c2c01483a50c06019a028c24502c9012e0d6893c8023012c019802902ae0044060810b038601440c481210a7204c2090c033056e1c644a683ca821700a40ab87a4809728c43bf856d023a06b47ae40338052057c02584cb0182434446380cd006605d44f881a51816016a019c15f0996030486888c7019a00ca05fc6870481012e0a7804b22fa022e1aa8010809703040af90d1119a23ec4658891113e232487a84ff0a9605ac0e2804b02ee48dc375824305d612f451f807d0e6218c401b81f10e29012e86888c7019a13fc4f881a5006605d42f5805a806727c40d2823725be016a011c25b00461dfc08e803312360c2c0ee907b2042083c13980b5061100ce02580330046022c67482b51775022e011804b151214e41148b3b2b760a32019c0230576096c0258053155605e400182350115008e025877f023a077405681330066157c1288023017e42d2019c04b0a4226ec17880ad04b600ca045c0ff0dde0482025c08b05ee022c025810b11ce231c06692df0211042e04587670096096c3bf811d0aa207749ca88c91d0a1e1c49c81dd0efe3e4c16c8f128117012c12d877f023a022c0ee877f027224e47c9835104f60b6478a408b81161dfc08e810b03fa15d2085c08b0096154407dd1450211022e02588e711a621ec04580fb04aa0d040854255845203ec0458c4884531dfc1d440fb8096239c46688fb11a6204412d877f023a077409d868705f613ac27c93c72639022e32e804b8efe047404580fb0096141c1338290809703ec2a8808b272a2324742804b0efe07743b3828d0f0e)))) (q (q (ReplayFast.packedGroup 6 0x7407187bb109e05ec10185d902c5008e004904d2066018c3d6822d231d008629885590aca157c0f0832d07020074031401384661ebc0d69032800b00a400c800f03ba1dfc00988b5000a008430082e90c5e18fc011894905e601f4492820f03ca23dc4a08845036e08aa011c00f03ba004c45a877f00420ba431f85cb04da001433c81f30371008600780050efe077400988b50572008446289490406008c137940d124a06e446887af04462572011c00f0032004c0ee88b500460e842ea822b12960382010c019001e1dfc117800503ba004c45a8937129223841018215041e24944a2894100f2075c018882b229a078c0f3828d0c6e00cc4934005801e00840ee8013116a1dfc02081cf0c7a09b403b83870912008c002817f2ad608d415481ad12ce11a40879486800b006400781dd002622d43bf8041039e18fc15c80230c020bcc002809b0e8a041419b804f08d1010600781dd002622d42e585d3004608d40bf82a903d60454025403f95a2030c5944013801e0064009830b035a07dc011871d000637ac02d80a108d1004e007801906161dfc0ec802303ba0b54009833706ca077c0ad803f05d2013201fc00f0efe008c16a871d03ba084417a804c8027004c01f81ad001e008c38e81dd208e385c03b816d02fd00fe007801900260c2c01f8041054a008c16a851d03ee1c740ee8745035a411c70b80bb04a608d402d81d504fa09e40508619038d004e0078019007e0c2c01180130e8a013e007801903ba0104009860100fa240443d836f0aa223fc8ac857311ea03343bf82e90c7a18fc2e582b9054a008c01082d50a3a07dc38e833507fe02ec13e829b034622c4192808f197602a407981610eba2b92009c00f0efe008c16a81f703b208440df863f0c7a0f841358259035a06ec0508013106e32ec708823500dd0106007877f00460b540ec871d03be056c02082f505d2084201fc00f004607743bf851d060a06b482a40218052003c00c802100461dfc38e81dd07960c2c1468929124e24ac40788fb10f604ec1b68687066e05ec17a83df0a66015a010c00f0032008c010877f03ba22d401f809d00fe01041b2804f045e1d3c3a88263067e09140d680ad209e3eac0e6819a809f003c0ee804d835a407a020c00f03ba06b481b4021801e077409980210ab205f40a98f928043006431d800f06f6008a00cc1ad0031007e25b88370345006600c926d001e008400f804f00821f342c792df2342239a020c0210032007c02687210ece019c036804100bd01b628e801880cf0b2400c405f91ce003a020c00f03ba152446488cd1d0a23ec3c380cf0c2900860078019003e008402780290dbe284c3ac8337009a1c84059804113460a4c4e782fd059e017c28e8ee11c22406c1808655262604a4405405f8052283c11a8050809f00841af804c8043006486f8029001e013c033802100be019e0079281009a007c00c81dd061e1f341a48e0b0ebd017e00c804d0e420cac3af82f51c2d013e007928100320134390801f072e268c50981dd206e039c07082c90b961c1c81a404d8032007c027871d009a017c07090df05ea172c04b405f8442031c04083b8809b017c00c80290e3a013c00f80a300820d5c05a804d0442031c8238e170102027c0e5404d803e028c072800f06ae193400f80a300be00640148185009e024404c809f0192049c51480a9017e434446488d3119a0e7c40888fb01ae01f4034804d00da18040bf8fa680bf007c00c805f01461c7401480671f9a37ec7ea823500ee0e1c02d87c10f5e0aa44d4816906ae156c3114067809e007c00c823f2826070406391830571017e027801f0032017c11f81c1018e165c070405f80321c7400f89531f920d4c16e8fc307aa03fc8c2404f801e007c00c804f014a019c86f80e90662077402f87cc81d3013c05280190e3a019c86f8fd101cf175c14c40678032013c052871d0052019c234801f014605a47e68dfb00b5038638e80e0814b019c23480190e3a02942eb80c901c3437c14c40c9803e05e405140a5801e00640148185014a02fc86888cd11f6234c40888c7019a019c234803d003e087405a80e1019224b43b3823d0dd21a42070c01f0e2e240c0bc85b0819304ec03e823103a6036a033c019095a019c10e8029016a019c0c280a5017e434446688fb095a007c8b2804f116a3fcc09d807d05be089c30090130f16098c1cd40bf8f12258c0d789bc816b003c0ee83310f9a06bc49640a589960062033c4ad22ca013c01e8019043a00a4265800f003e3f2c7e18fd11bfa254c17382e503ba10bc4d080671345017e1a28fc8809f0064a14940b00be00a40bf401f801e006400f84cb008207640148375134626ec0ee81ad030a013c01e80a528520704a0582ef057209842d340a59fa23f2c10383e11e2209ac2f4404f809e0064014801f14260dd40c281ad00820d8c11085970b9617540e086f71f960c347cc404f801e0064014801f06ea06140d680411346077426589bb009e0aa4056829b05aa0292056ce172aa63f42052c0190052007c0d68a1306ea0e24052874504f902962f382fe809f003c1d18167046a40ea020d26d0031007e00c926d0082007c15c81d9027202942cc815b0c7a0f84272804f015a09ac11240ad866a025a052c01f037e0ba404bc01905aa0842027c00f0a92) (q (ReplayFast.packedGroup 6 0x4748bb40178dde011200ac099035a0d5c04f85af00260004248817f05520f4ca4384b50a6e38740a5821302dd004e009800107ae0f444414013800a00041fd83d10922005400b811d0e8a1cb40d6801301a239a4730883b1c79004e0008491002e04741fc874f0e8a09dc200846707a20fec1eb8013035a006c1ce82af066e1d0430081a3024622c4079801d00fa19341b381c6803b003c00288f511fe03348ac816111ce2cf200dc0050e5a3b7c773883b1d85005e0078001002e0fec00983d7035a0c1422b4017801e00041fd801305b206b422b401580260054009800107f6124408e8745035a00143968ea91d5a20ec74a4015835a3aba009c1ad001e0014048800107ae0fec1e8860109220f4c1ab8013167a15242b98db3119a23ec1248537084a51d40508123166e13ec01d8147023a0e4a009c0910c02004c00780050002124434380a711fe456440788e72a8e325a009c01300020f5c1e8849107a60ccc8b880150032003c00280911b6602cc5b88187005a312c49c827f193900560028357065e051c08d40138032003c002809100021244054839d01b236cc4038b3d019a4ebc4ec829519d500060028013002a0f4c3778001081a102c038806f0036005c43f8517082a068c3009475005207444c6882f03c211542a28687167a2cdc27f8316803700541e986ef250203fc4c1852f0a621b5c27d4017801e024430080690052000c4138017021e04544a8820d0ba2007c82681830409005e007802900d202440018827021e04544a8801f09f617bc13e873d03fd0026002801b001d0006002800f002a1bbc01483d30026005c17680010122010c484838f004e072406a80690b32167c004801b904e2cf2004d16b250216ac0d680248003039400b82ed002a1bbc1e9800901aa06840004009802a0dcc004800b03a2034a00bc0150abe45f401e801b03a2263415681e1042e0c6400b80bc803700140078091002a0eec5a8917d0dde00a4009801d12b62cf401d882700d2006a00eca3b002b00c400a809f003a059c0a88b50803b003c0029475002600c400a803313ea00a4001803712a22cc41d1896f1e4e429c81d8fbd0402085401a9001214a2304418881710d603ac18980df05ba20dc84b83db003a1ebc2434037801e51d40098031002a00cc04880290a9215cc41388c900d6226c87a8037074625cc1948323214e1ba416a864d02c500de01889f500262aa2019c00f012227d4014837d041a51d481d83a31662209c0358aa8802b0054018898d0346159415681ad058500560e880310aca064c1be81a9034e11041ed8481090606b400a8055081d00c60098031002600cc0bc80028067003c002809100522cf4413806b156100c600780050052039459e85490ae6232c0188b3716a251d426586e907420a245a14031801e00140148b3d0a9215cc46588910a0a0e8c18e8ab08047030475540138066008c00981ad001e00144a48e0f208e3c6c01e80c120763aac1ca842f086600dc8b28fef0062267414040318032063c2b5812f05ce00c444c80af01562084a0b90c7108a03d43f440338032003c0118013000615ac10784ad040e00f44a48e0f20763aac7f783950126025421a8431031e3c6c4c681d1005e00cc09782e70062226405480af1042085c86383a301ea03b2019c00f000a00f481d81e304d6211449c904b0fbe171408c86f2806300642b5812f13b20b9cacb402f9fde2524017900e804706b40028031000625247088fa7004638442ea803304120d8c2b2898d05860a8a019c5d503ea08642af8511028a26ac17c8793209900c60028019001e004c2b581ad129240ec7d38395031600e401880331fde08640488f1b0fb220ac418914d102e21ac189833d025e0b9c25780ab0562079c07a841b218e2084a5680f0806700147d38949148a0064007800504123aac21884350c7e3e9c01c818b0b920e5470789490ad604bc0ce87d91dc220ac41882b1103203d48638821019a226446382e30ed21dac2b9900f0b2a014c2f086ed2096174c3714031800a06b47d38e111292000c011c221208e031c04c814502923c6c460883110d60ef4189401380320d0c30d8013004600c401981ad000a252481d8a451f4d00ce0d6801900620d0c0018159206640ec1ca80331d562a1404c84ad050a4594096812b018a3c6c8238fcd1fde012401b818d05ad00ce007801920760e5401880b30686024c04a80c1040e3fbc0c78033104a291c0b0812b01ee1fc442381e90c5e18dc0439049049a0652019c00f0182081c7f7903b086e203447d80db00d2103c300829f0282089c7e640318032003c0598343000604bc96f8a85104a024440688fb01b601a4018840f033a40ec0608601053e081c21b81411f9a089c7f74031801e007436190970c0210dc03e40178062005c0624031801604dc04484e50595005e00482cb017228ec0d04013803200f41a1800302b2004c09792df150a209404888fb0046067400e8017006200cc05e80ef09ea0f52019c95d0c9a080c2ea8ffd05be417c0cc80330b520de403d84f5053100ce030884e80631db43bb88c3036a02f200bc53d084e1094141824d018a02f43df80170a9d008e0598020802702cc0098021835a3b82009c01902b2000c1a180b30c36076409c80130042150c2138425018a00a40fb81d90046) (ReplayFast.packedGroup 5 0x2e00381790aca13b408181010222043c17e83530a2e00640a6800b018a06b412540038006040c07f82fd06a606b47a740038052000c11a86ef08d2047c048806900a9002601480090022001c02f88d310f6007c00e8073002a0acc007848d0099003e003878d003e017c469887b003a005415988c7019a00cc26b803900461bbc394800e804708d40428001008a207a007c007246a145c02f88cb1122056400c920b219a068c022806902da276c0078c8e803f001c05b801f0043001c98280070a3a02c402f88d310f6159400a82b300320ab200fc0070aca001462481bd04bd006604880a1278e0152008c009000e017c4698811118e03342b292df002100260148009000208d40038035001249b464a8a890166006401b805119d2007c5dd4019800e1bbc000926d006a0064674829505b60a9423d803a8033001c2b28c0b104a2034008d54701220ab2004c007006a00249368c9480130564059838701960082003c009000e00a40bc80108013001c01482350002032c0258020800f00a40d68007001201d2003c00700120e1c826811d0e5a008c755802d00321ea40218219005e00f481d8f1b04d600aa021d04d023a0aa4396863f040e0ba40df81cf1f4e41140f585d522ba0da441a83bf117a10747e6401980120e1c826811d0e3a006414c874f0baa21fc1b440239c22252410480831fde1ea40cf9032800f00241c3904d1c22047401180990086023400387a70f52095c3a780188087008c78d872d1c22252401e916520763fbc0cf90330116095c3a2802b8086412a011c221007a008a00cc18100310016002802b0031003e11c800e80af0e140074055904e003a029c2ab001d013e3728018809b086c00c404b800a0572024c46d001d011649c800e8087001441d4041a456006201dc9cb003100e64ec8018806f1a2400c403580a6003a019d0c7003100c621b800e805b025400740278746003a012c549001d007e15a8018803b0cf400c401b8672006200bc33b003100561b7801880270adc00c4009801200540724009802a004c000849107a600240bf871d02e201bc00f816d08d10026007800500020f4c2488013002a002400b805d023a0cbc47388d3119a204447d80db0152006c3778045022a068ca2680650321006e00786811f0a122421b80608013004c1e98009002f01a400b4009801e00640028001002a1244004882701ba201c0668c9706860af496f81ad1d4e0a9467540158026000424883d3012206b41ab80150036047438e817f014201bc00f805a8037003c00c80051eba1bbc0228069022a209c810832f177a0ad49218cea802b00040d68491002a))) (q (ReplayFast.packedGroup 4 0x2cec01383cf00261c641ae4005800e00a44fa8003002200040058ae512a248d4598800519762cec2818aab059a090c48a88fb007e029a002c0070aca044407e80a1000a0ab2008c0070052000c4fa895100ba01dc11a86ef001e104400a81010142011c0084015800e00a403b82350dde017400784110c02000c4fa800b15ca48d45988cbb1676140c555923d123221ec0278ad08023001c0148565088202843ce8837024632ec13284b704ba17bc12783a702c5003e0038029000627d44a8800b15ca1594034806f00e211045558091106e037405d880d003621dc020400b800e00a400189f512a21594083800b046a1bbc866806f00e20432005c007016e00a44fa800315a2005c0008391019600fc77e8efb1de1001618381a70299000e00389f5000e000c0f780b1004a15cc46388a30aca002c02b9235016e02ec156883701220284169805517ca01a40548cbb000a2b8c570805307b61bbc20894292975002e0038003016e001c0018021000a2b12001c0070052000c0bc800f0a2e00942b988d31022232c4488565001601a408b805501b600644178137026a076c11a8001002212344ed4011804a0494162803102a9002e014800302f2003c005914f02461474377823500b206b41bf840e801f00942b988d310f60acc00a82c706a5) (q (ReplayFast.packedGroup 1 0x440008b29000a01a400783910091001600389f5000600a491a8b3100162b9400880011652004c4a88005001a047c2ad850e8027000c014851d0dde) (ReplayFast.packedGroup 0 0x48007000600a491a89f51662)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41026 : (runProg 6 (evenMask 217) (s41026,get4 s41026 0) p41026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h40 h64 h76 h78 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s41026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z7612 u40 40),(R u1 Z3 1)⟩,⟨Z1124,Z4514,Z1124,Z1124⟩,⟨Z1878,(R Z5466 u22 22),Z1878,Z1878⟩,⟨Z2628,(R Z6426 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R Z7775 u64 64),(R u65 Z226 65)⟩,⟨Z1361,Z4686,Z1361,Z1361⟩,⟨(R Z2043 u111 111),(R Z5564 u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2784,(R Z6863 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3832,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1515,Z5269,Z1515,Z1515⟩,⟨(R u43 Z2244 43),Z5715,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2984,(R Z7169 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R Z4300 u84 84),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1666,(R Z5361 u84 84),Z1666,Z1666⟩,⟨(R Z2483 u111 111),Z5797,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3165,(R (R Z7376 u16 16) u64 64),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R (R Z7651 u24 24) u64 64),(R u65 Z32 65)⟩,⟨Z1147,Z4542,Z1147,Z1147⟩,⟨(R u109 Z1924 109),(R Z5488 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2671,Z6574,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z291 78),Z3677,(R Z7814 u64 64),(R u78 Z291 78)⟩,⟨Z1400,(R Z5198 u84 84),Z1400,Z1400⟩,⟨(R Z2097 u72 72),Z5654,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u127 Z2830 127),Z6939,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z3874,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u78 Z1555 78),Z5287,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2300 45),Z5734,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4348 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1731,(R Z5380 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z5825,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3209,(R Z7424 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R Z7671 u24 24),(R u65 Z67 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z4576,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨(R Z1969 u40 40),(R Z5525 u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2718 113),(R (R Z6767 u16 16) u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,Z3735,(R Z7850 u64 64),Z341⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z5219 u22 22),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨Z2178,Z5673,Z2178,Z2178⟩,⟨Z2876,(R Z7035 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u109 Z663 109),Z4212,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,Z5308,Z1578,Z1578⟩,⟨(R u109 Z2327 109),Z5756,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3083,(R Z7323 u16 16),Z3083,Z3083⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4405 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1775,(R (R Z5419 u22 22) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z5854,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u127 Z3291 127),(R Z7488 u64 64),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3586,(R Z7711 u64 64),(R u65 Z127 65)⟩,⟨(R u90 Z1334 90),Z4628,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z1992,(R Z5543 u87 87),Z1992,Z1992⟩,⟨Z2768,(R Z6822 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),Z3797,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1472,Z5251,Z1472,Z1472⟩,⟨(R u43 Z2223 43),Z5694,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R Z7112 u24 24) u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4256 u22 22) u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1619 u87 87),(R (R Z5330 u84 84) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2363 109),Z5775,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,(R Z7345 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z1057,Z4483,Z1057,Z1057⟩,⟨Z1840,(R Z5448 u22 22),Z1840,Z1840⟩,⟨Z2575,(R Z6146 u40 40),Z2575,Z2575⟩,⟨Z3316,Z7534,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R Z7626 u64 64),(R u65 Z19 65)⟩,⟨Z1131,Z4521,Z1131,Z1131⟩,⟨Z1882,(R Z5470 u22 22),Z1882,Z1882⟩,⟨Z2646,(R Z6458 u24 24),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R Z7783 u40 40),(R u65 Z233 65)⟩,⟨Z1381,Z4698,Z1381,Z1381⟩,⟨(R Z2048 u111 111),(R Z5570 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2790,(R Z6872 u40 40),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z556 107),Z3847,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1519,Z5273,Z1519,Z1519⟩,⟨(R u43 Z2250 43),Z5720,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2988 90),(R (R Z7180 u16 16) u74 74),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z830,(R (R Z4314 u22 22) u87 87),Z830,Z830⟩,⟨Z1672,(R Z5367 u84 84),Z1672,Z1672⟩,⟨(R u49 Z2490 49),Z5802,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3180 u64 64),(R (R Z7384 u16 16) u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R Z7655 u24 24),(R u1 Z37 1)⟩,⟨Z1162,Z4548,Z1162,Z1162⟩,⟨(R u109 Z1936 109),(R Z5496 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2678 u84 84),(R Z6606 u40 40),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z300,Z3686,(R Z7826 u64 64),Z300⟩,⟨Z1408,(R Z5202 u84 84),Z1408,Z1408⟩,⟨(R Z2101 u72 72),Z5658,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6975 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,⟨(R u78 Z1559 78),Z5293,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2310 45),Z5739,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7279 u40 40) u74 74),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4364 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1748,(R Z5392 u84 84),Z1748,Z1748⟩,⟨(R u113 Z2515 113),Z5830,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u127 Z3241 127),(R Z7429 u24 24),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R (R Z7675 u24 24) u40 40),Z88⟩,⟨Z1254,Z4584,Z1254,Z1254⟩,⟨Z1976,(R Z5529 u87 87),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z6781 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3759,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1443 90),(R Z5225 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R Z2203 u74 74),Z5677,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2880,(R Z7057 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z712 78),Z4220,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1586,(R (R Z5316 u22 22) u84 84),Z1586,Z1586⟩,⟨(R u45 Z2331 45),Z5761,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3091,(R (R Z7332 u16 16) u24 24),Z3091,Z3091⟩⟩,⟨⟨Z991,(R Z4412 u87 87),Z991,Z991⟩,⟨Z1781,(R (R Z5423 u22 22) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z5860,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u127 Z3295 127),(R Z7504 u24 24),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z141,Z3601,(R Z7735 u40 40),Z141⟩,⟨(R u90 Z1340 90),Z4640,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z1996,(R Z5547 u87 87),Z1996,Z1996⟩,⟨Z2772,(R Z6827 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R Z455 u74 74),Z3813,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1477,Z5255,Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z5699,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R (R Z7117 u24 24) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z756,(R Z4270 u84 84),Z756,Z756⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z5334 u84 84) u87 87),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5780,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3124 45),(R Z7355 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z1067 u22 22),Z4492,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z1860 u40 40),(R Z5452 u22 22),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u49 Z2588 49),(R Z6242 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3321,(R Z7565 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,(R Z7638 u24 24),(R u65 Z23 65)⟩,⟨Z1135,Z4528,Z1135,Z1135⟩,⟨Z1887,(R Z5477 u22 22),Z1887,Z1887⟩,⟨Z2651,(R (R Z6470 u24 24) u40 40),Z2651,Z2651⟩⟩,⟨⟨Z247,Z3654,(R Z7793 u64 64),Z247⟩,⟨Z1385,Z4710,Z1385,Z1385⟩,⟨Z2080,(R Z5575 u87 87),Z2080,Z2080⟩,⟨(R Z2808 u63 63),(R Z6900 u64 64),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u76 Z597 76),Z3860,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5278,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5725,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2993,(R (R Z7203 u24 24) u74 74),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4327 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1677,(R Z5371 u84 84),Z1677,Z1677⟩,⟨(R u49 Z2496 49),Z5807,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3186,(R (R Z7391 u16 16) u64 64),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R Z7660 u24 24),(R u1 Z41 1)⟩,⟨Z1167,Z4558,Z1167,Z1167⟩,⟨Z1950,(R Z5501 u22 22),Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R (R Z6669 u40 40) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3712,(R Z7834 u40 40),(R u8 Z307 8)⟩,⟨Z1412,(R Z5206 u84 84),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5663,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6991 u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4192 u84 84),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u90 Z1563 90),Z5298,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2315 109),Z5744,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3073 u64 64),(R (R Z7301 u16 16) u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z954,(R Z4382 u87 87),Z954,Z954⟩,⟨Z1756,(R Z5401 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z5838,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u127 Z3250 127),(R Z7447 u40 40),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,(R (R Z7681 u24 24) u64 64),(R u1 Z101 1)⟩,⟨(R Z1279 u26 26),Z4602,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1982,(R Z5534 u87 87),Z1982,Z1982⟩,⟨Z2745,(R Z6794 u24 24),Z2745,Z2745⟩⟩,⟨⟨(R u8 Z354 8),Z3763,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 (R u76 Z1451 76) 90),(R Z5230 u87 87),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u43 Z2210 43),Z5683,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2884,(R Z7066 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R Z720 u74 74) 78),Z4234,(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,⟨(R u127 Z1602 127),(R (R Z5320 u22 22) u84 84),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2337 45),Z5765,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3097,(R (R Z7336 u16 16) u24 24),Z3097,Z3097⟩⟩,⟨⟨Z998,Z4470,Z998,Z998⟩,⟨Z1807,(R (R Z5427 u22 22) u87 87),Z1807,Z1807⟩,⟨(R u113 Z2552 113),Z5869,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 Z3299 127),(R Z7508 u24 24),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3614,(R Z7748 u40 40),(R u76 Z182 76)⟩,⟨(R u90 Z1348 90),Z4656,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2021 u40 40),(R Z5554 u87 87),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2776,(R Z6838 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3818,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1503,Z5260,Z1503,Z1503⟩,⟨(R u107 Z2233 107),Z5705,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2971 u26 26),(R Z7146 u40 40),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4280 u84 84),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5338 u84 84) u87 87),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5786,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7364 u16 16) u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1078,Z4498,Z1078,Z1078⟩,⟨Z1866,(R Z5457 u22 22),Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3325,(R Z7573 u24 24),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,(R Z7644 u24 24),(R u65 Z27 65)⟩,⟨Z1142,Z4536,Z1142,Z1142⟩,⟨(R u45 Z1892 45),(R Z5482 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,(R Z6482 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z281 78),Z3668,(R Z7803 u40 40),(R u78 Z281 78)⟩,⟨Z1394,(R (R Z5193 u22 22) u84 84),Z1394,Z1394⟩,⟨Z2087,(R Z5581 u87 87),Z2087,Z2087⟩,⟨(R u127 Z2818 127),(R (R Z6920 u16 16) u24 24),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u76 Z610 76),Z3864,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1547,Z5282,Z1547,Z1547⟩,⟨(R u107 Z2276 107),Z5729,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3009 43),(R (R Z7230 u24 24) u74 74),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4331 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5376 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),Z5812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3205,(R Z7399 u24 24),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R (R Z7666 u24 24) u64 64),(R u1 Z45 1)⟩,⟨(R Z1173 u24 24),Z4568,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1964 u40 40),(R Z5521 u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2708 113),(R Z6725 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z314,Z3718,Z7844,Z314⟩,⟨Z1422,(R Z5212 u22 22),Z1422,Z1422⟩,⟨Z2155,Z5667,Z2155,Z2155⟩,⟨Z2872,(R Z7016 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4208,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1573,Z5303,Z1573,Z1573⟩,⟨(R u109 Z2323 109),Z5750,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),(R (R Z7314 u16 16) u40 40),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z960,(R Z4396 u87 87),Z960,Z960⟩,⟨Z1771,(R Z5408 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z5845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7460 u64 64),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R (R Z7687 u24 24) u64 64),(R u65 Z117 65)⟩,⟨(R u90 Z1286 90),Z4614,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1988,(R Z5538 u87 87),Z1988,Z1988⟩,⟨(R Z2759 u22 22),(R Z6812 u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3773,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1466,Z5247,Z1466,Z1466⟩,⟨(R u43 Z2216 43),Z5688,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2888,Z7087,Z2888,Z2888⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨Z1610,(R (R Z5324 u22 22) u84 84),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5770,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3101,(R (R Z7340 u16 16) u24 24),Z3101,Z3101⟩⟩,⟨⟨Z1005,Z4474,Z1005,Z1005⟩,⟨(R u107 Z1827 107),(R Z5444 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6066,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3303,Z7522,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3618,(R Z7762 u64 64),(R u1 Z200 1)⟩,⟨(R u90 (R Z1356 u74 74) 90),Z4676,(R u90 (R Z1356 u74 74) 90),(R u90 (R Z1356 u74 74) 90)⟩,⟨Z2029,(R Z5559 u87 87),Z2029,Z2029⟩,⟨Z2780,(R Z6850 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u43 Z531 43),Z3828,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,Z5264,Z1507,Z1507⟩,⟨(R u107 Z2240 107),Z5711,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2976 90),(R Z7159 u40 40),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(R Z4294 u84 84),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1656,(R Z5357 u84 84),Z1656,Z1656⟩,⟨Z2479,Z5792,Z2479,Z2479⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7372 u16 16),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z1093,Z4503,Z1093,Z1093⟩,⟨Z1874,(R Z5461 u22 22),Z1874,Z1874⟩,⟨(R u113 Z2614 113),(R Z6346 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3337,(R Z7599 u40 40),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7618 u40 40),(R u1 Z8 1)⟩,⟨Z1125,Z4516,Z1125,Z1125⟩,⟨Z1879,(R Z5467 u22 22),Z1879,Z1879⟩,⟨Z2633,(R Z6446 u64 64),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R Z7776 u40 40),(R u65 Z227 65)⟩,⟨Z1362,Z4688,Z1362,Z1362⟩,⟨(R Z2044 u111 111),(R Z5567 u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2785,(R Z6869 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3842,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1516,Z5270,Z1516,Z1516⟩,⟨(R u43 Z2245 43),Z5717,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2985 90),(R Z7171 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R Z4304 u84 84),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1668,(R Z5363 u84 84),Z1668,Z1668⟩,⟨(R Z2484 u111 111),Z5798,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3176,(R (R Z7377 u16 16) u40 40),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R Z7652 u24 24),(R u65 Z34 65)⟩,⟨Z1159,Z4543,Z1159,Z1159⟩,⟨(R u109 Z1925 109),(R Z5491 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2675,(R Z6578 u40 40),Z2675,Z2675⟩⟩,⟨⟨Z292,Z3680,(R Z7818 u40 40),Z292⟩,⟨Z1401,(R Z5199 u84 84),Z1401,Z1401⟩,⟨(R Z2098 u72 72),Z5655,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2836 u87 87),(R Z6945 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z3875,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u90 Z1556 90),Z5288,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2301 45),Z5735,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7251 u40 40) u74 74),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4350 u22 22),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1742,(R Z5382 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z5826,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3210,(R Z7425 u24 24),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R (R Z7672 u24 24) u64 64),(R u65 Z68 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4578,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1970,(R Z5526 u87 87),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R Z6771 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,Z3741,(R Z7851 u64 64),Z344⟩,⟨(R (R Z1439 u12 12) u26 26),(R Z5220 u22 22),(R (R Z1439 u12 12) u26 26),(R (R Z1439 u12 12) u26 26)⟩,⟨Z2195,Z5674,Z2195,Z2195⟩,⟨Z2877,(R (R Z7041 u24 24) u74 74),Z2877,Z2877⟩⟩,⟨⟨(R u109 Z664 109),Z4214,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1580,Z5310,Z1580,Z1580⟩,⟨(R (R u109 Z2328 109) u111 111),Z5757,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3087,(R Z7324 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4408 u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1778,(R (R Z5420 u22 22) u87 87),Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z5855,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u127 Z3292 127),(R Z7489 u24 24),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R (R Z7722 u40 40) u64 64),(R u65 Z128 65)⟩,⟨(R u90 Z1335 90),Z4630,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1993,(R Z5544 u87 87),Z1993,Z1993⟩,⟨Z2769,(R (R Z6823 u24 24) u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1473,Z5252,Z1473,Z1473⟩,⟨(R u43 Z2224 43),Z5695,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R Z7113 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z750,(R (R Z4260 u84 84) u87 87),Z750,Z750⟩,⟨Z1625,(R (R Z5331 u84 84) u87 87),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5776,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3111 45),(R (R Z7352 u16 16) u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z1063 u22 22),Z4484,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1853,(R Z5449 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z6166 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3317,(R Z7538 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,(R Z7635 u24 24),(R u65 Z20 65)⟩,⟨Z1132,Z4522,Z1132,Z1132⟩,⟨Z1884,(R Z5471 u22 22),Z1884,Z1884⟩,⟨Z2647,(R Z6462 u24 24),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3644,(R Z7784 u40 40),(R u65 Z237 65)⟩,⟨Z1382,Z4700,Z1382,Z1382⟩,⟨Z2076,(R Z5572 u87 87),Z2076,Z2076⟩,⟨Z2791,(R (R Z6873 u40 40) u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u107 Z557 107),Z3854,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1523,Z5274,Z1523,Z1523⟩,⟨(R u107 Z2269 107),Z5721,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2990 90),(R (R Z7184 u16 16) u74 74),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4316 u22 22) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1673,(R Z5368 u84 84),Z1673,Z1673⟩,⟨(R u49 Z2491 49),Z5803,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3181 u64 64),(R (R Z7385 u16 16) u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R Z7656 u24 24),(R u1 Z38 1)⟩,⟨Z1163,Z4554,Z1163,Z1163⟩,⟨Z1939,(R Z5497 u22 22),Z1939,Z1939⟩,⟨(R Z2679 u84 84),(R Z6630 u40 40),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z302 8),Z3688,(R Z7829 u64 64),(R u8 Z302 8)⟩,⟨Z1409,(R Z5203 u84 84),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5659,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2863 u24 24) u40 40),(R (R Z6976 u24 24) u40 40),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R u45 Z631 45),Z3879,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1560,Z5294,Z1560,Z1560⟩,⟨(R u45 Z2311 45),Z5740,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),(R (R Z7286 u64 64) u74 74),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4376 u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,(R Z5393 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z5832,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u127 Z3242 127),(R Z7430 u24 24),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R (R Z7676 u24 24) u40 40),(R u1 Z89 1)⟩,⟨(R Z1275 u26 26),Z4592,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1979,(R Z5530 u87 87),Z1979,Z1979⟩,⟨Z2731,Z6783,Z2731,Z2731⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3760,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u76 Z1445 76),(R Z5226 u87 87),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2204 u74 74),Z5678,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨Z2881,(R Z7058 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z713 78),Z4224,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1589,(R (R Z5317 u22 22) u84 84),Z1589,Z1589⟩,⟨(R u45 Z2332 45),Z5762,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3093,(R (R Z7333 u16 16) u24 24),Z3093,Z3093⟩⟩,⟨⟨Z992,(R Z4414 u87 87),Z992,Z992⟩,⟨Z1782,(R (R Z5424 u22 22) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z5863,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u127 Z3296 127),(R Z7505 u24 24),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3602,Z7736,(R u8 Z160 8)⟩,⟨(R u90 Z1342 90),Z4642,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2017 u40 40),(R Z5548 u87 87),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2773,(R (R Z6828 u24 24) u64 64),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3814,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1489,Z5256,Z1489,Z1489⟩,⟨(R u107 Z2229 107),Z5700,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,(R Z7127 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z758,(R Z4272 u84 84),Z758,Z758⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5335 u84 84) u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5781,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3125 45),(R (R Z7356 u16 16) u40 40),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z1068,Z4494,Z1068,Z1068⟩,⟨(R Z1862 u40 40),(R Z5454 u22 22),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2591 49),(R (R Z6246 u16 16) u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3322,(R Z7570 u24 24),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R Z7639 u24 24),(R u65 Z24 65)⟩,⟨Z1136,Z4530,Z1136,Z1136⟩,⟨Z1888,(R Z5478 u22 22),Z1888,Z1888⟩,⟨Z2652,(R Z6474 u24 24),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z251 8),Z3656,(R Z7795 u64 64),(R u8 Z251 8)⟩,⟨Z1387,Z4712,Z1387,Z1387⟩,⟨Z2081,(R Z5577 u87 87),Z2081,Z2081⟩,⟨Z2810,(R Z6902 u74 74),Z2810,Z2810⟩⟩,⟨⟨(R u76 Z599 76),Z3861,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5279,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2273 107),Z5726,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,(R (R Z7215 u24 24) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4328 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,(R Z5373 u84 84),Z1678,Z1678⟩,⟨(R u49 Z2499 49),Z5808,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3195,(R (R Z7394 u16 16) u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R (R Z7661 u24 24) u40 40),(R u1 Z42 1)⟩,⟨Z1168,Z4560,Z1168,Z1168⟩,⟨Z1960,(R Z5503 u22 22),Z1960,Z1960⟩,⟨(R u49 Z2687 49),(R Z6686 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3713,(R (R Z7836 u40 40) u64 64),(R u8 Z308 8)⟩,⟨Z1413,(R (R Z5208 u22 22) u87 87),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5664,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R Z7003 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4196 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5299,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2316 109),Z5745,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3074 u64 64),(R (R Z7306 u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z957,(R Z4384 u87 87),Z957,Z957⟩,⟨Z1768,(R Z5403 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z5840,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u127 Z3252 127),(R Z7452 u64 64),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,(R Z7683 u24 24),(R u1 Z104 1)⟩,⟨(R u90 Z1281 90),Z4604,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1983,(R Z5535 u87 87),Z1983,Z1983⟩,⟨Z2748,Z6795,Z2748,Z2748⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3764,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u90 Z1452 90),(R Z5231 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2212 43),Z5684,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,(R (R Z7067 u16 16) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z721 78),Z4236,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1604,(R (R Z5321 u22 22) u84 84),Z1604,Z1604⟩,⟨(R u109 Z2356 109),Z5766,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3098,(R (R (R Z7337 u16 16) u24 24) u40 40),Z3098,Z3098⟩⟩,⟨⟨Z999,Z4471,Z999,Z999⟩,⟨(R u107 Z1815 107),(R (R Z5428 u22 22) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R Z5982 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 Z3300 127),(R Z7510 u24 24),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3615,(R Z7753 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1351 90),Z4660,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2025,(R Z5555 u87 87),Z2025,Z2025⟩,⟨Z2777,(R Z6842 u40 40),Z2777,Z2777⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨Z1504,Z5261,Z1504,Z1504⟩,⟨(R u107 Z2234 107),Z5708,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2972 u26 26),(R Z7151 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4288 u84 84),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1652,(R Z5352 u84 84),Z1652,Z1652⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5789,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u109 Z3141 109),(R (R Z7369 u16 16) u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z1089 u87 87),Z4499,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1867,(R Z5458 u22 22),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3326,(R Z7574 u24 24),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,(R (R Z7646 u24 24) u40 40),(R u65 Z28 65)⟩,⟨Z1143,Z4538,Z1143,Z1143⟩,⟨(R u45 Z1898 45),(R Z5483 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2665,(R Z6486 u24 24),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z282 78),Z3670,(R Z7805 u40 40),(R u78 Z282 78)⟩,⟨Z1395,(R (R Z5194 u84 84) u87 87),Z1395,Z1395⟩,⟨Z2089,(R Z5582 u87 87),Z2089,Z2089⟩,⟨Z2819,(R Z6924 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u76 Z611 76),Z3866,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u78 Z1548 78),Z5283,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5730,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3028 107),(R (R (R Z7232 u24 24) u40 40) u74 74),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z883,(R Z4332 u22 22),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z5814,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3206,Z7400,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R (R Z7667 u24 24) u40 40),(R u65 Z62 65)⟩,⟨Z1242,Z4570,Z1242,Z1242⟩,⟨(R Z1965 u40 40),(R Z5522 u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2712 113),(R Z6742 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z315,Z3719,(R Z7845 u64 64),Z315⟩,⟨Z1431,(R Z5214 u22 22),Z1431,Z1431⟩,⟨Z2175,Z5668,Z2175,Z2175⟩,⟨Z2873,(R Z7023 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z657 109),Z4209,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1574,Z5304,Z1574,Z1574⟩,⟨(R u109 Z2324 109),Z5753,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),(R (R Z7319 u16 16) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z962,(R Z4400 u87 87),Z962,Z962⟩,⟨Z1772,(R Z5409 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z5847,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7467 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,Z7697,(R u65 Z118 65)⟩,⟨(R u90 Z1287 90),Z4616,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1989,(R Z5539 u87 87),Z1989,Z1989⟩,⟨Z2762,(R Z6819 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3774,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1467,Z5248,Z1467,Z1467⟩,⟨(R u43 Z2217 43),Z5690,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2889,(R Z7094 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z746 u16 16),Z4246,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 Z1611 127),(R (R Z5325 u22 22) u84 84),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2360 109),Z5771,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3102,(R (R Z7341 u16 16) u24 24),Z3102,Z3102⟩⟩,⟨⟨Z1009,Z4475,Z1009,Z1009⟩,⟨(R u107 Z1828 107),(R Z5445 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R Z6098 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3306,(R Z7525 u40 40),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3619,(R Z7765 u64 64),(R u1 Z206 1)⟩,⟨(R u90 (R Z1358 u74 74) 90),Z4680,(R u90 (R Z1358 u74 74) 90),(R u90 (R Z1358 u74 74) 90)⟩,⟨Z2032,(R Z5560 u87 87),Z2032,Z2032⟩,⟨Z2781,(R Z6855 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R Z533 u12 12),Z3829,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1509,Z5265,Z1509,Z1509⟩,⟨(R (R u107 Z2241 107) u111 111),Z5712,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u90 Z2979 90),(R Z7160 u40 40),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4295 u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1659,(R Z5358 u84 84),Z1659,Z1659⟩,⟨Z2480,Z5793,Z2480,Z2480⟩,⟨(R u109 Z3150 109),(R Z7373 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1094 u87 87),Z4504,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1875,(R Z5462 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R Z6354 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3351,(R Z7604 u64 64),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3380,(R Z7620 u40 40),(R u1 Z12 1)⟩,⟨Z1127,Z4518,Z1127,Z1127⟩,⟨Z1880,(R Z5468 u22 22),Z1880,Z1880⟩,⟨Z2639,(R Z6450 u24 24),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z231 65),Z3637,(R Z7781 u64 64),(R u65 Z231 65)⟩,⟨Z1365,Z4694,Z1365,Z1365⟩,⟨(R Z2046 u111 111),(R Z5568 u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2786,(R Z6870 u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z551 107),Z3843,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1517,Z5271,Z1517,Z1517⟩,⟨(R u43 Z2247 43),Z5718,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,(R (R (R Z7176 u16 16) u24 24) u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z819 78),(R Z4306 u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1669,(R Z5364 u84 84),Z1669,Z1669⟩,⟨(R Z2485 u111 111),Z5799,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3177,(R (R Z7382 u16 16) u64 64),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R Z7653 u24 24),Z35⟩,⟨Z1160,Z4544,Z1160,Z1160⟩,⟨(R u109 Z1930 109),(R Z5492 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u84 84),Z6586,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u78 Z293 78),Z3682,(R Z7819 u40 40),(R u78 Z293 78)⟩,⟨Z1403,(R Z5200 u84 84),Z1403,Z1403⟩,⟨(R Z2099 u72 72),Z5656,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,(R Z6958 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z616 76),Z3876,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5289,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2306 45),Z5736,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3041 107),(R (R Z7264 u64 64) u74 74),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4352 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1744,(R Z5385 u84 84),Z1744,Z1744⟩,⟨(R u113 Z2513 113),Z5828,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u127 Z3238 127),(R Z7426 u24 24),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R (R Z7673 u24 24) u40 40),(R u65 Z71 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z4580,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z1973,(R Z5527 u87 87),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3756,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1440 90),(R Z5223 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2198,Z5675,Z2198,Z2198⟩,⟨Z2878,(R Z7054 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z699 78),Z4216,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1583,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1583,Z1583⟩,⟨Z2329,Z5758,Z2329,Z2329⟩,⟨Z3089,(R (R Z7326 u16 16) u40 40),Z3089,Z3089⟩⟩,⟨⟨(R Z986 u84 84),(R Z4409 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1779,(R (R Z5421 u22 22) u87 87),Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z5857,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u127 Z3293 127),(R Z7502 u24 24),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R Z7726 u64 64),(R u65 Z130 65)⟩,⟨(R u90 Z1337 90),Z4632,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1994,(R Z5545 u87 87),Z1994,Z1994⟩,⟨Z2770,(R Z6824 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z420 1),Z3810,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1474,Z5253,Z1474,Z1474⟩,⟨(R u43 Z2225 43),Z5696,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7114 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z752,(R Z4266 u84 84),Z752,Z752⟩,⟨Z1626,(R (R Z5332 u84 84) u87 87),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5777,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u45 Z3113 45),(R Z7353 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z1064 u22 22),Z4486,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R Z1858 u40 40),(R Z5450 u22 22),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2578 49),(R (R Z6186 u24 24) u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3318,(R Z7554 u40 40),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R Z7636 u24 24),(R u65 Z21 65)⟩,⟨Z1133,Z4523,Z1133,Z1133⟩,⟨Z1885,(R Z5475 u22 22),Z1885,Z1885⟩,⟨Z2648,(R Z6466 u24 24),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z239 65),Z3652,(R (R Z7786 u40 40) u64 64),(R u65 Z239 65)⟩,⟨Z1383,Z4702,Z1383,Z1383⟩,⟨Z2077,(R Z5573 u87 87),Z2077,Z2077⟩,⟨Z2793,(R Z6877 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u107 Z558 107),Z3858,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5275,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2270 107),Z5722,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2991 90),(R (R (R Z7187 u16 16) u64 64) u74 74),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4324 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1674,(R Z5369 u84 84),Z1674,Z1674⟩,⟨(R u49 Z2492 49),Z5804,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3182 u64 64),(R (R Z7386 u16 16) u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R Z7658 u24 24),(R u1 Z39 1)⟩,⟨Z1164,Z4556,Z1164,Z1164⟩,⟨Z1943,(R Z5499 u22 22),Z1943,Z1943⟩,⟨(R Z2680 u84 84),Z6638,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z304 8),Z3707,(R Z7832 u64 64),(R u8 Z304 8)⟩,⟨Z1410,(R Z5204 u84 84),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5660,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6980 u24 24),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z3881,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1561 78),Z5295,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2312 45),Z5741,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,(R (R Z7295 u16 16) u24 24),Z3052,Z3052⟩⟩,⟨⟨Z936,(R Z4378 u87 87),Z936,Z936⟩,⟨Z1754,(R Z5394 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z5833,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u127 Z3244 127),(R (R Z7433 u24 24) u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R (R (R Z7677 u24 24) u40 40) u64 64),(R u1 Z91 1)⟩,⟨(R Z1276 u26 26),Z4594,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1980,(R Z5532 u87 87),Z1980,Z1980⟩,⟨Z2734,(R Z6787 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3761,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1446,(R Z5227 u87 87),Z1446,Z1446⟩,⟨(R Z2205 u74 74),Z5681,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨Z2882,(R Z7060 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u78 (R Z718 u74 74) 78),Z4228,(R u78 (R Z718 u74 74) 78),(R u78 (R Z718 u74 74) 78)⟩,⟨Z1599,(R (R Z5318 u22 22) u84 84),Z1599,Z1599⟩,⟨(R u45 Z2334 45),Z5763,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3095,(R (R Z7334 u16 16) u24 24),Z3095,Z3095⟩⟩,⟨⟨Z993,(R Z4416 u87 87),Z993,Z993⟩,⟨Z1784,(R (R Z5425 u22 22) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z5864,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u127 Z3297 127),(R (R Z7506 u24 24) u40 40),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3603,(R Z7740 u64 64),(R Z165 u12 12)⟩,⟨(R u90 Z1344 90),Z4644,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2018 u40 40),(R Z5549 u87 87),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2774,(R Z6833 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3816,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨(R u107 Z2230 107),Z5702,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2968 u26 26),(R Z7136 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z764,(R Z4274 u84 84),Z764,Z764⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5336 u84 84) u87 87),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z5783,Z2435,Z2435⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R Z7361 u16 16) u64 64),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z1076,Z4496,Z1076,Z1076⟩,⟨(R Z1863 u40 40),(R Z5455 u22 22),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2602 113),(R Z6262 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3323,(R Z7571 u24 24),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R (R Z7642 u24 24) u64 64),(R u65 Z25 65)⟩,⟨Z1137,Z4532,Z1137,Z1137⟩,⟨Z1889,(R Z5479 u22 22),Z1889,Z1889⟩,⟨Z2659,(R Z6477 u24 24),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z260 8),Z3660,(R Z7796 u64 64),(R u8 Z260 8)⟩,⟨Z1388,Z4716,Z1388,Z1388⟩,⟨Z2083,(R Z5578 u87 87),Z2083,Z2083⟩,⟨(R u127 Z2815 127),(R (R Z6905 u24 24) u74 74),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u76 Z608 76),Z3862,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5280,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2274 107),Z5727,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3002 43),(R (R Z7227 u24 24) u74 74),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4329 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5374 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z5809,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3198,(R (R Z7396 u16 16) u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R Z7662 u24 24),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),Z4564,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1961,(R Z5504 u22 22),Z1961,Z1961⟩,⟨(R u49 Z2688 49),Z6694,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3715,(R (R Z7839 u40 40) u64 64),(R u8 Z309 8)⟩,⟨Z1418,(R Z5210 u22 22),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5665,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R Z7008 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4200 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1565 78),Z5300,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2317 109),Z5747,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3075 u64 64),(R (R Z7308 u16 16) u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z958,(R Z4388 u87 87),Z958,Z958⟩,⟨Z1769,(R Z5404 u84 84),Z1769,Z1769⟩,⟨Z2522,Z5841,Z2522,Z2522⟩,⟨(R u127 Z3255 127),(R Z7455 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,(R (R Z7684 u24 24) u64 64),(R u65 Z115 65)⟩,⟨(R u90 Z1283 90),Z4608,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1985,(R Z5536 u87 87),Z1985,Z1985⟩,⟨(R Z2756 u22 22),(R Z6800 u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3765,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R Z5232 u87 87),(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u43 Z2213 43),Z5685,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2886,(R Z7081 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u78 (R Z722 u74 74) 78),Z4238,(R u78 (R Z722 u74 74) 78),(R u78 (R Z722 u74 74) 78)⟩,⟨(R u127 Z1605 127),(R (R Z5322 u22 22) u84 84),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2357 109),Z5768,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3099,(R (R Z7338 u16 16) u24 24),Z3099,Z3099⟩⟩,⟨⟨Z1003,Z4472,Z1003,Z1003⟩,⟨(R u107 Z1818 107),(R (R Z5429 u22 22) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R Z6006 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3301,(R (R Z7511 u24 24) u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z194,Z3616,(R Z7757 u40 40),Z194⟩,⟨(R u90 (R Z1354 u74 74) 90),Z4664,(R u90 (R Z1354 u74 74) 90),(R u90 (R Z1354 u74 74) 90)⟩,⟨Z2026,(R Z5556 u87 87),Z2026,Z2026⟩,⟨Z2778,Z6843,Z2778,Z2778⟩⟩,⟨⟨(R u43 Z525 43),Z3826,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1505,Z5262,Z1505,Z1505⟩,⟨(R u107 Z2238 107),Z5709,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2973,(R Z7152 u40 40),Z2973,Z2973⟩⟩,⟨⟨(R Z774 u111 111),(R Z4292 u84 84),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1653,(R Z5353 u84 84),Z1653,Z1653⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5790,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7370 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z1090 u87 87),Z4500,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1870,(R Z5459 u22 22),Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R (R Z6291 u16 16) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,Z7583,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3427,(R Z7647 u24 24),(R u65 Z29 65)⟩,⟨Z1145,Z4540,Z1145,Z1145⟩,⟨Z1913,(R Z5485 u22 22),Z1913,Z1913⟩,⟨Z2666,(R (R Z6490 u24 24) u64 64),Z2666,Z2666⟩⟩,⟨⟨Z283,Z3671,(R (R Z7807 u40 40) u64 64),Z283⟩,⟨Z1397,(R Z5196 u84 84),Z1397,Z1397⟩,⟨Z2092,(R Z5584 u87 87),Z2092,Z2092⟩,⟨(R u127 Z2821 127),(R (R Z6926 u16 16) u40 40),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3868,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5285,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5732,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7233 u24 24) u74 74),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4338 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5378 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z5819,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3207,Z7402,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R Z7668 u24 24),(R u65 Z64 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z4572,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨(R Z1966 u40 40),(R Z5523 u87 87),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z6752 u24 24) u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z318,Z3722,(R Z7847 u64 64),Z318⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5216 u22 22),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨Z2176,Z5669,Z2176,Z2176⟩,⟨Z2874,(R Z7030 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u109 Z659 109),Z4210,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,Z5305,Z1575,Z1575⟩,⟨(R u109 Z2325 109),Z5754,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,(R (R Z7320 u16 16) u24 24),Z3080,Z3080⟩⟩,⟨⟨Z982,(R Z4402 u87 87),Z982,Z982⟩,⟨Z1773,(R Z5410 u84 84),Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z5850,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7468 u40 40),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,(R Z7704 u64 64),(R u65 Z125 65)⟩,⟨(R u90 Z1290 90),Z4624,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z1990,(R Z5540 u87 87),Z1990,Z1990⟩,⟨Z2763,(R Z6820 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3793,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1468,Z5249,Z1468,Z1468⟩,⟨(R u43 Z2218 43),Z5691,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2890,(R Z7110 u24 24),Z2890,Z2890⟩⟩,⟨⟨(R Z747 u16 16),Z4248,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1614 127),(R (R Z5328 u84 84) u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 Z2361 109),Z5772,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3103,(R (R (R Z7342 u16 16) u24 24) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z1014 u24 24),Z4476,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1833,(R Z5446 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z6122 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3307,Z7531,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3620,(R Z7767 u64 64),(R u65 Z221 65)⟩,⟨(R u90 (R Z1359 u74 74) 90),Z4682,(R u90 (R Z1359 u74 74) 90),(R u90 (R Z1359 u74 74) 90)⟩,⟨Z2035,(R Z5561 u87 87),Z2035,Z2035⟩,⟨Z2782,(R Z6857 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3830,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1513,Z5266,Z1513,Z1513⟩,⟨Z2242,Z5713,Z2242,Z2242⟩,⟨(R u90 Z2982 90),(R (R Z7162 u40 40) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4296 u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1660,(R Z5359 u84 84),Z1660,Z1660⟩,⟨Z2481,Z5794,Z2481,Z2481⟩,⟨(R u109 Z3151 109),(R Z7374 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1122,Z4506,Z1122,Z1122⟩,⟨Z1876,(R Z5464 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R Z6355 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3357,(R Z7606 u40 40),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R (R Z7622 u40 40) u64 64),(R u1 Z18 1)⟩,⟨Z1128,Z4520,Z1128,Z1128⟩,⟨Z1881,(R Z5469 u22 22),Z1881,Z1881⟩,⟨Z2645,(R Z6454 u24 24),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R Z7782 u40 40),(R u65 Z232 65)⟩,⟨Z1371,Z4696,Z1371,Z1371⟩,⟨(R Z2047 u111 111),(R Z5569 u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2787,(R Z6871 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z554 107),Z3845,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1518,Z5272,Z1518,Z1518⟩,⟨(R u43 Z2248 43),Z5719,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2987 90),(R (R Z7178 u16 16) u74 74),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u76 Z822 76),(R Z4308 u84 84),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1671,(R Z5365 u84 84),Z1671,Z1671⟩,⟨(R Z2486 u111 111),Z5800,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨(R Z3179 u64 64),(R (R Z7383 u16 16) u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R (R Z7654 u24 24) u40 40),(R u1 Z36 1)⟩,⟨Z1161,Z4546,Z1161,Z1161⟩,⟨(R u109 Z1931 109),(R Z5494 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u84 84),(R Z6598 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3684,(R (R Z7822 u40 40) u64 64),(R Z296 u72 72)⟩,⟨Z1407,(R Z5201 u84 84),Z1407,Z1407⟩,⟨(R Z2100 u72 72),Z5657,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,(R Z6974 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z3877,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u90 Z1558 90),Z5290,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2309 45),Z5738,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7272 u40 40) u74 74),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4360 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1746,(R Z5386 u84 84),Z1746,Z1746⟩,⟨(R u113 Z2514 113),Z5829,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u127 Z3239 127),(R (R Z7428 u24 24) u40 40),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3524,(R (R Z7674 u24 24) u40 40),(R Z87 u74 74)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4582,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1975,(R Z5528 u87 87),Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3758,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R Z5224 u87 87),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨Z2202,Z5676,Z2202,Z2202⟩,⟨Z2879,(R (R Z7056 u16 16) u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z711 78),Z4218,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1584,(R (R Z5315 u22 22) u84 84),Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z5759,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3090,(R (R Z7331 u16 16) u64 64),Z3090,Z3090⟩⟩,⟨⟨(R Z988 u87 87),(R Z4411 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,(R (R Z5422 u22 22) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2531 49),Z5858,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u127 Z3294 127),(R Z7503 u24 24),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z139,Z3599,Z7733,Z139⟩,⟨(R u90 Z1338 90),Z4636,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z1995,(R Z5546 u87 87),Z1995,Z1995⟩,⟨Z2771,(R Z6825 u24 24),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1475,Z5254,Z1475,Z1475⟩,⟨(R u107 Z2226 107),Z5698,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z7116 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z755,(R Z4268 u84 84),Z755,Z755⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5333 u84 84) u87 87),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5779,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3115 45),(R Z7354 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z1065 u22 22),Z4488,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z1859 u40 40),(R Z5451 u22 22),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2579 49),(R Z6218 u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,(R Z7560 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R (R Z7637 u24 24) u40 40),(R u65 Z22 65)⟩,⟨Z1134,Z4524,Z1134,Z1134⟩,⟨Z1886,(R Z5476 u22 22),Z1886,Z1886⟩,⟨Z2650,(R (R Z6469 u24 24) u40 40),Z2650,Z2650⟩⟩,⟨⟨Z244,Z3653,(R Z7790 u64 64),Z244⟩,⟨Z1384,Z4704,Z1384,Z1384⟩,⟨Z2078,(R Z5574 u87 87),Z2078,Z2078⟩,⟨Z2797,(R Z6880 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u76 Z596 76),Z3859,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5277,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2271 107),Z5723,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2992 90),(R Z7195 u74 74),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4325 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1675,(R Z5370 u84 84),Z1675,Z1675⟩,⟨(R u49 Z2495 49),Z5805,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3184 u64 64),(R (R (R Z7387 u16 16) u40 40) u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R Z7659 u24 24) u64 64),(R u1 Z40 1)⟩,⟨Z1166,Z4557,Z1166,Z1166⟩,⟨Z1949,(R Z5500 u22 22),Z1949,Z1949⟩,⟨Z2681,(R Z6650 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z305 8),Z3708,(R Z7833 u40 40),(R u8 Z305 8)⟩,⟨Z1411,(R Z5205 u84 84),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5661,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6981 u24 24) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z3927,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5296,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2314 109),Z5743,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,(R Z7299 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z941,(R Z4380 u87 87),Z941,Z941⟩,⟨Z1755,(R Z5398 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z5835,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u127 Z3246 127),Z7444,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3543,(R Z7678 u24 24),(R u1 Z100 1)⟩,⟨(R Z1278 u26 26),Z4600,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1981,(R Z5533 u87 87),Z1981,Z1981⟩,⟨Z2736,(R Z6792 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R Z352 u87 87),Z3762,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u76 Z1449 76),(R Z5229 u87 87),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2206 u74 74),Z5682,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨Z2883,(R (R Z7062 u16 16) u40 40),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R Z719 u74 74) 78),Z4232,(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1601,(R (R Z5319 u22 22) u84 84),Z1601,Z1601⟩,⟨(R u45 Z2335 45),Z5764,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3096,(R (R Z7335 u16 16) u24 24),Z3096,Z3096⟩⟩,⟨⟨Z997,Z4469,Z997,Z997⟩,⟨(R u43 Z1789 43),(R (R Z5426 u22 22) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z5866,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 Z3298 127),(R Z7507 u24 24),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3613,(R Z7747 u64 64),(R u76 Z176 76)⟩,⟨(R u90 Z1346 90),Z4652,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z2020 u40 40),(R Z5552 u87 87),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2775,Z6834,Z2775,Z2775⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3817,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1493,Z5259,Z1493,Z1493⟩,⟨(R u107 Z2232 107),Z5703,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2970 u26 26),(R Z7144 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z767,(R Z4276 u84 84),Z767,Z767⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5337 u84 84) u87 87),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5784,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u109 Z3137 109),(R Z7362 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1077,Z4497,Z1077,Z1077⟩,⟨Z1864,(R Z5456 u22 22),Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R (R Z6270 u16 16) u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3324,(R (R Z7572 u24 24) u40 40),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7643 u24 24),(R u65 Z26 65)⟩,⟨Z1140,Z4534,Z1140,Z1140⟩,⟨Z1890,(R Z5481 u22 22),Z1890,Z1890⟩,⟨Z2660,(R Z6478 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3665,(R Z7797 u40 40),(R (R Z272 u14 14) u22 22)⟩,⟨Z1391,Z4724,Z1391,Z1391⟩,⟨Z2086,(R Z5579 u87 87),Z2086,Z2086⟩,⟨Z2816,(R Z6910 u74 74),Z2816,Z2816⟩⟩,⟨⟨(R u76 Z609 76),Z3863,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u90 Z1546 90),Z5281,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5728,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u43 Z3007 43),(R (R Z7229 u24 24) u74 74),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4330 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5375 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),Z5811,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3199,(R (R Z7397 u16 16) u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R Z7663 u24 24),(R u1 Z44 1)⟩,⟨(R Z1172 u24 24),Z4566,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,(R Z5506 u22 22),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z6698 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3716,(R (R Z7842 u40 40) u64 64),(R u8 Z310 8)⟩,⟨Z1420,(R Z5211 u22 22),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5666,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,(R Z7015 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4206,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1572,Z5301,Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z5748,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3076,(R Z7312 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z959,(R Z4392 u87 87),Z959,Z959⟩,⟨Z1770,(R Z5406 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z5844,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7456,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R (R Z7686 u24 24) u64 64),(R u65 Z116 65)⟩,⟨(R u90 Z1284 90),Z4612,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1987,(R Z5537 u87 87),Z1987,Z1987⟩,⟨(R Z2757 u22 22),(R Z6805 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z3769,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨(R u76 Z1458 76),(R Z5233 u87 87),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2214 43),Z5687,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2887,(R Z7083 u24 24),Z2887,Z2887⟩⟩,⟨⟨(R u78 (R Z723 u74 74) 78),Z4240,(R u78 (R Z723 u74 74) 78),(R u78 (R Z723 u74 74) 78)⟩,⟨(R u127 Z1608 127),(R (R Z5323 u22 22) u84 84),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2358 109),Z5769,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3100,(R (R Z7339 u16 16) u24 24),Z3100,Z3100⟩⟩,⟨⟨Z1004,Z4473,Z1004,Z1004⟩,⟨(R u107 Z1819 107),(R Z5443 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R Z6026 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3302,Z7517,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3617,(R (R Z7758 u40 40) u64 64),(R u1 Z195 1)⟩,⟨(R u90 Z1355 90),Z4668,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2028,(R Z5557 u87 87),Z2028,Z2028⟩,⟨Z2779,(R Z6847 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z530 43),Z3827,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1506,Z5263,Z1506,Z1506⟩,⟨(R u107 Z2239 107),Z5710,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,(R Z7158 u40 40),Z2975,Z2975⟩⟩,⟨⟨(R Z776 u111 111),(R Z4293 u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1655,(R Z5355 u84 84),Z1655,Z1655⟩,⟨Z2476,Z5791,Z2476,Z2476⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7371 u16 16) u40 40),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z1091 u87 87),Z4501,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,(R Z5460 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2613 113),(R Z6302 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3328,(R Z7587 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7648 u24 24),(R u65 Z30 65)⟩,⟨Z1146,Z4541,Z1146,Z1146⟩,⟨(R u109 Z1918 109),(R Z5486 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,(R Z6546 u40 40),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z290 78),Z3672,(R Z7811 u64 64),(R u78 Z290 78)⟩,⟨Z1398,(R Z5197 u84 84),Z1398,Z1398⟩,⟨Z2096,Z5653,Z2096,Z2096⟩,⟨(R u127 Z2827 127),(R (R Z6931 u16 16) u64 64),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z3873,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u78 Z1553 78),Z5286,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2299 45),Z5733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),(R (R Z7234 u24 24) u74 74),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4346 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5379 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z5823,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3208,(R Z7410 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R Z7669 u24 24),(R u65 Z65 65)⟩,⟨(R (R Z1249 u84 84) u87 87),Z4574,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R Z1967 u40 40),(R Z5524 u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z6758 u40 40) u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,Z3733,(R Z7848 u64 64),Z320⟩,⟨(R Z1435 u26 26),(R Z5217 u22 22),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2177,Z5670,Z2177,Z2177⟩,⟨Z2875,(R Z7033 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u109 Z660 109),Z4211,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1577,Z5307,Z1577,Z1577⟩,⟨(R u109 Z2326 109),Z5755,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3082,(R Z7321 u16 16),Z3082,Z3082⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4404 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1774,(R Z5415 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z5853,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7482 u64 64),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R Z7706 u40 40),(R u65 Z126 65)⟩,⟨Z1306,Z4626,Z1306,Z1306⟩,⟨Z1991,(R Z5542 u87 87),Z1991,Z1991⟩,⟨Z2764,(R Z6821 u24 24),Z2764,Z2764⟩⟩,⟨⟨Z406,Z3794,Z406,Z406⟩,⟨Z1471,Z5250,Z1471,Z1471⟩,⟨(R u43 Z2222 43),Z5693,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R Z7111 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4254 u22 22) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1617 127),(R (R Z5329 u84 84) u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5774,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3104,(R Z7344 u16 16),Z3104,Z3104⟩⟩,⟨⟨Z1056,Z4481,Z1056,Z1056⟩,⟨Z1837,(R Z5447 u22 22),Z1837,Z1837⟩,⟨Z2574,Z6138,Z2574,Z2574⟩,⟨Z3309,(R Z7533 u40 40),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3632,(R Z7770 u40 40),(R u65 Z225 65)⟩,⟨Z1360,Z4684,Z1360,Z1360⟩,⟨Z2038,(R Z5563 u87 87),Z2038,Z2038⟩,⟨Z2783,(R Z6862 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3831,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1514,Z5268,Z1514,Z1514⟩,⟨(R u43 Z2243 43),Z5714,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2983,(R Z7166 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z809 76),(R Z4298 u84 84),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1664,(R Z5360 u84 84),Z1664,Z1664⟩,⟨(R Z2482 u111 111),Z5796,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3158,(R Z7375 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z1123,Z4508,Z1123,Z1123⟩,⟨Z1877,(R Z5465 u22 22),Z1877,Z1877⟩,⟨Z2626,(R Z6402 u24 24),Z2626,Z2626⟩,⟨Z3372,(R Z7611 u64 64),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41026 ok41026)
