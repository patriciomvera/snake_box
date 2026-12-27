import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s41620 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1999084) (lf 1098955282677432332) (lf 57349)) (node (lf 10551960982613777367054) (lf 1144021519279570988) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339772715033) (lf 9150593953745941037086) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885013) (lf 122607358967856) (lf 16711885013) (lf 16711885013))) (node (node (lf 40134926016521) (lf 3391773) (lf 8560226080294565445652) (lf 40134926016521)) (node (lf 1035927981128999074) (lf 756683905322778640) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 140200686117051) (lf 109962706092076) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990887) (lf 1071972721200316458) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3260741) (lf 792723698397610020) (lf 43433863667727)) (node (lf 24741897609229) (lf 774702701878804504) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 8265096210403906191418) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129196200) (lf 6272523563778688778248) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 46731190542357) (lf 3424633) (lf 8560226092389193351210) (lf 46731190542357)) (node (lf 35737416605737) (lf 136347495284764) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523123217) (lf 950337596096102412) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114419) (lf 1071931485487333384) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1335435) (lf 8523620417) (lf 87970460172302) (lf 1335435)) (node (lf 106113677910161) (lf 1008913531397734458) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064422427) (lf 8264961092519480180776) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007691) (lf 950350791846445092) (lf 1007691) (lf 1007691))) (node (node (lf 110510650499205) (lf 3326245) (lf 801734202898137130) (lf 110510650499205)) (node (lf 26940786647049) (lf 9664053264) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592317) (lf 837769590141796398) (lf 4362592317) (lf 4362592317)) (node (lf 7315693605) (lf 1062965522348212272) (lf 7315693605) (lf 7315693605))) (node (node (lf 927828394254614662) (lf 3424597) (lf 1071946878650122276) (lf 927828394254614662)) (node (lf 90673421238059478307651596) (lf 8264979098121896673304) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 139650862661696) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 747685508200841224) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 89619861569552) (lf 855781789896507442) (lf 10268893331)) (node (lf 105564995944592) (lf 13825064988) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 1044957718492545036) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 6272559594774731063308) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 792711603501269006) (lf 9463472261)) (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 1126002723126591642) (lf 9371873823335123632168) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 1062972118612672548) (lf 6241820701) (lf 6241820701))) (node (node (lf 1812062219) (lf 3178801) (lf 97867272749106) (lf 1812062219)) (node (lf 128104447402121) (lf 105562780467216) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 13422362670) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 116011630624824) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605734408) (lf 3473761) (lf 855775192826740774) (lf 10035389090457605734408)) (node (lf 1062946280693858444) (lf 9371954879332323426328) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906463885) (lf 136354475212896) (lf 15906463885) (lf 15906463885)) (node (lf 1941677) (lf 8707601867903835865096) (lf 1941677) (lf 1941677))) (node (node (lf 10330573028832560988168) (lf 100060054863900) (lf 1044939574134423608) (lf 10330573028832560988168)) (node (lf 133603213631667) (lf 6862963501421172195358) (lf 133603213631667) (lf 133603213631667)) (node (lf 729111) (lf 116008006647822) (lf 729111) (lf 729111)) (node (lf 8121131113) (lf 6493992581253686394892) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 765699907515662356) (lf 9597689991)) (node (lf 11611185285) (lf 83572547584016) (lf 11611185285) (lf 11611185285)) (node (lf 69823350956087) (lf 1116987273641312300) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976446263456) (lf 1071979318001647654) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 24740957921293) (lf 3391803) (lf 6272640672762163413028) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 1008889885857382424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 130856044576828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97317584773257) (lf 3260781) (lf 801734196187250730) (lf 97317584773257)) (node (lf 61026049810447) (lf 954855485616750620) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 1004399483054063624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654017630414) (lf 7010555456314998652936) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10671579283) (lf 1144021518340046878) (lf 1071971067906097212) (lf 10671579283)) (node (lf 93696104730989123407855638) (lf 9371765731446508404766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 116008409301012) (lf 1630359) (lf 1630359)) (node (lf 8255266875) (lf 7674611223571009454092) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 155655) (lf 8523735103) (lf 1044912086343712780) (lf 155655)) (node (lf 88521357582479) (lf 1335342) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524816023593) (lf 9372062969021915398174) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272217) (lf 14966587448) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 90170691354660) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 774698303832293392) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 113261241024556) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 96762593738800) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365067) (lf 3408201) (lf 8707655926492527198244) (lf 87420906365067)) (node (lf 59926403964941) (lf 94568200896536) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135164195684672269221896) (lf 9150593969139103825978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 630578718649188360) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235091) (lf 3195259) (lf 1044931877552980016) (lf 117108257235091)) (node (lf 91880723694654925561987088) (lf 12214255644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027448521) (lf 122606285062156) (lf 14027448521) (lf 14027448521)) (node (lf 16712114389) (lf 8781505937789120135176) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 738668408241160206) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 13087752250) (lf 123705863905425) (lf 123705863905425)) (node (lf 94905178124558541550665770) (lf 7084387486198430908456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827019) (lf 950356289404665892) (lf 1827019) (lf 1827019))) (node (node (lf 110512261177481) (lf 3260711) (lf 882798996190953514) (lf 110512261177481)) (node (lf 57727112224777) (lf 8264961079325340647440) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738222010417) (lf 1116992771199516718) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906709733) (lf 116010422566962) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3408215) (lf 8707908128071660404772) (lf 44531361898509)) (node (lf 95119232770189) (lf 7822284261949826400280) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 136352864600136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 200118431989860) (lf 87970057519112) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 10671546515) (lf 1008913528579162128) (lf 1071954575231516722) (lf 10671546515)) (node (lf 32439284424723) (lf 16643981340) (lf 32439284424723) (lf 32439284424723)) (node (lf 1744981) (lf 950340894765252622) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 747685508469276684) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 801718803024461838) (lf 10000375941)) (node (lf 1400995) (lf 15033172003) (lf 1400995) (lf 1400995)) (node (lf 35738221912093) (lf 123156577386536) (lf 35738221912093) (lf 35738221912093)) (node (lf 778271) (lf 1004396186532397094) (lf 778271) (lf 778271))) (node (node (lf 10403029131) (lf 3309873) (lf 107762877497400) (lf 10403029131)) (node (lf 128104984289417) (lf 9150485859658302554128) (lf 128104984289417) (lf 128104984289417)) (node (lf 55531042054213) (lf 14227767342) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912794663) (lf 130856044576824) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059469) (lf 3228003) (lf 1062940778772791334) (lf 114908697059469)) (node (lf 61026184060971) (lf 756691601501437980) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906414733) (lf 1004379691844468744) (lf 15906414733) (lf 15906414733)) (node (lf 69826438094895) (lf 7674593206973476683784) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119307817394313) (lf 1597468) (lf 1099005860212703288) (lf 119307817394313)) (node (lf 16443138197) (lf 9371720695450234617886) (lf 16443138197) (lf 16443138197)) (node (lf 1777875) (lf 950363984509779982) (lf 1777875) (lf 1777875)) (node (lf 113643491687329514818043960) (lf 7010501415318493364236) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10134610055) (lf 3424531) (lf 1044923084413141012) (lf 10134610055)) (node (lf 30239724216359) (lf 774698303697944592) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148527) (lf 7600878308063751618604) (lf 34638576148527) (lf 34638576148527)) (node (lf 827427) (lf 116009885696042) (lf 827427) (lf 827427))) (node (node (lf 95117487743115) (lf 3244349) (lf 747687702123823140) (lf 95117487743115)) (node (lf 129205167038635) (lf 711652307095502872) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503794375) (lf 116560447045686) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 1071972722542493758) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7674566190327676371080) (lf 3211631) (lf 855777391849963562) (lf 7674566190327676371080)) (node (lf 61027123585039) (lf 1144006672784883740) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967751) (lf 116007604027400) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 801715504489578504) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627467) (lf 1008898686447255592) (lf 1099005860212703292) (lf 12550627467)) (node (lf 105015642841255) (lf 9150422816960100646942) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 950373880517230612) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 792710503989641228) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 140204310388927) (lf 8707718963693170966540) (lf 1204357)) (node (lf 8191075032088930599054) (lf 1008913531129298998) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11511308769138242404392) (lf 864783491727212584) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761939) (lf 122608298491966) (lf 761939) (lf 761939))) (node (node (lf 84122371432583) (lf 3473695) (lf 1062939682751217700) (lf 84122371432583)) (node (lf 57727112241189) (lf 7600833256674315042832) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144299327646) (lf 116559775957036) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8929278100447367282850) (lf 116010288382000) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124972175) (lf 3359055) (lf 855774093315080228) (lf 113810124972175)) (node (lf 33538393350157) (lf 927825091356901400) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147913) (lf 109964048269376) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181262891) (lf 7010402333927667777544) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295408773) (lf 3383707) (lf 936845484885508144) (lf 14295408773)) (node (lf 11215908654132681310224) (lf 1116994970222805020) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085573265) (lf 950356287794053132) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114389) (lf 8781587002582412951560) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 8560036925811680657422) (lf 2483101701)) (node (lf 1008894837821472912) (lf 13423108168) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015911276715) (lf 9371783751342576058408) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 116009483075620) (lf 2056403) (lf 2056403))) (node (node (lf 7379454313395251101828) (lf 3162411) (lf 1071950180540858410) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 7084387473004291375120) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 1008908577555300398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 950373882530496562) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 3359067) (lf 792724797640802342) (lf 26939175837705)) (node (lf 130304007577765) (lf 109961363914776) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 9150593980134220103758) (lf 1663051) (lf 1663051)) (node (lf 1639370194860933164) (lf 1062937482117349384) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12282159239) (lf 1144021517400522768) (lf 107756703416376) (lf 12282159239)) (node (lf 11289920815357025861650) (lf 6715371534432717832222) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762089264516544363790356) (lf 1004392886386851854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 87970325921804) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 855761998687207438) (lf 13221666949)) (node (lf 10773348923201055662114) (lf 1117015863829921888) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1423172670715166748) (lf 139649252048936) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1826975) (lf 116009617260582) (lf 1826975) (lf 1826975))) (node (node (lf 11476787339) (lf 3359031) (lf 104464342564924) (lf 11476787339)) (node (lf 1044928033423917192) (lf 9150593946049359642640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 11953940565910645915652) (lf 16643981358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 122608297689148) (lf 15638257831) (lf 15638257831))) (node (node (lf 97317584773263) (lf 3211625) (lf 792726996664057898) (lf 97317584773263)) (node (lf 34637904994319) (lf 1008893184392282140) (lf 34637904994319) (lf 34637904994319)) (node (lf 129755929673868) (lf 122606285029384) (lf 129755929673868) (lf 129755929673868)) (node (lf 13503584176538449985582) (lf 765686707202113544) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 972865490711134344) (lf 774708756708950046) (lf 1062953972912341052) (lf 972865490711134344)) (node (lf 16376021140) (lf 1008893184392413214) (lf 16376021140) (lf 16376021140)) (node (lf 1777815) (lf 1071972719321268238) (lf 1777815) (lf 1777815)) (node (lf 136905708437720) (lf 747674507715854348) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 747678906030800916) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 9663905808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 9371765739143089799212) (lf 69823216705583) (lf 69823216705583)) (node (lf 942147) (lf 950363986388828202) (lf 942147) (lf 942147))) (node (node (lf 9731940485) (lf 3375425) (lf 6567806592340562624548) (lf 9731940485)) (node (lf 8633913990596238000266) (lf 9150296712871999160344) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8486430125394151096454) (lf 136351656640566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 1071984268823871592) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422773267) (lf 3178869) (lf 936842186350624810) (lf 3422773267)) (node (lf 91277957943850287122137102) (lf 1008900880973791260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 950373879711924232) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 936823494652919816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 94568939110444) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855784546461073558) (lf 105563719991326) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 1098994317488193556) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 7674638245168773726220) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1204359) (lf 1148553160883421374) (lf 6493920524759159963662) (lf 1204359)) (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638710399027) (lf 1116985074618056744) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007711) (lf 129756533358700) (lf 1007711) (lf 1007711))) (node (node (lf 110511187370119) (lf 3195173) (lf 91270203015206) (lf 110511187370119)) (node (lf 31338833174537) (lf 9371720687753653223440) (lf 31338833174537) (lf 31338833174537)) (node (lf 1144019321196298398) (lf 9150593961442522431532) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7047258181) (lf 950367285326413872) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 3539279) (lf 882795691481989156) (lf 7600770206283894702214)) (node (lf 59927477723173) (lf 7084369463003828371480) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502109321) (lf 8265096213702441074752) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 6272559592575707807752) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080579607) (lf 3539327) (lf 1098975073886765104) (lf 2080579607)) (node (lf 106114751766673) (lf 12885426204) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 116007872462860) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 6272532573176966791180) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 765690006005432334) (lf 4630618117)) (node (lf 1008911880453030032) (lf 13826023502) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 855786745484361882) (lf 109962437656616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056347) (lf 1004417077119418404) (lf 2056347) (lf 2056347))) (node (node (lf 1138699) (lf 3326251) (lf 855780696961564720) (lf 1138699)) (node (lf 92919941079177) (lf 9371783738148436525072) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953567392) (lf 927847081589604398) (lf 12953567392) (lf 12953567392)) (node (lf 16443547813) (lf 14160461880) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035244958226898321416) (lf 3318163) (lf 801731997163995174) (lf 10035244958226898321416)) (node (lf 1062946280693907620) (lf 116558433779736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772278987) (lf 9150593983432754987092) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 738665109437841416) (lf 15906726061) (lf 15906726061))) (node (node (lf 31337759285257) (lf 10939990040) (lf 130849266171960) (lf 31337759285257)) (node (lf 12550824083) (lf 92369580261406) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 1004396184921784334) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 1062937482385784844) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617319431) (lf 3211535) (lf 1062927584633257998) (lf 2617319431)) (node (lf 11611218085) (lf 16644595832) (lf 11611218085) (lf 11611218085)) (node (lf 35738356244511) (lf 864785690750468140) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958062288) (lf 1004407181648838694) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7453250302387237781643) (lf 3211577) (lf 129753110380604) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 756688302966538264) (lf 32438747504683) (lf 32438747504683)) (node (lf 125908377215173) (lf 8264979114614571089974) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 127557509644348) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316510998665) (lf 3342697) (lf 7674638261661448142890) (lf 97316510998665)) (node (lf 25841409253391) (lf 819747494782369820) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 1004393985495842824) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983758) (lf 8560054936911655288840) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1946378259) (lf 10603487262) (lf 1062957271447273532) (lf 1946378259)) (node (lf 34638441930803) (lf 6863008537417445982238) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827015) (lf 950350790772703252) (lf 1827015) (lf 1827015)) (node (lf 2056315) (lf 765688906225369100) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13745036271621) (lf 3424537) (lf 81367887446036) (lf 13745036271621)) (node (lf 127005875314855) (lf 711647909048991760) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672799) (lf 9371783753541599313964) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 1044951123436044330) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3547567) (lf 7674611236765148987428) (lf 1171471)) (node (lf 33538393350187) (lf 7084306412609045069848) (lf 33538393350187) (lf 33538393350187)) (node (lf 40136939708425) (lf 9150449853951027707962) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 5460866824533992112136) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013756563) (lf 3309941) (lf 1098971775351881770) (lf 12013756563)) (node (lf 26941189365777) (lf 105557411610652) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125265038) (lf 1044957718224109576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675405039932162148) (lf 882780298319200264) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1302559) (lf 878307491996762156) (lf 1302559) (lf 1302559)) (node (lf 1107989974220062870) (lf 113260301500446) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 122606687879206) (lf 5973286937) (lf 5973286937)) (node (lf 16779215084) (lf 801717703512834060) (lf 16779215084) (lf 16779215084)))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 855760899175579660) (lf 90117)) (node (lf 86441664369572064459407374) (lf 100060054863918) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279136297) (lf 9371954882630858309662) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368537) (lf 116010423418930) (lf 14564368537) (lf 14564368537))) (node (node (lf 40134926082057) (lf 3440925) (lf 747687708834709540) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 7379454313390888255504) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691372703) (lf 9150485875051465343020) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 1071979318270083114) (lf 1892547) (lf 1892547))) (node (node (lf 81604190059559036492267526) (lf 3293509) (lf 7010555471708161441828) (lf 81604190059559036492267526)) (node (lf 59926403964965) (lf 6715389545532692463640) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 116560715481146) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020815994978472) (lf 6493884492663606050824) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10182728842672787832836) (lf 3449251) (lf 8707908131370195288106) (lf 10182728842672787832836)) (node (lf 26941055115281) (lf 837769590141796380) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412305) (lf 1004380791624548364) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662549) (lf 1098953083654209544) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 8120967233) (lf 1044923084010487822) (lf 1597579)) (node (lf 123705863954577) (lf 12482723875) (lf 123705863954577) (lf 123705863954577)) (node (lf 67624059232299) (lf 100066832859176) (lf 67624059232299) (lf 67624059232299)) (node (lf 614427) (lf 1004393987374891044) (lf 614427) (lf 614427))) (node (node (lf 92919001325701) (lf 3162407) (lf 93469226237994) (lf 92919001325701)) (node (lf 57727649128485) (lf 1116971880478523408) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356228145) (lf 864791188308672558) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564549) (lf 1062972119417978928) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3473749) (lf 7674701308757696561188) (lf 1187857)) (node (lf 97318390292645) (lf 102264782405656) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 113263120072776) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 765699906710355976) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 774708755769425936) (lf 882803388063383602) (lf 10671562903)) (node (lf 105564995911824) (lf 14227767324) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728707) (lf 1062965519932293132) (lf 1728707) (lf 1728707)) (node (lf 113039213253971786519593014) (lf 6493920523659648335884) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 792711603769704462) (lf 10000343173)) (node (lf 417827) (lf 14228676692) (lf 417827) (lf 417827)) (node (lf 35738222026797) (lf 8265096200508301541416) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 1071972720797663268) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3211569) (lf 97867272781874) (lf 2885804043)) (node (lf 97318121808009) (lf 9150449830861283524624) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 13825065006) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 127557509644344) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 3514795) (lf 882796790993616934) (lf 79724190736521)) (node (lf 26941189349415) (lf 136349643374616) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906513093) (lf 139653010145376) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560971784) (lf 107214597963804) (lf 1062953972912341048) (lf 10330573028832560971784)) (node (lf 8929061901273685835922) (lf 8264916051025648255006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 122605076414478) (lf 581655) (lf 581655)) (node (lf 8121131065) (lf 6567779557548658819084) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 87970862792724) (lf 10134560903)) (node (lf 15369347237) (lf 9150269686876188377104) (lf 15369347237) (lf 15369347237)) (node (lf 35738356146207) (lf 1144008871808188460) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 950356289807319082) (lf 843877) (lf 843877))) (node (node (lf 80999653353768227677749252) (lf 3506491) (lf 6494001601647080685604) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 10200776728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302198343) (lf 9150449851752004452406) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004680) (lf 130856849883196) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 114909770817673) (lf 3309933) (lf 7010564482205951082538) (lf 114909770817673)) (node (lf 34637770711055) (lf 1008898681950502940) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 950357387037261832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 7674638242969750470664) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671579275) (lf 92369915854888) (lf 1098992666072973372) (lf 10671579275)) (node (lf 93696104703966975552176150) (lf 7084387480700872769566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023575) (lf 116008409333780) (lf 2023575) (lf 2023575)) (node (lf 13946306040905086091322) (lf 8560054939110678544396) (lf 13946306040905086091322) (lf 13946306040905086091322))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69827243729007) (lf 1062926485121630220) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 1597486) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524816023577) (lf 94569274638376) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885001) (lf 14161281084) (lf 16711885001) (lf 16711885001))) (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 90170691387428) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 6715389541134645952528) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 9150512896649229615148) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925283) (lf 116010288349232) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 3424585) (lf 801730897652367396) (lf 113809185431691)) (node (lf 33538393350181) (lf 9150359763266782461976) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 9371954898024021098554) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255299691) (lf 7674476113383164837896) (lf 8255299691) (lf 8255299691))) (node (node (lf 14295408787) (lf 3219847) (lf 1098975073886732336) (lf 14295408787)) (node (lf 11215908654132681343016) (lf 1116992771199516700) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206735) (lf 950349690724188172) (lf 15101206735) (lf 15101206735)) (node (lf 2040053) (lf 7674728314962298044424) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8560027918612425900046) (lf 1089541)) (node (lf 123708011454617) (lf 12886237248) (lf 123708011454617) (lf 123708011454617)) (node (lf 94905178124558541550665754) (lf 8264979106917989695528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056415) (lf 1004399484933111844) (lf 2056415) (lf 2056415))) (node (node (lf 110512261243017) (lf 3309863) (lf 936842191719497770) (lf 110512261243017)) (node (lf 31339370061833) (lf 100065222246416) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362575929) (lf 1144014369366392878) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 116010422599730) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3424599) (lf 8781695104366632828964) (lf 26939175854089)) (node (lf 130303739125925) (lf 105563317338136) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 139651399532616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860933164) (lf 882793497022201864) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12282159251) (lf 10939924496) (lf 7231979458684443410482) (lf 12282159251)) (node (lf 11289668611578869858322) (lf 17046683676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045589) (lf 116009215311886) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 765699906978791436) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 8781451897892126474254) (lf 11074117765)) (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (node (lf 11658630518499585654812) (lf 9150593959243499175976) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1843423) (lf 950356289538883622) (lf 1843423) (lf 1843423))) (node (node (lf 11476770955) (lf 3162419) (lf 127554087092280) (lf 11476770955)) (node (lf 792726454291169416) (lf 113259361976336) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 46734143692805) (lf 15033172014) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040927463) (lf 130856849883192) (lf 16040927463) (lf 16040927463))) (node (node (lf 88520417992841) (lf 3309923) (lf 1071947978161750054) (lf 88520417992841)) (node (lf 34637904994343) (lf 86864505847836) (lf 34637904994343) (lf 34637904994343)) (node (lf 129756332376260) (lf 1004380791356112904) (lf 129756332376260) (lf 129756332376260)) (node (lf 13503584176538450182222) (lf 8560036922513145774088) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 720660063086346376) (lf 136350381572124) (lf 882809985133166652) (lf 720660063086346376)) (node (lf 16443023509) (lf 819741997224280094) (lf 16443023509) (lf 16443023509)) (node (lf 1827033) (lf 1004407180038225934) (lf 1827033) (lf 1827033)) (node (lf 136905775554793) (lf 7674584201973245181964) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 1062937482922655764) (lf 11208351879)) (node (lf 56628540203047) (lf 79167924437008) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148511) (lf 8264961094718503436332) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 122606955462698) (lf 876647) (lf 876647))) (node (node (lf 9731940491) (lf 3277117) (lf 8560036937906308562980) (lf 9731940491)) (node (lf 837764100167843978) (lf 7084261376612771282968) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490512007) (lf 123157516910646) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757367775272) (lf 1071979319612260414) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 1044928579018096682) (lf 7674638247921714299016)) (node (lf 91276186993368266130636814) (lf 94561087356956) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858267791) (lf 122604673794056) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 7674647250169005228040) (lf 16443662515) (lf 16443662515))) (node (node (lf 837756402512576650) (lf 11275624488) (lf 1071986461069115452) (lf 837756402512576650)) (node (lf 135801968418983) (lf 9371783745845017919518) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 1044951121959649300) (lf 5973385289) (lf 5973385289)) (node (lf 2056379) (lf 792710504258076684) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1335429) (lf 1148555360443678942) (lf 8707908114877520871436) (lf 1335429)) (node (lf 8191210140627843104918) (lf 12214255651) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11511308769138242404376) (lf 900812289283047464) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 761931) (lf 116011631378500) (lf 761931) (lf 761931))) (node (node (lf 92918464454791) (lf 3490079) (lf 1071946882005975076) (lf 92918464454791)) (node (lf 31339370061863) (lf 8264916043329066860560) (lf 31339370061863) (lf 31339370061863)) (node (lf 9371810785588751548574) (lf 9150539918246993887276) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1876069) (lf 96763399077936) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955787) (lf 3408207) (lf 1044925280483213348) (lf 113810124955787)) (node (lf 59927477755949) (lf 10200924184) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311039013061) (lf 9150485886046581620800) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 7674485120582419595272) (lf 16040960235) (lf 16040960235))) (node (node (lf 954846693886673028) (lf 3408255) (lf 1044931877553012784) (lf 954846693886673028)) (node (lf 11215908654132547092496) (lf 1144016568389681180) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206729) (lf 1004399483322499084) (lf 15101206729) (lf 15101206729)) (node (lf 16443547861) (lf 9002947931467330224136) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8781397854696597929998) (lf 4630585349)) (node (lf 1008911880453079192) (lf 13423370312) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911211163) (lf 7600923341861002149928) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 122606552842276) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 3195179) (lf 1098971778305130538) (lf 7379454317793297612932)) (node (lf 89464347826477860678582280) (lf 8264979093723850162192) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691323553) (lf 12482723886) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676933) (lf 1044951123972915250) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 3391835) (lf 792724797909237798) (lf 44531361882121)) (node (lf 130304007577741) (lf 9150485864056349065240) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 136353267253326) (lf 1695947) (lf 1695947)) (node (lf 200118431940652) (lf 6125057697579801018376) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 6715326495144419672198) (lf 878301993096364056) (lf 114354578489400) (lf 6715326495144419672198)) (node (lf 12550856883) (lf 6862945487022662680606) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 950350790370050062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 87970325954572) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221798021) (lf 3260685) (lf 882783596854083598) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 1117015865977405536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 9372062974519473537064) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 122606687027238) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3408183) (lf 107762877497404) (lf 13624270987)) (node (lf 1044931881915957384) (lf 136349106503696) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14295834821) (lf 17046683694) (lf 14295834821) (lf 14295834821)) (node (lf 16577847527) (lf 116011630624828) (lf 16577847527) (lf 16577847527))) (node (node (lf 114909770817679) (lf 3228009) (lf 792726996932493354) (lf 114909770817679)) (node (lf 61027123601455) (lf 10603446300) (lf 61027123601455) (lf 61027123601455)) (node (lf 129756332327052) (lf 950349690455752712) (lf 129756332327052) (lf 129756332327052)) (node (lf 13503584176538181550126) (lf 765686707470549000) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 972865490711117960) (lf 878296495940796446) (lf 1071961172301299772) (lf 972865490711117960)) (node (lf 134152365310100) (lf 10603577374) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728711) (lf 1071979316391034894) (lf 1728711) (lf 1728711)) (node (lf 1121531563521933528) (lf 747674507984289804) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7305658333200028598407) (lf 3293461) (lf 6494019607249497178132) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 1116971880478375952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705567) (lf 8264979109117012951084) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 1004407181917274154) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11611021453) (lf 3408193) (lf 765702100364902436) (lf 11611021453)) (node (lf 1053944578863022218) (lf 756688303369289752) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646665) (lf 139650191573046) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 1071984269629177960) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82814444134824463330082835) (lf 3195253) (lf 1044928579018129450) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 11543085084) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 936823495659749384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 1044909887320424456) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1107989974220161190) (lf 9150449838557864919070) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 116009483894820) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 8560081960708442816524) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 666610814203101198) (lf 1335431)) (node (lf 88521357598865) (lf 1116992774085738550) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638710399019) (lf 1144006672784932904) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 129757338665068) (lf 680011) (lf 680011))) (node (node (lf 110512261111943) (lf 3227941) (lf 1044926383753330726) (lf 110512261111943)) (node (lf 57728185999399) (lf 837748699420803088) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581121) (lf 136350985551916) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 950373882396278832) (lf 7047258149) (lf 7047258149))) (node (node (lf 927820697673220230) (lf 3211601) (lf 936838887815741476) (lf 927820697673220230)) (node (lf 59926403915789) (lf 100065759117336) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 116561118134336) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 666607515668217864) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677910023) (lf 3178881) (lf 8781587024572645507120) (lf 1677910023)) (node (lf 106114751733905) (lf 1116998268757737500) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229322158224) (lf 122604942229516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 6493893502061884063756) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 7674611224670521081870) (lf 2483200005)) (node (lf 1335331) (lf 1008922871206674467) (lf 1335331) (lf 1335331)) (node (lf 1126004372998078634) (lf 9150485872852442087464) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021966727823514) (lf 1044951123033391140) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 1006739467) (lf 3391789) (lf 1044931881311469616) (lf 1006739467)) (node (lf 128104447402149) (lf 7379562399781945344016) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624206496) (lf 12885426222) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369543845) (lf 14965768248) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389073414974177288) (lf 3375457) (lf 8560090982201348735014) (lf 10035389073414974177288)) (node (lf 8707655931444491223180) (lf 9150539907251877609496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 9371954912317672259668) (lf 13893197963) (lf 13893197963)) (node (lf 1941733) (lf 738665109706276872) (lf 1941733) (lf 1941733))) (node (node (lf 10330428896601853558792) (lf 13087473688) (lf 134148203708472) (lf 10330428896601853558792)) (node (lf 16308986035) (lf 9371702681051725103134) (lf 16308986035) (lf 16308986035)) (node (lf 1098997070630109332) (lf 950356287928270862) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528440393785) (lf 1098966279404814348) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 1071934784022216718) (lf 2617368583)) (node (lf 125905692598437) (lf 17046986878) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956091) (lf 927836086473179180) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976446263456) (lf 1044951123167608870) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155085) (lf 3277113) (lf 130852622024764) (lf 1155085)) (node (lf 58827831894059) (lf 774702701744455704) (lf 58827831894059) (lf 58827831894059)) (node (lf 15369674949) (lf 102266795671606) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 127558314950716) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773261) (lf 3178861) (lf 8560081977201117233194) (lf 97317584773261)) (node (lf 61026049810471) (lf 837761893560287260) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 950352988990685192) (lf 61028197523471) (lf 61028197523471)) (node (lf 139654017663206) (lf 8781415865796572561416) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1946378251) (lf 10940039198) (lf 1071964470836232252) (lf 1946378251)) (node (lf 31339772796967) (lf 7084369466302363254814) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023647) (lf 950352989795991572) (lf 2023647) (lf 2023647)) (node (lf 8523833451) (lf 765688906493804556) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 40133852209157) (lf 3473689) (lf 855765297222058004) (lf 40133852209157)) (node (lf 127004935774343) (lf 7084261372214724771856) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823216607263) (lf 105564659515436) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876163) (lf 1044957720505810986) (lf 1876163) (lf 1876163))) (node (node (lf 25840603766799) (lf 3178821) (lf 8560054952304818077732) (lf 25840603766799)) (node (lf 26941055131661) (lf 7822176175558769311768) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453641) (lf 9371810782835944980538) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 720652915320127496) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 3211639) (lf 8560145027595900534826) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 113254932529180) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092016033906830) (lf 1062965519663857672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316500) (lf 936823494652952584) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10551960965571011592206) (lf 11544059948) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558569) (lf 9150512888952648220702) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901657) (lf 116009886548010) (lf 8120901657) (lf 8120901657)) (node (lf 2048244) (lf 76969840934924) (lf 2048244) (lf 2048244)))))) (node (node (node (node (node (lf 155653) (lf 8523800687) (lf 882782497342455820) (lf 155653)) (node (lf 88521357615247) (lf 102265520603182) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279136281) (lf 136350046027806) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272265) (lf 10738098232) (lf 15101272265) (lf 15101272265))) (node (node (lf 79790579942186610048679940) (lf 3473693) (lf 765702107344224292) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 92368640737296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117047) (lf 9371846803936382615596) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892515) (lf 1098994318964588586) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723237347941498886) (lf 3342661) (lf 7674638258362913259556) (lf 81605370723237347941498886)) (node (lf 33538124898317) (lf 7822194189957278826520) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874249) (lf 9150539925943575281722) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 6567671468958578475016) (lf 1925227) (lf 1925227))) (node (node (lf 10182981044251920580612) (lf 3473785) (lf 801737494722134064) (lf 10182981044251920580612)) (node (lf 35737416605713) (lf 954863182198259740) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 950340894631034892) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007283) (lf 7674701293364533772296) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1335443) (lf 211114689232960) (lf 1071944681774759950) (lf 1335443)) (node (lf 123708011454623) (lf 12483584058) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576115755) (lf 9150404808059149271080) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 950352990869733412) (lf 1007643) (lf 1007643))) (node (node (lf 92919001391241) (lf 3211559) (lf 93469226270762) (lf 92919001391241)) (node (lf 31338833158153) (lf 1143993478645399568) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592313) (lf 1008906378532012078) (lf 4362592313) (lf 4362592313)) (node (lf 7852564517) (lf 1071972721602969648) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3539285) (lf 8560145024297365651492) (lf 9346855575561)) (node (lf 97318390292621) (lf 9150422813661565763608) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 116561655005256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 801728703729385480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 878296495001272336) (lf 1044932977064640562) (lf 10268893319)) (node (lf 864788446778294416) (lf 15033171996) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1990867) (lf 1062972117002059788) (lf 1990867) (lf 1990867)) (node (lf 16712130803) (lf 666609714691473420) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 8560081961807954444302) (lf 11074084997)) (node (lf 1351843) (lf 1117009268907638868) (lf 1351843) (lf 1351843)) (node (lf 35738222026781) (lf 116559507521576) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 1071979317867429924) (lf 778319) (lf 778319))) (node (node (lf 5033517067) (lf 3244337) (lf 10737909816) (lf 5033517067)) (node (lf 128104984289445) (lf 9371810759746200797200) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663171) (lf 1144027563506122798) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 127558314950712) (lf 7449927751) (lf 7449927751))) (node (node (lf 88520417992845) (lf 3539297) (lf 936839987327369254) (lf 88520417992845)) (node (lf 34637904994347) (lf 139648178307096) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027366541) (lf 139654620758136) (lf 14027366541) (lf 14027366541)) (node (lf 61030076637231) (lf 747672308692598792) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 88520954929289) (lf 123158389325852) (lf 1044949469739221048) (lf 88520954929289)) (node (lf 12013838485) (lf 94568603549726) (lf 12013838485) (lf 12013838485)) (node (lf 974871) (lf 116008006680590) (lf 974871) (lf 974871)) (node (lf 66528306077753) (lf 738667308461096972) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 87970862825492) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 9371630615761105649680) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956079) (lf 6863008545114027376684) (lf 69823350956079) (lf 69823350956079)) (node (lf 876645) (lf 1004399485335765034) (lf 876645) (lf 876645))) (node (node (lf 9887652990688889487364) (lf 3178813) (lf 6567788577942053109796) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 1116976278524887064) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899528711) (lf 109963377180726) (lf 4899528711) (lf 4899528711)) (node (lf 13282196222757368004648) (lf 134154579509308) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 114910844559497) (lf 3342701) (lf 8560090984400371990570) (lf 114910844559497)) (node (lf 61027123585063) (lf 11274616860) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967755) (lf 116007603994632) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 8560081958509419560968) (lf 1990771) (lf 1990771))) (node (node (lf 12550660251) (lf 819747502097350696) (lf 1062977062656868412) (lf 12550660251)) (node (lf 93696104730989123407757334) (lf 8264979101420431556638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 950363984912433172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089211) (lf 8707628891700623392780) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 1071933684510588940) (lf 1106053)) (node (lf 105014032031887) (lf 837769597188259894) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279021593) (lf 819747494782418984) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270233) (lf 14966587452) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869320014209030) (lf 3408159) (lf 936838893184614436) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 7084324422609508073488) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866527) (lf 9371873825534146887724) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990851) (lf 122607358115888) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 3457353) (lf 7010564478907416199204) (lf 87420906365063)) (node (lf 26941055082509) (lf 837753097467314200) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 136351925076026) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960523) (lf 639585917635510280) (lf 7449960523) (lf 7449960523))) (node (node (lf 10268876933) (lf 3416479) (lf 855780690384879664) (lf 10268876933)) (node (lf 11215841098488869093392) (lf 1008908577555300380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448465) (lf 1004392886252634124) (lf 14027448465) (lf 14027448465)) (node (lf 136905641205973) (lf 8560226073697495678984) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 872488965) (lf 3195139) (lf 747675607227482126) (lf 872488965)) (node (lf 123708011454609) (lf 13087801408) (lf 123708011454609) (lf 123708011454609)) (node (lf 94905178124558541550600218) (lf 102265856147496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826971) (lf 116009483042852) (lf 1826971) (lf 1826971))) (node (node (lf 6198790635083801870468) (lf 3326247) (lf 1044928582776586282) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 9150404794865009737744) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362575921) (lf 864793387331960878) (lf 4362575921) (lf 4362575921)) (node (lf 15638241477) (lf 950363986925699122) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3473751) (lf 765703200144965670) (lf 44531361898505)) (node (lf 130303739125901) (lf 9150449835259330035736) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 116562057658446) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639370194860933164) (lf 936836692550746120) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671546503) (lf 13087408144) (lf 8560145031993947045938) (lf 10671546503)) (node (lf 11289920815357227327522) (lf 1144050653250650140) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135043605) (lf 122606285078542) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 792721504743063564) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 78069352562702) (lf 13221601413)) (node (lf 1351717) (lf 15033172035) (lf 1351717) (lf 1351717)) (node (lf 1423172670715281452) (lf 9371954888128416448552) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1827023) (lf 1004399485067329574) (lf 1827023) (lf 1827023))) (node (node (lf 13624254603) (lf 3195187) (lf 129753110380600) (lf 13624254603)) (node (lf 1044931881915957412) (lf 116557896908816) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 11953940559313576148996) (lf 1117015860944044078) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 134154579509304) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015049) (lf 3342691) (lf 8781505954281794551846) (lf 97316511015049)) (node (lf 26941189316623) (lf 927828389891653660) (lf 26941189316623) (lf 26941189316623)) (node (lf 114362766885004) (lf 950340894362599432) (lf 114362766885004) (lf 114362766885004)) (node (lf 13503584176538450182190) (lf 6494019600652427411464) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 972865490711134356) (lf 136352529055772) (lf 936853181466918972) (lf 972865490711134356)) (node (lf 11946721428) (lf 837756396002197534) (lf 11946721428) (lf 11946721428)) (node (lf 1777863) (lf 1044951121556996110) (lf 1777863) (lf 1777863)) (node (lf 136905641238745) (lf 8560027917512914272268) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 738671706776043540) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 864770297587531792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 100067101294636) (lf 69823216705591) (lf 69823216705591)) (node (lf 942183) (lf 116009885728810) (lf 942183) (lf 942183))) (node (node (lf 11610988683) (lf 3309885) (lf 8707610890496253411364) (lf 11610988683)) (node (lf 1053944578930204834) (lf 7600770210677578252312) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 9150593966940080570422) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757233557544) (lf 1062965523690389572) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7674638256168252833928) (lf 3342703) (lf 855777391849996330) (lf 7674638256168252833928)) (node (lf 91277957943850287122169894) (lf 819749693805658140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 950363984107126792) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 74770817679368) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537050976269) (lf 13087604776) (lf 8560172060188781084734) (lf 33537050976269)) (node (lf 105015642742935) (lf 7600923336363444011038) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 1062965520469164052) (lf 8120901717) (lf 8120901717)) (node (lf 17114816755) (lf 7010555458514021908492) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1597573) (lf 1148555360443547838) (lf 9003056020057410568204) (lf 1597573)) (node (lf 8191210140627843104910) (lf 12215148598) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11511308769138242289688) (lf 1008898681950552104) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1007709) (lf 127557510103144) (lf 1007709) (lf 1007709))) (node (node (lf 110510650499207) (lf 3522847) (lf 765703206855852070) (lf 110510650499207)) (node (lf 26940786663433) (lf 94567664025616) (lf 26940786663433) (lf 26940786663433)) (node (lf 1144019871287689374) (lf 9371900847131911159852) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315726437) (lf 122607358148656) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955783) (lf 3440975) (lf 1062939679261130788) (lf 113810124955783)) (node (lf 59926672416781) (lf 1116976278525034520) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 113262583201856) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 8559928836122088685576) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3473791) (lf 1062946276330930224) (lf 1237015)) (node (lf 106114751766697) (lf 954868679756480540) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027399313) (lf 116007872430092) (lf 14027399313) (lf 14027399313)) (node (lf 2007269) (lf 720654015100207116) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 6494019603950962294798) (lf 1409392645)) (node (lf 1008911880453079184) (lf 954876381639639118) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 138001528610987) (lf 105564391079976) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 950363985986175012) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767399558) (lf 3244331) (lf 96767761121328) (lf 7379454317793767399558)) (node (lf 89464347826477860678565896) (lf 102264245534736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115624206496) (lf 1116994970222805038) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676901) (lf 1062965522482430002) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398541) (lf 3440987) (lf 8560081975002093977638) (lf 44533509398541)) (node (lf 130303739076749) (lf 113259898847256) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 139651802185806) (lf 1925323) (lf 1925323)) (node (lf 1941739) (lf 6272631650169745866760) (lf 1941739) (lf 1941739))) (node (node (lf 1253401) (lf 1008895936929988632) (lf 127550328635448) (lf 1253401)) (node (lf 12282388627) (lf 7379454321087469649950) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 1004393985898496014) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 882793497290637324) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1105927) (lf 3293453) (lf 936826793187835918) (lf 1105927)) (node (lf 10773348921001831055364) (lf 16643981347) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356244535) (lf 819749693805674540) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 116009617293350) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476885643) (lf 3424567) (lf 114359947362364) (lf 11476885643)) (node (lf 1044931881915941000) (lf 139647641436176) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15369576645) (lf 1144050653250650158) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 116012436029500) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559503) (lf 3260777) (lf 7010555475006696325162) (lf 114910844559503)) (node (lf 61026184060943) (lf 1116979577059786780) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 1004392885984198664) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 7010528434717234380808) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269787) (lf 954852741804097566) (lf 936856480001851452) (lf 1269787)) (node (lf 16375906452) (lf 1116979577059917854) (lf 16375906452) (lf 16375906452)) (node (lf 2023635) (lf 116009215361044) (lf 2023635) (lf 2023635)) (node (lf 136905708339416) (lf 6494019602851450667020) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1122313) (lf 3375385) (lf 765693304540315668) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 6198817656675055681552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638307647519) (lf 102266124582956) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892581) (lf 950367284923760682) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3440961) (lf 765702100633337892) (lf 11610988677)) (node (lf 1417261) (lf 6715371531134182948888) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 8265006138411358617658) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 1099005866588143720) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094675) (lf 3228021) (lf 1062942977796046890) (lf 10403094675)) (node (lf 26941189365801) (lf 1116987273641295900) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191291231262545068174) (lf 1004417075240370184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528306159701) (lf 1071931485487300616) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478164998020038606860) (lf 837764099630121004) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1107989974220161174) (lf 9371810767442782191646) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 122606553661476) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 8707655913298387664908) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1597575) (lf 8523817057) (lf 765699907113009166) (lf 1597575)) (node (lf 106113677910169) (lf 1116999922186387510) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064487979) (lf 6863008542915004121128) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007699) (lf 130856850292846) (lf 1007699) (lf 1007699))) (node (node (lf 84122371432581) (lf 3260709) (lf 1071947981517602854) (lf 84122371432581)) (node (lf 57727112241161) (lf 864770297587679248) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356260921) (lf 139649520484396) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852630117) (lf 1044951123838697520) (lf 7852630117) (lf 7852630117))) (node (node (lf 927828394321764490) (lf 3375445) (lf 1044925280483246116) (lf 927828394321764490)) (node (lf 59927477723149) (lf 7084387477402337886232) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668971721) (lf 123158187999296) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943819) (lf 7674512142180183867400) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691192343) (lf 3244417) (lf 9003056039848619868208) (lf 3691192343)) (node (lf 105564995944616) (lf 13422362652) (lf 105564995944616) (lf 105564995944616)) (node (lf 696403) (lf 1004407179904008204) (lf 696403) (lf 696403)) (node (lf 8121147447) (lf 639588116927201292) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 8560054940210190172174) (lf 4630683653)) (node (lf 303139) (lf 1008922875703066708) (lf 303139) (lf 303139)) (node (lf 1126004372998078618) (lf 8265069178910537269288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 1044957720103157796) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885787659) (lf 3359023) (lf 1062946279820984368) (lf 2885787659)) (node (lf 97318121824393) (lf 7600923328666862616592) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953452704) (lf 1116998268757737518) (lf 12953452704) (lf 12953452704)) (node (lf 1892455) (lf 116011227922488) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 91263492096038) (lf 10035389090457605750796)) (node (lf 1062946280693907596) (lf 123155503644696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15906513099) (lf 136353669906516) (lf 15906513099) (lf 15906513099)) (node (lf 15906676909) (lf 7010501413119470108680) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573011789929414664) (lf 107212987154460) (lf 882809985133166648) (lf 10330573011789929414664)) (node (lf 16308920467) (lf 774706000413687838) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 1004399483456716814) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147449) (lf 6125057699778824273932) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 8781505941087655018510) (lf 4764852231)) (node (lf 11342749829) (lf 17047249022) (lf 11342749829) (lf 11342749829)) (node (lf 35738356211759) (lf 954857684640055340) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958062240) (lf 1062965521677123622) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 15944059559947) (lf 3309881) (lf 134151156957244) (lf 15944059559947)) (node (lf 90067113590792198824411146) (lf 819738698689249304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295801989) (lf 9150422830154240180278) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 129756532932668) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114909770817677) (lf 3195245) (lf 8707655929791062081578) (lf 114909770817677)) (node (lf 34637770743823) (lf 864783491727163420) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 1004396184519131144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877774) (lf 792708304966385672) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3959660571) (lf 10603749406) (lf 1044949469739221052) (lf 3959660571)) (node (lf 34638441930791) (lf 100066161770526) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826967) (lf 950356288330924052) (lf 1826967) (lf 1826967)) (node (lf 8523833403) (lf 7010528436916257636364) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 855765297222090772) (lf 22541666230281)) (node (lf 127005875298439) (lf 86871082516496) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691405495) (lf 7600959372857044434988) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876131) (lf 1062965521945559082) (lf 1876131) (lf 1876131))) (node (node (lf 43432789811215) (lf 3195205) (lf 8707628904894762926116) (lf 43432789811215)) (node (lf 59926672416811) (lf 92369177608216) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259986953) (lf 109963645616186) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425576) (lf 6051162634893771505672) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1220629) (lf 3252619) (lf 8707718980185845383210) (lf 1220629)) (node (lf 26941189333009) (lf 123151745138716) (lf 26941189333009) (lf 26941189333009)) (node (lf 1712209) (lf 1071972718918615048) (lf 1712209) (lf 1712209)) (node (lf 1675405039932047444) (lf 1044909887320457224) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10551960982613777399830) (lf 13087637548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558553) (lf 116558836432926) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 122606956314666) (lf 15101272277) (lf 15101272277)) (node (lf 2048236) (lf 855760899175546892) (lf 2048236) (lf 2048236)))))) (node (node (node (node (node (lf 90119) (lf 8523800639) (lf 936825693676208140) (lf 90119)) (node (lf 105014166282395) (lf 123158389325870) (lf 105014166282395) (lf 105014166282395)) (node (lf 35737953443865) (lf 139648580960286) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711950553) (lf 14161281080) (lf 16711950553) (lf 16711950553))) (node (node (lf 79791760533807327459983364) (lf 3490077) (lf 792723705108496420) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 9150341744470226436112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200686117023) (lf 8265069181109560524844) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990891) (lf 950357389721616432) (lf 1990891) (lf 1990891))) (node (node (lf 81605370723245044522893318) (lf 3375433) (lf 8560081973902582349860) (lf 81605370723245044522893318)) (node (lf 59927477723179) (lf 8264916047727113371672) (lf 59927477723179) (lf 59927477723179)) (node (lf 57730333745161) (lf 123157785346106) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 630578718380752904) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 3187075) (lf 96761050234928) (lf 10268876947)) (node (lf 35737416572945) (lf 1008906378532012060) (lf 35737416572945) (lf 35737416572945)) (node (lf 1513262256791027728) (lf 116009215295500) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16712114405) (lf 8560145008904202862600) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597587) (lf 1729451534196670528) (lf 6272631653468280750094) (lf 1597587)) (node (lf 106113677861009) (lf 12482797626) (lf 106113677861009) (lf 106113677861009)) (node (lf 94902964506261946789871642) (lf 9371765736944066543656) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608356753915930) (lf 1004396186398179364) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187435657) (lf 3227943) (lf 855777398426681386) (lf 110511187435657)) (node (lf 57728185999397) (lf 7084369458605781860368) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592305) (lf 12214255662) (lf 4362592305) (lf 4362592305)) (node (lf 6778560549) (lf 1098994319367241776) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3359063) (lf 8560226089090658467876) (lf 26939175854093)) (node (lf 130304007577771) (lf 7600923333064909127704) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 123158724870216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 87970057486344) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 900827137522073616) (lf 1062947375842558002) (lf 12282175639)) (node (lf 1466419) (lf 1117015860944044060) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1071979316256817164) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 738678309214519308) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 8781442890692871716878) (lf 13221568645)) (node (lf 1368227) (lf 1144030866671910996) (lf 1368227) (lf 1368227)) (node (lf 33539064438813) (lf 9150539916047970631720) (lf 33539064438813) (lf 33539064438813)) (node (lf 1040479) (lf 950352991003951142) (lf 1040479) (lf 1040479))) (node (node (lf 9597722763) (lf 3260721) (lf 104464342564920) (lf 9597722763)) (node (lf 128104447385737) (lf 109960827043856) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 1008922871206674478) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 129756532932664) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015053) (lf 3162467) (lf 1044926379994873894) (lf 97316511015053)) (node (lf 26941189349391) (lf 9372062965723380514840) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906513037) (lf 950336496316022792) (lf 15906513037) (lf 15906513037)) (node (lf 61029808201775) (lf 747672308961034248) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 88520954912905) (lf 1335324) (lf 1071971067906097208) (lf 88520954912905)) (node (lf 16443138213) (lf 9150359766565317345310) (lf 16443138213) (lf 16443138213)) (node (lf 103367511432038938879508502) (lf 122605076447246) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121032761) (lf 738667308729532428) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 882793497827508244) (lf 13355786375)) (node (lf 1368103) (lf 756683904920027152) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 7379517379178834346028) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 950357389318963242) (lf 942181) (lf 942181))) (node (node (lf 9887652997285959254020) (lf 3195197) (lf 747687701855387684) (lf 9887652997285959254020)) (node (lf 102815948431499) (lf 6346391613663047041048) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 113261912113206) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 1062972120357503038) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844690577) (lf 3162479) (lf 93462515351594) (lf 114910844690577)) (node (lf 61026049777679) (lf 1116985074618007580) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 122604673761288) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255348851) (lf 8781442887394336833544) (lf 8255348851) (lf 8255348851))) (node (node (lf 12550627475) (lf 837761900606865448) (lf 1071984262045827132) (lf 12550627475)) (node (lf 93696104730988573316399126) (lf 102265185058846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 950367283447365652) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 9002776796880513089548) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 140204578824383) (lf 1098955282677465100) (lf 1138821)) (node (lf 105014031999119) (lf 878304194132918326) (lf 105014031999119) (lf 105014031999119)) (node (lf 11511056563710617518104) (lf 837761893560336424) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16711884953) (lf 116011228725310) (lf 16711884953) (lf 16711884953))) (node (node (lf 79791760605869320014209028) (lf 3440927) (lf 1044925284241702948) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 7379472327789397770256) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551833759) (lf 8265096202707324796972) (lf 140200551833759) (lf 140200551833759)) (node (lf 1597603) (lf 96762593771568) (lf 1597603) (lf 1597603))) (node (node (lf 113809185431687) (lf 3539273) (lf 90163980468260) (lf 113809185431687)) (node (lf 59926672416805) (lf 900803493190025240) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 139650460008506) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 639585917903945736) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295441557) (lf 3359103) (lf 882802288551755824) (lf 14295441557)) (node (lf 11215908654132681342992) (lf 12482723868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858284177) (lf 950352989259120652) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712114405) (lf 8707800026287440527368) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 747675607495917582) (lf 1409359877)) (node (lf 864779649745617040) (lf 1116998271643877440) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 94905178124557991190806554) (lf 9150422822457658785832) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728715) (lf 122606552809508) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3457321) (lf 1062942981286101034) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 9371765723749927010320) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362543153) (lf 927843783054671918) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 950367285460631602) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 3539287) (lf 7010528451209908797478) (lf 44533509398543)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 123159127523406) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 200118431989804) (lf 1044923083607834632) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 12282224791) (lf 1116999919636250640) (lf 104457765879864) (lf 12282224791)) (node (lf 11289920813158002606098) (lf 756691601904173086) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632900) (lf 950349690858405902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 801728703997820940) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 855761998687174670) (lf 11074183301)) (node (lf 10773096719422698307588) (lf 15033983072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1423172670715281436) (lf 136350717116456) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 2089183) (lf 950357389050527782) (lf 2089183) (lf 2089183))) (node (node (lf 10403045515) (lf 3227955) (lf 134151156957240) (lf 10403045515)) (node (lf 8560081976655523119240) (lf 123154966773776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115941660810297348) (lf 1144037459110920238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 116011227922492) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3178857) (lf 8781587019075087368230) (lf 114908697059465)) (node (lf 61026184060967) (lf 954849988058529820) (lf 61026184060967) (lf 61026184060967)) (node (lf 129756332376204) (lf 116009215262728) (lf 129756332376204) (lf 129756332376204)) (node (lf 13503516619794991923246) (lf 6567806576947399835656) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972861642219094152) (lf 139651063988252) (lf 1044939574134423612) (lf 972861642219094152)) (node (lf 16376021156) (lf 864777994169073694) (lf 16376021156) (lf 16376021156)) (node (lf 2023641) (lf 1044957718626762766) (lf 2023641) (lf 2023641)) (node (lf 136905708437736) (lf 8707601870102859120652) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11208417415) (lf 3227925) (lf 6494001592850987663380) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 900799095143366672) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576082975) (lf 9150404810258172526636) (lf 34638576082975) (lf 34638576082975)) (node (lf 942187) (lf 122606955495466) (lf 942187) (lf 942187))) (node (node (lf 95117487743109) (lf 3350935) (lf 6494019616045590200356) (lf 95117487743109)) (node (lf 1053936882281627786) (lf 86871619387416) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 9371954895824997842998) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915977) (lf 1062977069569114216) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422724115) (lf 3482023) (lf 882798990016872490) (lf 3422724115)) (node (lf 91277957943850287122169870) (lf 837764092583575580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 936823494854443016) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 855758700152291336) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478020865789331144716) (lf 1116985077504344104) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 135802505322663) (lf 7822284265248361283614) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 1071972719723921428) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 7231916387398939181068) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1138823) (lf 1148555359906676926) (lf 9003074034455920082956) (lf 1138823)) (node (lf 8191210140627843072142) (lf 12214362166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1531963) (lf 11274666024) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 127558315409512) (lf 761883) (lf 761883))) (node (node (lf 92919001325703) (lf 3178789) (lf 91270202982438) (lf 92919001325703)) (node (lf 57727649128487) (lf 9150359758868735950864) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144019871287656606) (lf 123156845821996) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852597349) (lf 1004407182319927344) (lf 7852597349) (lf 7852597349))) (node (node (lf 711647915559436422) (lf 3457359) (lf 855774093315112996) (lf 711647915559436422)) (node (lf 33538124849165) (lf 6863008534118911098904) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 9150512907644345892928) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 720657313366704136) (lf 15906726091) (lf 15906726091))) (node (node (lf 1677910035) (lf 3506559) (lf 1071953475719888944) (lf 1677910035)) (node (lf 97318390276241) (lf 1008911876090232860) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206673) (lf 122604942196748) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 6051171644292049518604) (lf 2007253) (lf 2007253)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 765690005736996878) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 13825761358) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 102816351084699) (lf 9150449844055423057960) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 1004407181514620964) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399556) (lf 3309867) (lf 96767761154096) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 9150422809263519252496) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953567408) (lf 1144016568389681198) (lf 12953567408) (lf 12953567408)) (node (lf 16443547845) (lf 1071972721737187378) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 3490139) (lf 801731996895559718) (lf 44533509398537)) (node (lf 792728653582860428) (lf 8265096191712208519192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663115) (lf 123159530176596) (lf 1663115) (lf 1663115)) (node (lf 15906726061) (lf 6493992579054663139336) (lf 15906726061) (lf 15906726061))) (node (node (lf 31337759301641) (lf 1008913529116033048) (lf 129749620326456) (lf 31337759301641)) (node (lf 16308953267) (lf 8264898036627138740254) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109380) (lf 950352989393338382) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372063017957968363702) (lf 1044923083876270092) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 1044913185855340558) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 16643981379) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356244527) (lf 837764092583591980) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622460577) (lf 122606687060006) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624500363) (lf 3178809) (lf 127554087092284) (lf 13624500363)) (node (lf 1400875) (lf 9372062961325334003728) (lf 1400875) (lf 1400875)) (node (lf 13490495621) (lf 7084387493895012302902) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 122609505796156) (lf 16040911015) (lf 16040911015))) (node (node (lf 88520417976457) (lf 3309929) (lf 7231916403891613597738) (lf 88520417976457)) (node (lf 34637770743847) (lf 92362064068636) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523106831) (lf 950350789967396872) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773452495) (lf 7674611221371986198536) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080612379) (lf 1008913529518686238) (lf 1044942872669356092) (lf 2080612379)) (node (lf 1499191) (lf 1144001175226794014) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 950349691261059092) (lf 1728663) (lf 1728663)) (node (lf 136905574121688) (lf 6567806579146423091212) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 13745036271623) (lf 3408153) (lf 792714902304587796) (lf 13745036271623)) (node (lf 100616656707719) (lf 6346391609265000529936) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216672815) (lf 9150422824656682041388) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925349) (lf 950373881993625642) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3506497) (lf 7010528450110397169700) (lf 774698310208405636)) (node (lf 26941055131685) (lf 6862945483724127797272) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 105565599039546) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 1071986468652433516) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013707411) (lf 3277173) (lf 1071950177185005610) (lf 12013707411)) (node (lf 35737416622125) (lf 1144008871808172060) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297806) (lf 1044951121154342920) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306045013) (lf 855758700152324104) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10478164998020038557708) (lf 878304193461829676) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1107986125593821334) (lf 109961766567966) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 116009618112550) (lf 8120901705) (lf 8120901705)) (node (lf 16846332141) (lf 9002803818478277361676) (lf 16846332141) (lf 16846332141))))) (node (node (node (node (lf 1204363) (lf 8523817025) (lf 87970460139534) (lf 1204363)) (node (lf 123705863954585) (lf 1144021519950659638) (lf 123705863954585) (lf 123705863954585)) (node (lf 67624059232307) (lf 7084369471799921393704) (lf 67624059232307) (lf 67624059232307)) (node (lf 679963) (lf 134154579869812) (lf 679963) (lf 679963))) (node (node (lf 92918464454789) (lf 3309861) (lf 792727003643379754) (lf 92918464454789)) (node (lf 31339370061861) (lf 1008885487811018768) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260913) (lf 9372062976718496792620) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693637) (lf 1044957720908464176) (lf 7315693637) (lf 7315693637))) (node (node (lf 927828394321764486) (lf 3391829) (lf 1062939679261163556) (lf 927828394321764486)) (node (lf 90673421238059478307651620) (lf 7379535382582227583000) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311039013001) (lf 136352327729216) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 738678308946083848) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 878285499884830736) (lf 855781789896474674) (lf 3691241495)) (node (lf 97318323159184) (lf 1117002666804314140) (lf 97318323159184) (lf 97318323159184)) (node (lf 679955) (lf 1044951121422778380) (lf 679955) (lf 679955)) (node (lf 8523800679) (lf 720657313635139596) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 8781415869095107444750) (lf 4630814725)) (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 1126004372998013082) (lf 113260972589096) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321693) (lf 1062965521542905892) (lf 6510321693) (lf 6510321693))) (node (node (lf 5033271307) (lf 3457327) (lf 1071953479075741744) (lf 5033271307)) (node (lf 128104984289447) (lf 8265006115321614434320) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 1144019866924613678) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 122608297689144) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750792) (lf 3440993) (lf 1044926379994841126) (lf 10035389090457605750792)) (node (lf 1062944631225090188) (lf 9150593950447406153752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906463941) (lf 139652204838996) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 8560027915313891016712) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573028832560988180) (lf 100066497314844) (lf 936853181466918968) (lf 10330573028832560988180)) (node (lf 102816619585683) (lf 6715389548831227346974) (lf 102816619585683) (lf 102816619585683)) (node (lf 729159) (lf 950357387439915022) (lf 729159) (lf 729159)) (node (lf 66528440295481) (lf 6272631652368769122316) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4765048839) (lf 3326223) (lf 747685509006147604) (lf 4765048839)) (node (lf 15369314469) (lf 6198790635077291409424) (lf 15369314469) (lf 15369314469)) (node (lf 35738356211743) (lf 11543101484) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709957996704) (lf 1071972720931880998) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 15944059559941) (lf 3359035) (lf 1071961175657136190) (lf 15944059559941)) (node (lf 90068884532267570048622626) (lf 954846689523630104) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 9371783759039157452854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 129757338239036) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559501) (lf 3244397) (lf 9002803834970951778346) (lf 114910844559501)) (node (lf 61027123585067) (lf 900812289282998300) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 950356287525617672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017663182) (lf 792708305234821128) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 3959676955) (lf 13087522846) (lf 1062963868517138492) (lf 3959676955)) (node (lf 34638307680295) (lf 9150404802561591132190) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 950357387842568212) (lf 2023623) (lf 2023623)) (node (lf 8255332411) (lf 7231889365801174908940) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 40133852274697) (lf 3375389) (lf 1062930883168141332) (lf 40133852274697)) (node (lf 819747502366670982) (lf 9150296708473952649232) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691405471) (lf 8265042159511796252716) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925351) (lf 1062972119015325738) (lf 1925351) (lf 1925351))) (node (node (lf 43433863553039) (lf 3227973) (lf 792723698129174564) (lf 43433863553039)) (node (lf 33538124898341) (lf 9150341748868272947224) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874309) (lf 113262180548666) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 6124949611188743929864) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190509587) (lf 3408249) (lf 8781505956480817807402) (lf 46731190509587)) (node (lf 35737416622097) (lf 376860) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412361) (lf 1071979315988381704) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114419) (lf 1062924286098374664) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960982613777399822) (lf 1144008874291871788) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524816023607) (lf 123155906297886) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 116010289201200) (lf 14564368585) (lf 14564368585)) (node (lf 16779215084) (lf 1044912086343680012) (lf 16779215084) (lf 16779215084)))))))
set_option maxRecDepth 524288 in
private def p41620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91402580cb04ca0a2416283c71f1a3dac360816f0756233441788a504de0d9492dc2ef0e3e3e427c4d2651ee219c47c2849d1e920f743b28f930d7208fc9358f1d048a0d5c20d88731e16012c1328289058a0f1c7c68f6b0d8205bc1378d75a4f20eaa439c1ed017a0c1422582dd105b4a0c472467190e63e243b28f9310e63dec7c786711eae0c1c38486b91e9208fc9358f1d24ca3dc4122826505120b141e38f8d1ed61b040b783db083a0eac46688cf105e20cc45288b504de497417146718eca3e4c43986b91e9208fc9358f1d24ca3dc41228f8904ca0a2416283c71f1a3dac0b783db1aea02e406880cb1e263c2c02d80350a5e2294417882d119a002c33883ae9aeb3c747b5816f0d8208fc6b88d7505de0bac34487230e3e105c2198f910756233441788a504de14bc1b380551e2600a40bd85e1041e15cc0904f898096014c2a948739ef61d947c986b91e9208fc9358f1d24ca3dc41228d711aea21cc92d8f57060a3c2c0258265058a0f1c7c68f6b0d8205bc1ed841d0756233441788a50512493493d87651f26499412286b9060a3c2c0258f7104ca0b147c687c70eca3e4c7a4823f24d63c747b883c71ed605bc1ed841d07561044465898711ad21ce93287651f263e241228d711aea21cc7ab925b8e320bb417787f708664902439d25b1e92499493a8f1306b231623b2cf4924d63c74932824510e61d947c682c50d5e497c1328f8b005616b49405287a50621323b2cf710f8a1a5c14d86c10eca1b923b7c76f0ff54a162d485ad1f1649f626080530d76137a3b2d2651ee21f1434b927d1ed649ac78e824512a220bc473895d12e61df43bc85ad0cde1d947c592850e523e3a942cf7b07ae152478581ed1f12113c2288417060a0f0c7ab801f0e320bc2439cf4924d63c747b8928505120b147c686970f8a1b0443985a90b5a3e2c26080530d76137c27986e912aa20d446d8f89082121ce7a49285058a3e349328f710f8a1a5c144823f10e620ac451852f00b63c4c94388d9105e25cc3be52879ee2104424d9275a4ea3cb2439c69712e21df241cc83910e54a169358f1d24ca497c7c585ad007a4a02941c98711614a0635184bf1ee21f0c93fc77d12ee20d448084d0a4fb08fc9358f1d24ca3dc40b7876907b60ebc465882b12e249f492f8f8b0d4616b43e1877aa4fb49947b883db047e1da49358f1d02de0ebc466882f114a232c41588d705120b147c687c50a5e104402d927b9e5a126c789927582a20e82935d265048a013c9358f8f0d6a099416283c507963e347b58f930d2e49d293cc8a524ef262c466526b809e49947b8824524d63c2c1e283cb1ef63dac7c982430ed21a7493a82650cea19dc3578f8d0f8a1de44b8882b1146232c9398f4924ee0eb420b841d1eae032c178527787ae0a02939c24305360f6c93952758ed2090c93a8f70a4d749947b883c507963dac7c982430ed21a74935925f24eb0a2415b82c51e923e341ed87c50ef225c441588a3119649ce297927180120eba935c0db24d549be141926d802e0bba935c7270aa549a6419895f0e6149961988f8f1ef60cbc78583231eae02f438482f524ca3c749348f6b078e3e4c34e8f1d006a07b405e870905ea1cc4073896310ab24e442a5269806a07b405e8241083a0b8c933c8b11056213407352658e1209041e283cb1ee23dac7c9841d0d3a1da417188b1116a20ac41988e512e2233c226877907fe0eb2931c85124c325f447f525f848a014c35d8264a4bb0d5c7c280bd1e160cbc0618f13028e0e8492dc4b31e5949664af925792fa226a92ac72301ae0bc24a4c833129219ca929cf131f220344928c71f05dd493e39688b1130e256a926c24100b60d64138524b90c249264c8888a823f171c44789831255047608e8017023d491e6028ad3248b03f46994af588120ffc2058af49633100c2068b189f133dec2558f709ecf016436082709ec314146944f5b9eb63e247b0835f1ecd3e261a483451f113d6e7a68f5b06a63d52921c2d305961abc37d524181ae18ea91fc5cb0b92033c069863aa47b034438c82f2a4770be420e8c568e071c0c5fb490d92de243291ccf491ec60d0c7ab52378c9618142cc865a8e072ee43708c048e031c0c33a8700a46b0dfc58952338c9616842fe85e4a4630a5c1458f3ea45f192c303865ca45b192c2c585330ae948ae065832501ed48a638f875ca44f1a1c17651cb8966472a912c72105dd488e22092218fea1fcc3485201a402086490fc1e300514876254840e8a5f1b0413945298a5e17342944aed81f62bb238ec71d0e3618ea29cc5390c761c6c2bd521b8c1a073a576cae901fe2bb290cc60d03a11bb64c6891e8dd71bb433186eaa42f24844c18882a42b18fc0f88655242722044c6893ca423193427385330b1215d2907c7f1102d483632585930cb1482e7a18f5d05363d923b0c71f05e51d7e3b0867f0ebd48260e0891b9116264443a45878c1e07420e9c8931286265a0e5c1d30ba2072a21dc501099a161c47e898b123510e621d86390871481e384872aa40b0e6c132800f05dd480e35f870f0e9d48060d481e1043147fe35586faa3fb1cd48fdc73b0d2131ce6398b8d08862dc2639c445089231ca8fcc64903ae47ca8fbc7370e7a1a428fac1e5042547ce22f91f1833e07f2066c0c9019a18ea8f7c23d04a5) (ReplayFast.packedGroup 6 0x15247c54841897e1a8c2d684d0907f17fc2dd46698a7e18ea062c44f1ec6091406282f50cd209940258f0b06223dea334c0c5089e3d8c35a8f8f06263dea333c9871195108e420887c818b03147b8438f8c6a153a062cf7b071e3e4c2278f6309520314785883f0cce199433486a31f16497c1958f5712ca02f417088b1105623944b08f1d078a108a4b0cf0b1ef607b4228483580da1792333c83f018a3c2c2278f631ef612a421189610cce0cac1e28f571e3a02f40f6803508a223ac41a885301cd25860628f0b089e3d8c7bd84a9071e3e4c029804f1f163c740f685ad08a223a441989750f861df2211c38f1ed6108c333804f07a1108e121883f089e3d8c7bd84a906563d5c4b2842291cf01c42f2483f889e3d8c7bd84a9071e3e4c7c7869d018a3c2c41f8f6b078a3c740f6845111ce23aa41fc38f1f263e3c34e876912c2257c4198975107d25861c78f931f1e1a7439948e7906a258439948438d961bfa41fc7c30ef120b636586fc8ef72404398c96b12ed16ae92f8552818b113c7b18f7b0952012c33383291eae259412080c51e3a0f147b58423883a1dec210c82d089903167bd804b0cce0cd41c78f931f1e1a741948f570e1209044b280db1ae635bc47385ab01e61cc44ad882b11621dec170841b0842108c06280c31f0a189c7898f2d126224cc1058843107e2184446813b03fe29e2473c44f1ec63dec254804b0cce0cd413183291eae259447382ad05263e347a486d1071e3e4c7c7869d0e12090412286fd0f721df44b8882b11620b84061928d1e25239e1c78f931f1e1a74384844f1ec621be395838b25162572333c44f1ec6091413286af1f1a0ab4605438f9ef635d494083291e16199c1c7844f1ec60f2c1e38f1d1ee23dac0f680350952090c0b7844b11ca239c474882b105e20cc46588c310de19c41c5840103050e3e20b8667089e35d494083291ec609141c780d10ec20bcc7c8867f251a3d2411f86c7078e3dc47b584a905264a2493c528d80d60a0a1c7cf0b089e3d8c789812701760f2c78e8f7103da00d425480e3071e213e427928b9316230a333cd75089e3d8c1228667082e4a347a4928b0506005c03587611e260d547c8528d889e3d8c122834f069a3e4478980d10ec14a2e2278f63048a19fc36b82f31f2203441aa8f12a5130f5c1ed8f49250b09fc14080170cfe0bca333cd7525020ca4785844f1ec609141e583c71e3a3dc47b581ed006a12a4121816f0896239447388e9105620bc41988cb12a221bc33883b103060f5c1ed86670cda10042028f490dca0a043688f8ca50335d435c844f1ec6091413283cb078e003c0258f1d1ee23dac78581ed0952090c940844b11ca20ac93d88cb1e920f6c3385281848a105c1754d758d72113c7b182451eae09044b28d7504ca0f2c1e3804b1e3a3dc47b58f7b1e1612a420e88729aeb25947ab824125023e3c3848f7b1aea1dec45888b507960f1c41588331e3a3dac4ad88cf02de0ec4333872c9aeb35d47ab52819eae3dec9408d75883a35d2940c3351e163dec4b28f570482113c7b183cb1e3a3dc4254887292cb3d5c2278f6324720d1c4b2806b1e2525967ab844f1ec6091491c834905061b5c7c8483d907a259293cd279071549fe4c388a2a49f02f49275279918a09bc453c833114d2536339883d1299493e92782e2a4eb256c39647158e2a1c5c31d477b85ea113c3bd8f62a4d73d5c7b19239068a0fa47c2526587164976451898711811dee3bd82df1e161c2419a8f8e8ef702f417d82dc8d272294297c98b1165113e93282450a5e0adc9378f57089e3e143498265001a09fc1f48f6b0ef610747bd477ba4ca14bc9378f57056e113c7c282450d26099400682830dae3e44387827f07d23dac0258f0b017a0f5c93f926b1e3a19c44678f7b10660c1445a82e2889f14bc93f925d089d1a4e9358f1d0d723e4c932852f056e497c3578529250a3dc47c687c50d2619d49378f5724fe3e2c01e84bf048a0a04141805500d63c4c06192791f123e141f48f6b02de1da4005877b24ea20a293cc3d724d63c7435c8f9324ca14bc15b925f0d5e14a49428f711f1a1f14349927f089e3e141f49278a4df0adc122927b04ca19d433b926ea4ff0adc93282450482090c7ab8f6b24f6099433a867705020ecc176527b801a003c141867f05dd497615b9265048a105c7c48f5705da0bac33b800f04c93e2620d8f7a889f49ac932852f056e497c7c58f891f263dc4122844f009609943578f8d0f8a497293ccf6b0ed219c43bd88cb24eb261c4b8525d9e3a16b4351803d097e49fa227cf0b24d63c74932852f056e497c7c58f891f2616b43518f711ef612742a981ed0d6a113c474883312ea1df43dc87c51f1a494e36886fc9f1314bc15b926b1e3a49947b882450d720994007804b078e3c2c7b58f7b03da05bc20c83d9093a0eac465882b11ca112c18e83051f1e3d5c3b2c71905dd14be2978f7a8ce305bc1d5452f8ce23e143b28f930a5e10646bac3c71ed514be9328f490ce23e247ab926b1e3a497478581ed24a63d249328f710ce23e141ee87651f261ae411f926b1e3a091400780d104ca3c4c14482c5078e016c7c68f6b0a5e05bc6ba5253848a3e1492982ef0e323e3c18e8b6aa4a70d941b19252a4bb3d249328f710ce23e141ee87651f261ae411f926b1e3a)) (q (ReplayFast.packedGroup 6 0x21da960c7f10f4e4afe327848110294af648f898d11194aee2d989211306220c0f952b98d96204a95bc77f0f0e1a42440c98d11014ad6445899111e14ace0d387b307e94ac60eb91f9255f07cc956c88b132221fa955c6010b754aa63d392a78f2218043e852a589c61422129c03f04a54a8e20585fb038149460659250a5431b6c36c85e4a53f1c7c3ad529d8fe24a6e3d98814a5331a5c3e086e485b7091c36d82daa52b1a2c33f806505054a3e35486fca5131aac37e5271828e03da936c6a924221bea935d28b113120ae368882aa4d31f1c372525b8dae1d6a91dc0d50c753cb60a383a0889f092c227489b9e5a226a91cc60b0bc9489e30781ce905f1b5c38f926d050d1db638c82ec87d7092c3b683eb105e0a12911c6a90da20afc37e4f9381960baa7c8d26911353e3e387836101860b827c6c6d1057e4a32451c05b06b208f445182710cc619ac1288f131ec5228e11e88a3114a261c4c58897116609443328f6291d725ac4754f898f163e163f287fa9ee31b2c3ad4f6b847a1a6c3e38251082222644c588d89ec7030c1ac82e09eaf092c1f482809e93182c37c87d29e3b034417744d1897e1342789d283112d240e49c89029ae749fc44b4a8d8a8218ea4fcc6c10dd109d61ab841b05be0b74335800704e925de366869092a713ac01448cd92d625dc3bc48cb897e16b42674833849619fc3438287105f00641e147d783da0ef2227c017003e0a1c34083c288431c1c39543bd8176049c0714351913625f4474844c85b701c414240c5818a09642108f7106a23d5c2278f63077a0b6c1a2882f1f0a49ac7bd84a911950ef67bd844f1ec63dc425483bd084219ac33280c505763e347b88d730512113c7b1838b118a20cc3e389530dc9108606283bd05763e3478986bf1f223dec46689f9078e3e1454683e9082e20bc21047cf8f9e173c3eb4f139ef603141de82bb1f1a3dc46b98289089e3d8c25488cd078e3e4c34b87c513f23e141f4882f07161b94785c8c51ae325f44a94a8d877a0fa441780c51ee20aec7c68f930f8a35cc12286d718c20a1c00c83c30eda1f3a417c3bd06a23d5c2278f63048a20ba4fcc3511eae113c7b183451f121082466c44f1ec63dc425483511eae3dac20e8421068a232c7c24421889e3d8c2108f709197031412f825d077a0d447ab8d73089e3d8c1228349068e3e4478986d700d60a1c63a847d13f2488c458c1e903ce00a2417c349068e3e4478986d7105701ac143476f8482106c24f8872877b0d4422792391e923d5c1208d73018a0a247b883bd0ede3dac1ed826f114a20bc45988cd1ef6107493c866f05bd1dbe062828906a23d5c1208f49089e48e41de8f710ede3e141ee826f114620ac4728f63094635cc7c4928e8edf113c7b88f63151a4a241de88cb06a2113c91c8f491eae35cc06282891ec63dec12e83c5078e3c743b78f8f0e1222c441588c111ca0e2478584508edf031422782d30ede1b2c38987fb101e1d6a083c85b020d1dbe7c8844f1ec60d4491c8f71018a1dbc6b982891eae3d241de870f1ae222c612088a3116209c400382e08edf113c2578f62877b3dec1de80c5089e3d243358f7106a248e47ab82411ae60a247b184a90ede0b84003926504d935c641588c107151dbe2278f631ee212a41de80c51e920d4491c8f5704820a2445888b3105620bc46b88a5082209b40038d711ed60f1c3e18f92877b0914062844f05a61abc7a486c71f221af433586631ee20d4491c8d7305123d8c1ed8f6b1ef612a43b78027077a1a44389886f1f1d1dbe1a8844f24723dc43358f49048a0f6c7b58f7b078e489c20b83d70ede0f0a785c12303da03dc7855227889e3d8c210c4a906a23d5c1208d7308420b7a6b8c351089e48e47a48f57048235cc06282890cd619b417088b3116a20bc4198f71114a233c1ed927104d9232e062825911953176242875a98b31a1c3ad48cb81720d4422792391eae09046b98f631196105c16e88b1105623947b88f7b09521132465c44f06a248e47bd8c59244e0d447ab8d73089e3d8c6b8923b1ed60f141e38f1d1f2620044658c5d0a9216f2414c8290015489e7898d73089e3d8c785816b252931661a88f571ae6113c7b180c71e163dec91d8f6b078a3c740f68b6a86a33dc42278f6306a22a362548f7a86a34a246b9844f1ec609141a88f8518b23d24913801701960344785816b1e26049c5448a8d06aa3e4438f86d705da11f4143522786a23e1462c8f49251235cc2278f63048a0bac177871f1f2231ec62f847d06aa4a5c7894c5986a23e149448f71048a31641ed8f6b08620bac1a88f851ee231641ed8f6b08620f5c9448245003e489c1e14c59a51235cc2278f6318b2032c0688f0b02d63c4c093834d151131661a88f85251235cc2278f63048a0bac177871f1f220d3c62c847d18a90d4692d80cb01a20d4292dd2891ae6113c7b1824524b6317a94bc06b05de19fc14343519e164a246b9844f06a23d8a94ac12715110d460b58f13024e0d44544525b86a6496a949c12707114a461a9838aa51f11347bd528984b20312940c1e7087949e611f83db07593e2e451898711820e22796c97d11d135d610781169ae70bd42278f63048a3dec18882f906263c2c7ab8f8f01961d926b7c7210c7529e6417895d0e5125964be895e92c349741c848cb8b5a) (q (ReplayFast.packedGroup 6 0x24e442448db92d6236a438c96b10e119ce4c386729053261c4144933930e259a3f1c9890fc51e8e4bd87a28ce7251c3394931929619ca313c9350c4d24be49b8626925b24c4313492b9266189a2e3c92d0b8d24a649785c690d324ac2e3483b9252171a0b9c86902e5002e41d800a906320c400553e18d8209ce11f8272a7bf067c0fec64903f94f762fa86558c86195297bc5ff25ed47ce32491f2a573193c95c530d8c964c329d1c60f27451976327865c87d71b641f54841807a2102415c24710553e3e1208f8e9e3b092478e528d848e4a32928c24924a148f6124923ca7b71b5c914522584924892907c64f241d1d86124876089bf130426f47718b4a1dc20bdc5a702f509961228264850b091c1424287848e0a1a175c24905d5197e325865e8cb3192c32c4283848e0a0a140c247050109fe123827e8b7b16842de45b98b4216e22bac64d0ae91986325866089e3130c27842f384920bca176c24905d90bc612482f085df092417745778c9a15da2b9c64d0ae515e632685788af719342bd481b8c9e206a409c64f1025205e32788168787092c1e14587834e161a10bc651042d084632882108427194410942158ca2085240ac64f1029206632788188cb7181432d534989124d22980c7ad26013e361238f8ca4ab092492a526f864649ba9ecc6df0f9d08663288218a7af077c9eac45327694f4e27485e4a7a307ec311855ea79f139c2c7852ca79b14cc2a753cb808202b29e4c6810df91e4e0ce83e489b316843c984d8a5731ec495c53c78fca4a6a9e2c64d09ce17929e1c8e1111906260e681d103120242968c65125a1259628885e48cb7192c2c9865a91ff259447f53c18d5e1bfa9dfc1a7039d25fe4bf87c8821304240868028a77b033c0f553bb834647d29dcc5e10a594ede97781baa76b19240cc81fca76719040c092f0a7632c240c08c90a75f1c4c3fe53ad82fa06ea9c9d39319394eae3f487e70d214ea64108c9c9217260c48545b18b3a060497892170b6123de041840726ad224e44988f7096123e69cb84b090fb21f428488f9121d222647c8888a6af19040c081bb25da4bc264cd35719314d661fd9358919f25f446753a78f4e4e963079388a7471eac3ea53a18f161f3a97dc65109ce163c97d53818c064e0294dc651091e4a6a9cfc0f100514e762ce85b0a73719049ccc18125894e5e44088f2a72b1c4c9985393903e326a9c8c4e30a154e3e35a8800a577190495d538d8c1e1f429c5c7ab27131e2c3e85387848a0f3a9c2c7a70fa14dc61e7937107a14e0e44788d507c920de0058939106d16de24585b6a7031e5c992537f8d521a429bec199037d4dee0f485370c754de603e81c0a6ef05f40f951f18c9211e48f8529d8c9e4a729bac7eb26954dce2ce817d0b654dc60278264a6df192423a91f0a6db2204431486791f2219a488c99112214dae3f59354a6d3010c05653678dc23dca9b2c7eb25b14836302920ca6c703343b2c04101ed070e12487648377070c2e081baa6c311dc9a753358c96087c99a46158c4a18540f9535f90f223d29aec38706f62a2297bc5a125ed4d6e37085f70102138c2c0850aa6b30dec22e84b0a6af208464f52b38ba2178c3e845b787664aca26cc4d90b6d20fe2d08797107d4d563c587faa65317bc99453518346194410d821103a207340849350a41744d4158920aa6a71e2c9555351830e02429a7c26907c922fe4b788bea69b06040f953258b424c929a5c7730ff5062e0c8818b00514d2632881af03ca08629a3c77310014d16299863a87e721fc0fa43f187e2178c1f953438c8206040cc92c4a5171ecc96d48b391664a2c1c445bb8b421e5c2dd52cb8ca24b2a9a0c64b0b2e197a99fc56d02394cf63259334a677122c9665339814e48624bfc6ed12fd024604e809100514cde32787e50f66121440a48d387c210ac46988e1931a2382468c99111a14cd6304865ca667138c493c991124e171a998c7ad0f621a42997c3a707c126564ca891792de245a996c07f03814cae3cb87faa65306040df53278c9619728fac651091a47d2992c18f0b754c8e1d983d0a6430444908531f8b4a18ea98ec6d10dfd4c6e0668028a6331f9c3fd53178f561f4298ac07f03794c3e328930ea627078401453118be2161432a530f88fe47d2955c5a12555225647c8894a61b165c32d530b911e0f8446ac98311a94c2649f8879930621e2983c7a90f4a1a42982c7eb0ff54c0e2e388751322249a4bac97d12e94b563278487042618e440a52d38c86077c32a893b1322066423792d291174b5444547ed8fde1fb434853018b4a1fb43b852ff86c2465a97ec64f0fe2123440d52fb822215d297cc5a10b754bde26985b6a5eb1634299854ca173431c25490b8a5e716842db52f183ba11140f952ef83e64bb64408876a55f075c0cc92af03f94bae48d81bea5d3066496340b7835a13ac2f240b5816a003405b52e78d964b9635486fea5c71b7c3ea52e183024aee2ce92baa5bf0ecc21c52dd8f4e4b6e32787e510294b661d9843ca5af183c0e652d5932224ea969c88b03f94b460f1810904214b162f7859d258923de4a188f6931f26444c752cf824a07c2966c3b307e94b2e24481af23e94a76245929ca593139c29652c78c9211640ef81fc923f247c4c689089243260c49052c58b6606fc961c91f131a) (ReplayFast.packedGroup 6 0x19049ec85b3123a24949248889259e07ea633c92d10fd26963d493f4934706043208225134627444e98bbf179206743f294a328322f1a4d1c5ef03021904116819913461ee46348c8318e226943f28c6700fe4d2c9ec4c8383320604320840528864b1443a877324924c14a268f8518f131a60c0864129962a64a6792c4934b181463449a3833217bc0c0864113462694637920d190601fc9ec81bd0ee621d49829249289a31da4d2c19903ae17bc0c086410c0e321496e8f8508a61dcc0fe92bd0b65268e11689a3134a2a5c54c94a38c0e528a634d20d0cb2319c2be858b00fe535c6344c85a41a1964642857d0b1601fc64694d789c650eaa6ac0dd29a71334482800aa9a3012c07b54cf8ee63e12a66c0d1005125ce0688972a9972a2c2028a96a99311f425b54c78d522002a62c78b035e1eac24183f90f9e1f4430586d1100212dc35482bf0dfd530e1cd84b6a98311f440084b707f21aa41cd931ca97f121c96e5349890607949a483b3087210f40689224a97b1c7c17754bba846158aa5cc879037949ee49e927b127d52de3768879127606f49ce8501294d52d603f8c80a6f310349bc54b381960bbaa58c81d193552be4688874a95b01949e554ab88a612daa54c081027d529e31e8654a94b492449d897ca9471f943d38813270a1f543fe87870efe1b2ca4b54a18d961aac348549f88ea03ec10052cd8ba2173c23e92cca93b11bc0ff536583ca4d929cac7fd0d624b6c9ca8816a937492464754998d62525e3898690a92b49bc21c549387661fc421e544b81fa512c2b054918df21f52a1ec0fd03f5323e0ef943c960f2c1c58285f5191d2c1e2f785e9160d523e48288a0a91b1d5c3aa86909233204c40a874308a624642b1548b83ae47c2a44c1d703f913c627885e49233246444a81fea89f513c0fd54878a6a1c92a42c0c701ed520e3f8881aa903069c0e8547f89ce15caa3ed1fd28f74eac3fc547983ae07caa3bc7a50ee151d62f181cca8e71adc26f547181fa07faa37c4df0d66153aa36c06b050d51aea1887fea8d31fac3ff546791161952a32c0a50395518e3f294618f4e204aa2fc0a503a10f061e08770a8bb1bdc348545b8156486aa2cc5e303a1515e48b8940a8ab068c0e85451a8a216caa29d39d28a31bb449e8654a89f170c2af544d88d6077c9ef544b8c4607eaa24c0650599511e3f587fca6134c24969544580ea04e2a21c19d080a4ca2a20c48f042550fe31a87fea87b11cc9da543b833203f40de943990f22452a1bc6ed0b6550d627180fd286a24529ecd3d90b6550d6485850aa867242c284540b8bf21dcc2de84c70a1a502c28454318c6a1542a17c2790f6a1b72a16c7b3091e206a9b0d361037550ae03080ae9ecf066407e8f66a8531234a13c7f11029509640a881308a61d0c10085612847245c4485421a75618ea9b9c77326e5507e94b852aa83b152c02684dea837152c063804d01ed5066202934b2589505e02480f6a82b14d434854138f5e0edc3b845c78b8e243428554118e5a503e49c8950a81b079410c4915911e24547b3540b8b861f140e054098c024d4c3c4817d25e606f426385c30a11501e29b854ca80b067420281c0a80714d431d41ab836206aaa00c19903ae07ea9ffd2ad03f5265e2e281bc925f24bc4cb53fd8bfa4c9a9fdc17504214fe60d48028a7ef1b7c3e9527b8dda242c43c85b3037a1dcc2e1927aa7eb1bdc9f9d3ab0ff54fc62998572a4d747bc9358392a7df188c2af53ed835205ea48fc91f0a114fae36b8286a7d31c743ae53e78f2e4bca9f2c72710014f8e3f28816926320dc49845bb8bfa16ea9eec6050cb14f6696181bca7a317f432c53618f8616ca9aec45325154c463f28812a5c30f1415d83f6a5a718fc9ee52af87660fc294bc5df0fa94a162998574a4f74f64285524f8c161be429585df0fa548c63038658a42b4eac40952058df214a2900c83110a13e4e02180470b71019e03385e49ed7136c97941ab835600a27b3c64527a1062630181889ec71a7c927443b897e10ea58cc649255d264632092e084eb08fc13a498d854e3daa439c24110e5262e32892009313190c90a4987873248124c1c7a126c11dbe2fa92d2868b0d143b745398c9a14e24c0c38126b925f6321931084a71a9c12940b78ca202da3b6c2470ed925ee124928492e7092494b496f8d2a10824b6c3251f2525ae124876c92cf08fc7b1482f849220ba4aec4091631256614a92308ce3090c338494b853a3d9a4a1c24924f507fe32481fe84db08fc13643af84860eba1d6c24307590ec612183b08757090c1d54271847e09c2137c23f04dd0b8612082e085bb090416e42e384820b8a16fc24105bd0b9612082e4899b12fc26644cf897e133a128c23d04a1095e11e82568abf19142af45b38b3a16ca2d7c59d0b5d080e324820283f719240fd42018c920802406c6471019158e32285628abb19142ae45618c8a158212ac23d04a9093e11e824e925f250c49748879286221a418c97d1061211e4be88468fc7262c3f14947931625ca47ec98b11f921b64c5886c9133262c44c493993162572432c96f10c922be4b788ae90d3260c4344173930605ca49bc983130124ae4c6892a9177263445d492d932224b246fc99111bd22f64c888bc91df23bc4b6493591de2562482c8ef1209217649c885c9093)))) (q (q (ReplayFast.packedGroup 6 0x10e4aab87b10f5a175496e864f09361fec3cb89f72a964a3c37d839b09721d7447185332422087431d93cf819e045a4fbc9f513ee47ea8bec7e50ff9448ea9d8265222345ec89282ff239d429e124871f2aa20bc27fec7e51ffa1ff2808d0a7222245f41829010a2230c1c18e8fdca14f47448b6830920053ff625b955725b61f9440b87131ffa44441cd90a6a2233ff41d387e5102e555c25b87132aca10e496d87b10f5a1754327849b0eba0e7c25c91692a5614cc3fd863b0f2e238c10e81eb0042008ca4650a7aaba302c14d829122213ff63f28817074e555c25b87132aca429c21c86df25b61ec42e7875d1ffa0e6caae911721ee0c1420e8fc902b2057c9e78f3d2246141467e4ffda5b61ec43f28817096e1c4c3ae83a72aae559485384390f5a17542e793370c9e0e7c25c91692a5614cc31d953f2ace3ff4a46821d004607aa7fec64f25b61ec43f28817096e1c4c3ae9557074e0e7c8b485330baa18eca3684b92aca429c3d693370462559c0f1948d01ee3ff41ed8a18aacf091450a83db222145a612f8795079d3ff68b491af060a3ff2ab2d51f2a59558e0f5863aaac3071c056555f8036007499850a7849a1f9440b84b70e261b7c1339557074e4b6c853839f079a0f3c25c82d10f2a1e5c0e380432a56064a853d0a722da0c04801815b21a1429e18b82ff1fba056c853555d8d6a51b4132555b808a556635a8264aaaf1f94a814003800644928f6c41d084a4502001d1cf23da1a9c00155558ada1d72001c41d089a555447488e524ae4a0c12b800305c555563378665083a11344749257119e095c00283b0aaa70e5425b47298d2a1ca2aa8c023266151462f49450aa9f1f1c7fd554d8f8e459aaa5d54b084a10648b9554ba39e10748bd55498caa551e0a0954590ce2512aa1c21d042552c62f494b0aa8312eca758221019a07ac546553f8b161962a9ec22b264d54ee35586fcaa733eac17f8fa6aa6f0c6c87a55358fca205c21e843903d252f24d1c9a311192ade5c880e1156d54cea3381faa427484c0fa5531853a438a9b6c1f526da04f2a97c269212d54b638f82ecaa531c4c54680f703d654a410b552b804a009c998552982221d72a36c013002a4cc20fbc6d728d907be0f7861703ed549e36687b6aa4315843f6c6130ca906b640b88190f621fb20d4c5e1035206b4a908574aa4b121c0845523822a5486089802890370a1c3d886d710350f8e11f824307c5547e21c843d03d20bba30dc891122e223c32480fd09c621a430d855eaa3b17ec0df551b83ca08c2a8cc8c10721541629d8028a43f0d1c1aa90b0821354140844215a7561ff2084c1092a0a085c10a81ad243d545e04f809300515456063811aa6134c2499452bf8fe24afaa89c6e72a2324d4450550f844211fc25d550d8c6a152aa85c1e5042954262e885e10a55541e3d888598f5a47f22abc93f25a501760ce879d0c7a16742fa86430302510c0eb92eb10ea21dc43c84752492249c44086ed127e07ec0f8939d294e155c02e80bb007204a427a8105099a23f442c410f89de043c2ba550583c206a4109548fa91e13329f6c1e127d947ee38991faaa071d043fe54d581be5352a80c69b24d553fe373808929fb21244ab54fb903a2d12a6ec19d29b94fe60d693f8a5d706042f781d725d54b5699385cf0ba24b52a7cc48710294cce32293328b8f191427185c692ff17b44bf85b2a73319040ce9398a9ef075c9da54f58bf601fca0254bba976080a975c19f25d64f7aa79c4e3287553c692b8850a2c711a416c9162a9d753aca7994f122a60c5c7ea54f385ee0c341858fdaa9e30bfc1808feaa9d753ac8808fc1060a43baa75d4eb1f7e0c4487a54ef85ee0c3c1859174a9db0bfc1819194a9d70bec17c8fc6a2bf46647fb830522bd3286a758ca108f611c45ec4ca1979611cc65054eba9d211b423c8bcca9d311d4234847717d514762f9851ca9cf066497593b4a87701fca1d451d8bda17ec59b450f8a3a143c2f254c78d9e1b342f24d398c7a16ca59dcb3b0bea34e244dd3ab0d571aaca63445184a2226c22854e58ca2193c24c4aaf8f361e7455754e3833a06faa70c79b0f3a33baa6fc00f05dd53760cc8bdea9b7030c1a382dc865b0cb40e154d9872a0d02a6bc38b299714bc46148e39922238c58449a3910207d2471cc7b11c6268c5b954c18332323c44787c310f24ca2a5fd2ef037952de23c847b18a9268e2f78181044a08b454a8bc5033231a43b9930518ea268c647888f10f206f403f8b07a41a32024d1cc9d266e268a471cb071611221e44388e2a963222ca535419881a01f40dd53f5903a2f1a93dc405177d2c1e9fa8b73160e31ec64b94b1192e49ec63694c5192e49ec63681810c8208c45e2878b03321eac3e787d10ba2182c64094c118ea323c446888f249252da93dd4b103021904a0c948b178a088454a927b19021e2c4fe89fb0f9e1bd437793f2a83306740c08641111a223c92486ed10f224ec9ce85b3265206f432a8773080214043e78c0b0df232029facb73160e31ec0c08641193a4cdc3f28c6d033a4fd4a0c8c9aa7eb4b74a5f8f8509662f143b993f4a4f701fc4be858524f5528e3688286a7eb075c0c086410b66247492493d5a7aa12da9cac91b28994b3e3f28481272a4c12642c00f015d320e303938a98d306640eb85ef0302) (q (ReplayFast.packedGroup 6 0x2da65b1882116d156363278651195a2f3c2398cbeab17193c3288494ab130164ab24bf588de11c45fa55878dae0a0aac2c64d0ca2053408e55838c9619440b08234ab030f741374beb8c9e1944232846308ae2faaabfc05904e555f62568ed0aae719343289572aaf719343288061024155e6290859aaaef1c3c17055138d361afca898250aaeb016c1b39564aa37193c328951b092d55ce0a1811caae30194014556f88d632daab6c64f0ca255ae6078c1b08e62ebaab4c64d0c9e1d7aab3c147023955963638270aa37546c24a55558c9a193c3288bd7198a03f455255518e1e3f0a650c64f0ca23282657c15705a92a6e3268651179a32bc07e8a9aaa971ce4348486f8cc619ac43755498c9a193c38f86d70ec5551e0ab82caaa8303443b0553783ae18fc0f855358c561feaa98c1cf046554ae49d9528aa3718b4315951aaa5317a4a53551b87661102a65c3c70ffd51b631587fca4f324d4456525d80c204628d6c3cb0ffd46ae1a38fc39f860e228cfc6d72519459601b824ea2c7193432880d100d604827c3cf871d8a3a341518e2ea24b183c3ea4f879f0e3a7c1538e2a9f0f0a7c1568e3c9e7b3cf415382a51f0d2f06238847b17813cf689282b11e7944ee305860f0165444601891eea21b01c40358574a1e31c641938f1c9f231a847c890a69ffb02f47fe50e58e261b5caaa50a7806e47ba7fec70f06920e347e1d4cb05c13cfe02d86c1069a0e3492e8270948b198c335872c943b24144254a07817a0d0c1704a058c1208a498649f589c615fc2af49f38c021e2497949f18e8615ea4f7c51b0d5a011c26f49e782ea033c01449e38b7e170c32a888b03f9275e3ce86e10f9127367f59101063646524d7c2ed05e6032c1a049a98ed249e225dc15702c61532001c7e500061ff221bca191376101425d423b8476444c87582991e7d08ee11d828d054a3d2a11dcf73051e44fa001c7e50c9e08ec50e84c525b6175431d867b102e1d0400190a7086e54d225dca43143226ec9cc89c880071d043f2823b143a4b6c3fd80150cf6000c2f185cf266e126c25d8265078e4cac1e58439097212dc16181cf11c628a450c9163141512ee3a0823b143a005401184bb097203dc0ad84b689771f94327823b143a131496d85d50c761fec2608689004e000c3d887ad0bc6173c40b92dd266e15342be84bb1f8653ac1e1837309724cac1e481671352162c3ae49a983ca0754a8d81cf00ea26a44eb89af148a273431e85e901c255224ebc5f3148627244d694a701c2551a4d4ca1113ae27144d480e102822184924936f140d12ee11d89fd143908ee00187e504960914124823b0976278c4f349eb8a8619624f1c5490ff912ee1248245140a4b6c3d892dd072a54ec4f1423b84920914123867d00064b6c3d885df0b9e4b7411d89ef07320cdc25d815702ba149c37d82cf22763cdc4f549ef93f609241258439048a0094009802100064b6c3d885d50bc61f9440b864f1f861ff4aa0815b2a5108ee96d87b125ba27bca9d89ef0492092c122823b0cfa000c96d87b125ba0a247fe89e51f8627c488691ab007e1a9c129889f1206133427986fa93e30924125843913ea4cdc4f9846913e127be4f189ef1ffb09241228395140b1d0419c49ef84920914125800313ca279e7e189fa93cb004c01080f693c7000c89d8249049610e4122824713c64444878910b221a43941ab8ffd1409278e124824b08724cdc4f289e713c64b744f7824b00061f1c8cf49e388d2278a888d13b048e092c1489110a27709241258439048e44ec8d291ad22ca106c1ab8a049e871acc35b88009e6f3cdc1518297055e3cca79bcf3705520a447a14f37aa623cda8b0d16122e6447417b9192a2c3458417c830b21f5458688382ff22b53f5e2ba875c9f873f0ca369161062e3f5aa36c2ff06023fe27e1d0f122160c147e153cf82ce12e27e5cfcb22360c0480353af85ea0e7a7e5c30505fe3f2a8fdd1711fc20c5c87c51ed87aa44de0bb83c2a25f44bc89b8fdb06063f1a89bc3092a6d44be805911f060245d2891d123060a0c5c87e51239fca0bfc7e75111854e44da7fed10d083643c250ec7e5102e4ebc96d93310fca206e3ca87fa8007555c3f2881722fa1c4c1d3956500050f7e3b9939a80070e9c21c800314520e9c3f2881725b645f41ef95570e26557440d83ce9437051c0af857490370e9c21c87e5102e4b6c8be871300061e54512933087bf000c3f2881722fa1c4caab83a725b61ec43d691692aca10e43ae8a29144a5232001c7e5102e45f438980032aae4b6c99b84171436557c853881b07bd286e8be83a70f2a1ad41e74a0f801e007c0c94a0d801a00640c943dfa3da44bc20c912c80071f943fe92db0f6217543f2881725ba193c38980030d561bec947955f097212dc1cd875d0a6648448bd863a80071f9440b871300060f7caab83a725b61ec43d692dd266e559421c8a0d084a1064aa591670f8e286c50e91fa941b283450791fa93ef0a4414b9100800712dc7fe917d00061f9440b87132aae0e9c96d87b10baa4b7499b864f2aca27dca36955f22460e6c25c875d0a6618ec88886fb242245ee10293cea2230e9c21c954b23820f6c66d49f78d561ad488840038fca205c3899557074e126c25b956513ee1aac35a86b3000645ea4fbd2db0fca205c389955f074e) (ReplayFast.packedGroup 6 0x54c24b6c2eb05da003c75f432d8c9e194419684b3092a5694acc832d09665694328864f092e56c45db8c7b049249bc1e7959d02b6369438c82ef00460e7435882792b8d0cb6a36832d24de56c44b68bb712d61c641778017019609fc23e95e08c53326475d432dab6225b41cf832d184e56c431586290bba172ca72946d12d61c6421882ef079a0f3c007959b0d62074499c818f02ca57ba6d2cec51b36363418c8da4a9cb51b44c3c2490d6a1c644c34c278c9e194424a95a52b312fae32686512acd0cb6065832d28d925b6ad8864d0bb2176c327896d056e0b143af86dd17d65394a3682490e320bbc01193050f0a47f25f5c96d184e56c4315847d12d61ff24b6c64f0ca2579c5f5839b12da19341cd86290c9657ac21883cd079e579402195e9031e02ac2cd95ed0d6257be26f854cabdb192c326859b0c52153aaf4c0432b6218ac3fe959b8e32566c17755e5879a1934328811d2b6218ac2ee85cb03a23624af295e8abd756c44b5946cabd33b14ad88d511b5a049454a55e7857a579c1f4843129c9579e2ee85cb03a256c431583cd28da579638c82ef001e566e00f932b032525b6124896d0862566c1e655e3ab622edcaf0cdf518f5566e024922a976f2edcacd55d781960cb273fce7f1cde0c0c76f4e7f85fe0c6473f47258e4a1a424a5c23f129557561d98496a95b0564a5655cb80ca02b2acfc67f05dd5646a8886e4ab170bdc71955839dbe3a541878e32aab31ad43ff4bb7ab22126c5db815b2b39458e02595589d7f19dc1324e5382b608d2717c0cb05d536f63578d59809609926aac2a5051a356264ccd97062e38ba613c64f0ca249bc5f54bb7976e32646de8c992b36309c24d95d70c5a18ac3278651187a567c6aa953099333afcacd4c27976e394c6138dad1c22382464c84af1c01326624d95b10bb6193c2ee86512b16125c1d983f71f1a326274bc2cb1815309e7298bb709363afc6de959f2a623a5c316862b0c9e19446138d55878a562c220916317d72fac24b4c27ab3e56c46aa8c0b184e546a6decdc31b8e12a46de4ebf893656745db81511b8612ac6e34e53976e572caea864b0ca2126c11a8151094a370a6facd891bea0c5c7064d9382a204726b3c6d1050130f661e8d931b360c2c6c64c3d987a38ac1888e32987b0c3418b8e94976f5644acd849b2b06566c24d8ebf1ca6359c315959d2a62059c5db8c1b87921fea5dbc49b0c9a18b4315864f0c961944ac583cf0882125cacc95e1183620845db8c3d02023052af0c2490c5618a413c87fd0f0a1e5438c869109821532729c62d0c5656740b09531078a562c220926f2b31359e24d862b2b2256740b095312b5e56443158d792bc238bc6b3828f0ffa1fec729878b244557862558d6b054a38caaefc1df276957763258651046a029411955db8d5e576aa98c64b0bba19442e59530abb70b1cae7c04504c93b16ae7831b062e3b7a6bccd791d8a38baaecc3e9079d575e74b95d5894e129474655d3913e21240424ebfaba63b442558ebeaba712842528eba9d8b359c1548ec4aba3212444f55cf9c660c747204ffd85f63ff264cce170bb6193c32585cb1c121f543e38c98ab9b0b241d255cb894a38226b0c55915951f5e01a87d69aab572c6aa8e2b054a35826aac2ab053e3552ae5ce8d1c5e0a846b355c98a4202c2ae3c7850d21567e0a5959cab23567cac855c588024baaae1c6d1050957060328284ab7f1c241704bf597562e9440e8ba897d7176c2ee83f907ee5694a8d4bd78c9e19445eb8beb17ea32daadcc6d70501392642a88ec9b9f12cc6fe4d7f85123b2c15382a51de656d46bf4d4b8512370c6d882a7054a373cada8d4a9b6b36d41b3835b1b7136d66da83611c9156de2ed85dd07f1563674a95b72b723aeaab7c06b04fd32fe0a584bc97d732fc5ebcbeb17ad32fe3278651196e2f8c23d8cfa996f193c3288cbf2b1a38f465b52d98c9a19445508bd301fa330a65cccb901fa2a7265bccb7179e11845e54cb788ce11e46514bd78c9e19445eb8cb708ce2f325ebc64f0ca2116422d8bd69957193c3288ca117ae55bc65552038ab2480a71ec62d0c564b626bccd7905620a9471e4d799af20a9c6aa5595806a07b4aca4e4d8da2565a711cf871c4656fc746828d054a3932711cf87051238ac71782930556388cada8d54ab7f0a24145829f0542394cada8d669c9b0a247c38e4d2b6a3582adec065050556ee032827eab730a4c72b55b785123a5475d82ab055a35ac76d95b580ca56ce3688282aa6b0f2ca9a55b18c56540aad7c3cb0ff531060938392983719343278651177631040808c1a987f19343278c51182e1d2461f55ad824e039292ed16301a255ec1654c2781a249721a8c35122c93036092805701092ec63288c2717622ebc23c8c0c984f193c3288bbb183611d46134bb188f611dc5d8556d8c9e55b4ad6847b08de30c2ad6c64f0ca22eec2388bb29ba7374c6dc83691d05374e1af835d1ba556ae1e387faab530f6c5ac525d8c9a19448b182cb02964972ad3cd732ae95696327865108621252ad1c6a52afb1da43bc4e97aafa3a5aad0c89f10aa0392acfc4ab095a3a32acec64b0ca208d2acdce0d09563822accc62d0c56176c32785dd0ca210f41fb8496ab2f0a0c00e8690ab2b2154071559384fa0fdaac8cebb095e3a52ac7c3c707ed))) (q (ReplayFast.packedGroup 6 0x3cdc646895921d60a847a54d519f9647ea6a5c39909793526a4d891c9a2f0934897831922453316219863a996f26bc19c4c578f66315a655c7eb0c7532862399470993f130426180a7192b18342934c8d9e6e3d94883828f2269322e31e92132a51287e50f8c878c1e4e2a63fc2c526e131f61628dbc98f307744c84c5b8c1e168c26187ab18af069c2f24c27890e000a5ebd4b103f92f260d783f8978709641ca82d4977b182ca484b7791f24eca5b8c33110012a6e0018481090e1f943278a93898a168c01380232ac52a46205951c951f0fc413b82791162488421e462584b20f3a29dc10b0a7615d2214c5b509bd109e2148625084d2a2e378945c932317bc4c84a898d961c6c3484a778c121972445c88b18b603ec548488b820203f454445dd81a252f22edc3b7065a12dc54d95b10bb6193c32586510b9617745e48bc327124fd22eec4530bba56c454d85db0c9e192c2e58b7116ee20749c48b748bbb19442ee8123065a0edc25e864b0462075cad88a9b0bb6172c9c49381192e193453b881d1916324c2c180fd0bd2222a53bc64d0c9e323464f8c950b0603f42f9888b9116529a2eecbb72b622a6c2ee8c27076e0cb425e45ddab622f5c54d8c0b076e192c2ee8a93044e36922eed5b115360edc2ed864f0bba172c53b81d1044e2a6440e9389152d29dead88bd71536302c1db832d0c9a193c32880750156029462b8a8f15322a4453b84e30be212f40e38a69079a18fc0eb8655127624fc924890b23e2142c54586df059a0fa45de8a89020207fa62bc64d0c96315c63c8c870b0231fa63cc5830b0a31f262bc64d0c962a4c548857f151d222e44581fe984f18ac99588e295370cb461e8a9b2bae2f865f08c271cde0c2c7134c2785f2562a5f0ce951c560bfc7324bd7865a388a54dd58315360c2c18c8ea2953738ac1898e40876f0cb4ad88bb718f60edc61e8a9b1d2a38ac17f83191cca575c7514a9b865a56c45db8c7b076e30f454d8e3305f20c4c71395d71c812a6e19695b1176e31ec1db8c3d06160bdcac195d71cdd0ede1db8a9b2a6a5774a984a9bab622edc63d832d1c02383454d82f9062637f4aeb8e1a876f56c45db8c7b065a0edc132804b009e0114a988a9b9c0238341888d88876f18ac35a86b90ffd0d461808d9a865b56c4326862d0c56193c196835108a62ef421f8bd717c256dc61383b707360adc3af8dd315364b646e382ff1b612a6e326864f0ebe374c96c8db8876f56c41a8862d0c560cb4229843f17ae2f84adb8c27048e176c2ee83f5076e2ef4ab68c571a962a6c7358e27054a39fc1538d5d1cf64a543548e4c953718b43158453087e55b41ae8c7900ca0a0c3688ca105fe106c1828a9b02b23632650cebb1db60a9c7194c7998f20bfc6b582a51d7531e6719841b1965315e1a8862d0c560cb4229843f2ada56c45f095b70bb617741fa8bbd0bb20f1c62b955904c9315e025804518ae31e465082b11d760c146cb4ca19a920c146b54c799b420c1476d4c579aba39ec1588e6a984f19343289585023a0e6cab68c1b251a3e3433a82651af12f863278651194232ac5f094e908de337a60dc64d0ca22fae006800f02410d461968c5706a20cb460d951b0966309c5f58dac98e30b241cf4c27984e36241828e0c984f56c432686511b5a3824ac2811d1aa20e6c60582b10532385c7c68df8983719343288dcb023a0544708435186a20cb4ad88c1b2ad2309c1b08c579ce6373ca8d4c279d063b8c1ac830505fe0c1c7308da71c8a3bdc15b9162983718ac327864b0ff61e2c5dfccd31763332c314c81d19a10d4619695b118be03e432685db0c9e172cab4835106c236d473586290faa39ec3e38c8b0e92327a314c6d1057e17641418c0b1c4e01941528d5c86a33a0c1ac8e6106a2176415f8e451afe302a2ecc6d1056e1abc132800d05050d46765864d0bb619442e58ef30faa1f1c6458101178d0cb65db95b10c560cb4a3690f10e3255a4176951f05de105c71e83bb002e003c01180cb0bb218a471b8ed11b963bac6ce831718be0d9c72c827f05120d42314d5b128da55a438c82ed065a18aca8f83bb05de003c01185d9019643c45de8bbf0c5236c418b8d828c5351b4ab495b10e320bbc06582ed065a18aca8f83bb001e008c2ec8bbd177e2ec41b486289763369c18b8e448c530cb45de95b128da55a438c82ed0c56547c1dd82ef001e008c2ec80cb002e38f460d864d0c9e2024aaa8cc5298615646fa8bb104fe05840b386291aaa38e22ecc6b50bb22f061628264977f55a48788dc71dc62efc404864d0c9e555466285591c1a059c76b4bbf86d20d8c77195491cad2ef6ad8864f0ca22efc5de8c63296e11cc71e8c56977f56c43278651184e2f245df8e3d1781309ead8864f08f611bc23a8c791c7a31c25f0c64f0ca232aca748ca117c12efe327865117922ef423b8bbe98370cb4ad88c1b184e49445f58bb71c2238746d68369196d32663a48d168bb31c6412485d90bb649bc35a86dd0d21309e60d832d0c5618b4613843d193255a4ad8871905de008c1dd82490bb2176c1ce95e30d6a0b14348926f0db936962ee85cb28bd3266ad88bb718f618aca658da4984f56c45db8c2718f5306ead88bb718f60cb4ace815b1836309e5eb82ed1b3a3b4438c831d1dcd306eace8161065a18b4315843d1836) (q (ReplayFast.packedGroup 6 0x3442b26c58d02d5592603e9648ac971eac1e787cf0fa21abc2e8860b07ee4b8498e564988020702b23c01d0046130c08b8574ac8b244492480fd27df08040ff85c327dd590e0cc8200aa1302aca84559b81f6566aa84c60d2a12073a66bc46f19ad59060e382d2ac7758ec688563f824a4022b1ec5510aa614cc2cd563b8b0a2b0277bc24b1ded58e62998576a87f1d043ff45b58aa6153c2da943eac6f102c58b56358c7a16baaf1c5332bc615eab19c38518d958c62c18ce6ac5f01d40e753458c9a4d12b16c5470a8215cab15c8fd12a1512e07e944b0b86158aa4ec1df29395486299858928fd4efe2998757263d245e03f813e8fdb01d49df455f9122492448b893b0fda157aa2bc46f2c55185e0ff836f117e22422b0c813102a1d0c229952103fe185c311865528ae158298fc69124424c7a40cc7b3090a2062a27c0fd289d58ae1bc82d906dd54864489249122e24eca90549d81f6527267ac44719e94c6e2eb81a5263558a627685e483a7074c1015627a98e1bf2a2cc5cf28b158962238c7aac4706042d955ff8e8203ccaff56218f2e51a2b0fc57f1a29587618190a4ac371a841285619a572558c8ff87f888530144214561796260ddc584561585a64b8416548ad91de22b24b4c93912d1584e8fe87fe82f7061c0bd56118f32179266fc46719bd583e1858e60ac1b19742e792daac170a54ac444a3893a128c85b52c7a4924b1ab04c0f92421581e6cd90d0ac0b1e5c3ff5603821e22c2142c06b05094d3e0cf8475269d4e0e0cf847526de09a49c156018092064aaffc259072e0d02942c58d250957f669386e1189157ee67e857f19fd48260cc920903f557e62ca84d30a9957de9e1842cabeb018401455f3911a224447088bf084e0dac1d3826707ed4e5e9cb81f4abe300c412a417b83ce05eaa37d46f0a99184e30981f4abdf028c0c681ca8ce719cc4b855ed874e10aaac2d58503fd57ae1bf813e9daf14cc2c6854e9303260476b8a8495b72b6c12c8ad8abd303840fa55e780d6045aaf2d23514c1578e2e9863aabc3134c2ff8953012a149aaeec0a70a51575620594e68cc3182433044db89b6360aa19d433127d573622f8cdaa6f34de41f053d38f6a4f4a610c40907fe3082a41c7b30916520aae3c7e509222052adbc1a728b52c4607d8b10ab4b1e54ae34b1181fa2c42acec1011231566e1bf813cab3317544095597a30e0c948b3558b8bfa4be24a9c4c312a55616925813cab071ecc409556d8b22043aab3c0a92ac71aa437d409384b20e5c049556199960ddc64b555599960dec62455498882575421f4ca588c6117c6524837906e22aaaa1c2d7066d54f6054852caa6b118c22c8cb0aa63020c0e0551fa5420a123dbc6830d1a1edc75f467b8cf61a0c37d551da98e1beaa8dc2cb10560b526aec68309861a242628d5caa27126425c467d8cfa1a1437e5505818e53a2a76c2c328a553a60308116a9cb0e5425e54d98e320bcaa65d2b92a75530e2908700a96f02a416954b184b20f528f6d1ed079d52b60638116a94f1ed43d791f6a93f09fc140806f2541526e06b82f2a92b1c641784093812609dc1655493848a092419b54798b9e17441fb547585aa0b2c36891fea8e30964a6c546d8ace18ea96ac5d10b9e0fdc73d92d4a8bf13ac04d852aa8bb0184056506ba0d64332a29c6b9065e3562835d06b03723cc2a28c3e9078551260cc943ca8831ecc40c54058b9618ea9fac4eb0a59342e3b98e36999f333c239847b1961333e685846f199d4de61d383d0a6cb13bc2bd533b86724b663f489aea5ab09dc01452418902483a85cd0b905a9484e23795dea3f7121425b51999786096485cd449015d41de24084b69fef285450c80289f9701940584f3f8c9e1fc4920843e98732a1403f8c389e6f11f41d984b707e252541e64ef7848a0f32779c0fb03fd3bae16c842c99bf117c22c8cde9dcf003400781169daf26041c28c0a9da311640cc95df12364a8a765d1091c564572762c25905953afe26185a30bc903be5ce86e116c903a607480ef005105ee1dc817a9d773fdc2d68fa282f706840bd4ea38b92175c0e64e838b9e51d273fc1a500e539ee125824707ed370e8c791990b5a41da4e1c061008202c24dfcdc31b821792047c9c3137e00a2046c08d0002023a739c1a728bd39ae1ea83cd0ed60f0a732c2472b2d39361238e4c9cc30a8ca8949d78806275a72cc2971e7d39162fd93789c830594ae64a0785f6281a71cc0432ac138de31e94509c570bdca764b3b8a3a2cea713c19f293d387624594929b3b17eca02459f8c7e51e20b9c59f02e51ade3278d9c88531adc2144e1b857a52b270bc6cb251d38460d195429c1b03441754e018c0e4e12244c1af2881094e2449364847b08f4129476d864e1db26fec32712d537e62f4863d28a536d60d18db48b7317f42dc4df58c1254f26e9c22525a913662ff84d89b9f1fac9954dcb87764c026dcc5790aee13bca824a8f8766097c12e8a8e9b6b0874987455d8afe138c2ae4db18f664cea6d6c1e50ca232aa6d3c1e50421369610d81a303a24b440484d9d8b46130c30787a70bc9366e85c849d093e42d26cbc81d14b936363c588009b130e6c25e4d838bfa4bca6bcc4c50d12130c34185911af135fe3d391249af31d6c2b94d5d8eb615ea6aac2c304c9323631c87fc92b3) (ReplayFast.packedGroup 6 0x1abcb1341a593ce0694b3f45118bca14440e843f18496091c1f856658d325992b82c1e50fe2123421f57038cda09cab58c6c70e1e0d6cb584967a4fe4a0c926866b12cd5c068b9914706b2415ab7fc27124f21b92b7ec1d701fa4822b7dc48d25b95be6269854aadef495438c923b05e15bd63cb93d11b06150c40056f3824a06f2b78d2f70b355bbe22f845919b9080e30d820297b333441bf8ad29303260463d8c3507062b02069c0d302352f363708ac6979757345e68bd908ae2f2a5e6c45508ba2f32af8c9051096021a931d26301cd315e3278c5680cf069403355cd88b25732656c6a52be1328e6568bcf08d6328a98dc1a1263551b6106946c8fdb05f43f656ed8c0e4fde2cb8658a7b3138c32285f90b3a060432093d9037a1dcc43a887b124e24343cc93f7272124a62ce93b3111224a2b75d29d2ce254b440952398dfe1bf43d59238add3056c0a382109c575ba4a778e2b22a55ba6880911f05fa43d2b73c60128654fee0d181d11b4a05349fd56e580220f0a8f4c7c723d15b8e39a8a8aadc30a9414c90e8adbf4514146911aadbb1d046c654cb8fca532a8f4c7c323d152ee16286fea8ef138c2c080fd29754b1e2e092c710fd1e0610f866087771e041dd94769b27082c6c9495591b62552267c02f0d2e140c2d684cf2c561ba26b9c0312afe35cc8f756db8d420c6c85356d9869e1d3ab6bc1a3043e369a2e3c4e30bf6171c49487c708464cb2b6ac48100055b4e3ce9382a787484c9e196caada3181cb67cd8d0f16366ca1956cd844a48bab65c1dd088e3baab64ca8b0599500ea018690ac0f01c414154338ff61f3c3e886cd2755433e0d28099243106fe0ce8405037d433639a87fca193175c2e481cea18317c4271857f286619526cdc78f0d521f3a07ac0ed01ea00a2251d6071b36128c86250b58716231445395749c13431470490b505f20c4c18890c09c133824844831905fe0c5c860d0cd2146575c7d84e099c1243047d8830503da0c748519063219a25ac1e59304a183012cb648265056e0e6c84b94852456407c1ac90a29c13382470390c120c607b47d8804b2d92099415b82c3058a0e6c84b8f27219648ac07b894b21460324452830711fa43348648a8d0fee433a860c04f0796433cb648265078a0adc16182c52182425c79390cb0ed2252c34b88a5128e1f043bc56c98cee1ad48668307063a428ca598fb0ac4b1114b1250c98a92210486456c78da24a32392c5a30b4a18bc31887248ef71a8c3bd56c58d5a137ab61c50109991dee2d688cb0ef61df2b60c3d70ce1143e2878700ad3b5a6cb4e55a7834e18349e94255ab4e0952b5fc0f701920842b5ec017001e02c2897d0b705164262891d12f22460c741838fbead770564020922a830b05bc0c256b98ed20ebab5bc10510ba22dab5ac69b04a95a161ed9684ad670a3412a56b184e2001c17056af8c720862b56c4671631538e1fe94e2840304040cf82008b3316649ee532d8bf24cb2b55c60d12a600a404c8526ad530184a8a56a7834607446d296a5829e078410856a387664abc1fa86d925195a860b7818289d313a4295569f95420e1c65d569d9a3e35044108d44ad375a64690881d1a395a6640f88231a855a5e0ba81eaad2b091412382caad271d7440953ff83ae4ffca9b569181a20bcaa99c1d70be618fca99568f844e352ab46cc4f2d17312440e8c50ad13088c91b50bb85aa0b3403282869f8f42ec7e35687891a0794a13920f0bc6177410c5685a4fe199cabf866d075d5a0e34c8503011a2874266568185ba1a4c137567f83a20734030804313cd3bd676187c31de959a634a86c10a0a1b9a7e0c6992cd2252a4e6c9cd1f8153060f287f125fa177421f450b8bf2170c0db850aa64b180c9924d498bde1904a608d492c4556061499580acfb1c841784ca18b063282b3dc483097113be2b9857709de045ab3cc0170505038e01a81ed01c559de05d80e4aceb016c1a682709f9f43fc889829721cd3f1e8439089055a423a4e6cfc7139a0c2c186900a939b3f1c7fa831713993f1e18c831b061e3faa7e0cfcf1f8e3f0418e89cc9f8f0c4c7e34fcfa2123f3c188911ea17742ec151829f219542ee85d82a7216913c695084f0ace71e841f256718e420bb2b37c1a3043a4862a27c9112492513ab36c7e50ff1245e2c28916a69f1e74201934eacd71fc44095669914a23f42665667805a1a54b32c503099958ee091963b1a39598e3c49304a6a34d440f08da48e471c8c17756358302539aa54c1811631512e48892492895515e1c394a88037006c01081169ed703eca2b478d8f1a18047b549d78bee275a69cc5e91a71526e2f4963487831ebc1e049c38286270a419c7232935113e1f48431089e20cc1794a8f848a2a3a02ec40500b9186e2c0861aa7b317bc9ec4f6384823d8a21dc033087532862c28d228abf11cc0ef80fd0b0632844f1855eacc31e2497b565f8c021e2498b52978b9a4a5ab2ecac110422b529dfc64f277d54ae36b929ea84b160cb2e952a8b7f1fc4a304561902a114c07e85830ac217042df94250c4652eab2ec5832c89596e36b875c9f8f0c547e356598f521f52b2bc7eb2a05595654582d48feb1fcc3fa8a8b24421ea43e95653898a13042a8565199ce040465346738ce61de2b27c4ed0ae9260e2008982a6cb14cc9b2561fac3e))))) (q (q (q (ReplayFast.packedGroup 6 0x59bc10890cf25ae010c0f081e31fed157e3ee8b890c7e264c32a893b131e4924239855f2912339c2e284e713e22032ae6cb890c7e195499cc93b2492266405b8cf31b6a36965ee8ca7112b03ec8e345f38f224c922e0c5f10be617a46728cf12cc233a229dcb890c7e02dc679888d127a22545ee881d19e214ec555897d19ca264c2e0865493274844b18453b816e33cc5c4863f127a2074678860f112a2f7444682270b8219542be853b2672074467280a50afe339c29985770aea177c36a91250fa21e1c37f45c1971217042f4948919d211ccb318cda912b24f405b8cf3142a28640d1821d042207840f18895155606243078da4912b2e2431f8a15143225f44a98ce519e2183496b81d1219e010c014410b971218fc6708999016e33cc07c810b1556329c4a98cf10c1e22544468863127a264c4be8ce5238e2f7432881a3043a36d4b3790cf25ae336c03a80ab00861f742388c2306fa04fcb1881132a42139c7fb87430b4e584440651c788f607fa44ac895270233a244acca7016e33cc44a8453238e126440e93fba6d633c28e3c5e911c22e2431f80b719e6068c10e8db519b61f74b658c6d229e05f496b8188a29f1bb45c485b3273a1dccb8449999712075c0ee8bdd1b6a336a44acb89112a07540eb8e1117b922566538b8902162aac07c863f016e33cc25c821d17ba047423d81ff2492225449d899912fa54a440e8ce50afa33c430684e727e21d0c8a7919ba6d6336a8a7c7dd101a424e3cc938883432e2406d80e118da1d0419e410b816e33cc0858189903a33c2085c10b044e03e405b8cf3142a2864307818917ba068c08896a7039a07446538ce70ebe4fec05295bb0e92453c611919b0526471a0c4c227171218fc0c486552a5217c46748ce50f124acc99c41899712075c05b8cf312764924b8581fe8217089c05b8cf3142a28642be81a119ca15fc673853302162074678860f0a7607340e88189008602944e1946e8a77178c9c441a1844e03e405b8cf317121834053895319e24ce40e5966f219e06542f081a102fa2f749ff852d0a4e075c06d86f900a207ec0b68ff7111a0e64653853b110231b492f8ce70ebe167c18b87492125254e24e80b7816e254c6138ce092a757344a98cea8123068c10d92d12d4a0242ae6c0b72b37087c53b40b7816e33acacd97191555566e05b8ceb0c1219640918b892bf23384acd8cdb088a2f74ae680b719d6329c07d84910b1658ce08e9050ab372e245ee95f919c202dc675860903ae5c6c55586590afa595c63680e1194e492e779924b2b354db65c48c6d2c6603849b6571b816e33acb8cc22914ed57e605b85619bea33aa05bcbdd142a286405b95f90fca5b5498887432e322aac2b08ce70eaa1d5cad287faae33336c6538b89044e352c636952d088e5c5e16c90a4abf333844a9d3a712a5069618a8f7e816f2f743d38cf12bf233a405b97171556063c5c4863f034a492449d897d107e3392b8bc18f0f4e33c44118ce1044e3a0ab89c0e1028157e62ef865317ba5c4cb8b8123046a000c40895f8ae2f5c4c3d38cf11556089c05b5715814a073ab89c7a719e2177c5c4863f03ae208c67080032daa114c4088cdb2bf22aacb89888d127a07fca9480f92ca215f42bc5713971222046a58e8318da05f422381f2abf30694924893b2a5215f49f896309de7118c77955e181f6329a0d2d6d50349549625892b525d153e64108cf2a5f748bc40f8cf0a46f06f42d9807f0ee63d2467244eb8c161f5224ec81d19e5069666d949d194d02de4118ce08143135c2ca8a151432028458d94f90349028650c8a152a4a33a432084d70c6e18cc0ea8595030217bc24e8ceb25f62f740f081e303ca4fe40148cdb01425c3c3cc85c5110602dc43c860b26521ef4678449d8bde060432081d5142a286491b96890c0a08b45ee8ce103325784458809509d6149c263939d123a2494924842311124ed4994849d03e557863208cdb2b9a1114a5452fb94322854a9292fb19d1549626b86370b2a20fcafc817501d657840c552fb89ae1654a92818125f62c6aa92c5e90c7e07542ca952516360664b868ce12e26220c43c8921265206f4b11939d00ea1dcc3e184c719e2182c3e885df0a4d5c4e31f863703aa5c3cb888cdb19e22074b6a8cf2ae2318e49aa570d8bd218fc411882119e233cc96e845329ce12aca54552589ae165497dd2fb29f32814675822719c24c6e411882119e24e9c67952fb942a28640d24953904633c20d2c60d014e18e431681cb034a4ce498d816889af18dc2ca84d729f102865c4863f03ca336c0f181e10c6e18cc0ea8651142a4bec673970d0caa15f4b87887f1106263c49080a119c2208c4108cf119e6182cb3087a719d217949ce8953098e53e6078854c814318dc97d8ce703ca336c31c8a1514320884653950f19e653e4a9285cf0bbe135c0508526ae1f07c40f980db088e153c3a08c6cae1b079466d8b89127624f44c7888125e233846138ca719e6543e23887490fba20329eac3992a1e22349ea8bdd2e0f088425e550f8b5a1dcc26388812a1e2f74b839536ae1711ec653550f873218f4b84950f19b55c2644084c703ba07c4b83c0db28d54f560eb93d4acff22042cf84c7088e31b4a35c74128d5589e305852c986315b43af4bbb986211bc2388bba98632ecc23d8c3093cf) (q (ReplayFast.packedGroup 6 0x339403f87410f2e51c405a8f829327002c05b8b1b171233ac31f85f525a624f4376962319d233845c48993088a112466d8c6d0e8258824c9c0b70472002c3cb90dc8cab02dc58d8b8919d64b4c49d924915562f742abc19903ae37e2005cb89016e2c6c555877300162f740cc81d70caa155c03f8ce5132633ac31f92d3127624f4924888103f6049403b81f119d205f42ff92f893272aac05b8b1b1b4e155e555800b17ba19544cb8ce9016e2c6c0cc877317124bdc67285f91e9206f40be958b132633ac48585569e932aac0058bdd1712075c05b8b1b033221d49248df9abc207ea4cbcb8903ae02dc58d81990c8206042f781bd10ea21dc43c924911021bb449f943d00ee4e749698ce701b6131c67585330cc3162c2a646559712002c5ee81d7016e2c6c0cc8773155619543308ce9030217bc0de887510ee492444081fb025201da330caab0ee615f433093d119d519565c481d7016e2c6c0cc807f026604b467281fb111a220403b92f719d101de320818103e1002e55580b7163601dc005807500fe01f46118ce50afa19549ee8cea8cab33942be963109ce06846788535904620746708c2719e5068637c9626801701dc2be80b71636002c67485ef1712060432085350ee62aac0d08ce10caa33ac112865e8cab309c679857d0b0a58c4672853328fe329c3a1865519b6079423f87eb087e1ffc3a085dc8cab02dc58d8b8903ba5c3c3ee847110fe220c4c78879132e2032109c7a71e91068603b857d016e2c6c0058ce90bde2e240c086410a6a03e45558a1714264dd466d92f126ae220c442840b10f224844328cf1037a4e74918819703361a8c675858529aa12bc09c4077955614d40058ce900ee33ac32a81a119c21dcc10989eba60a336a109cb89016e2c6c50a8a1926ae102c2038cf11846181c3e786f72865068607c8773044a374c67987f50ba24c1466d87dd0ff6200431c821308a6329c91e89eb027604fc1b981a093d702dc58d85ef17120604320886110c6237c8a796cb18d9195603b8ceb00f32aac05b8da7163501de05b8b1b001633a42f78b89030214d407c8aab142e284ca948df9128a1a8c433807701b603846368b89016e2c6c0c08df9098e1dcca3540778276262403c807f00ee07640ed94d2801714d407c8773171202dc58d8aab0caa33ac2fa800b0cc31614330400ba5a624fc4a2890b10f2219c2d48773171202dc58d8a1714264bdc4c98ce502fa01fc09d81bb037a037c06e85c3032e066c285800b0a121a5c48284d093271dcc05b8b1b25ee4aac6728cf100fe264a0c5c115031519563b992f719ca562c0be85fd0a6a02dc58d87f519c2136c32a840b19e11fd611293268cab2aac05b8b1b00fe03e40dd887b10ca2aac65387f52bd514d63b986550a6a136c4f58cf090fb21f40dd49eb9b0617f491b8ce1103e33cc4f5966ca46f08949fe44db9b06285450c923109b6278e2a187f927561ea495347f58afa4f4229ac65519d2278c6708773155648dc6788607016e2c6c2f78b890ca2285450c86590afa493c20387d10f9e308c2ea87a50dbe1be437b8a8b19ca01fc2c5853519ce4e4448488812766336c0f287f50c75493e30386590afa2e2405b8b1b03024834672807f037621ec432858b19ce329c07f95ea98cf191c320859d03ba4ecc3ee8c66a46f195467489e319c202dc58d8b890ee62aac205930519b64d5c6d3c07f13e3483467249e38ee6089499385d10ff618e41084655955633ac4f18ce9249e2aac675856113e2336c5c480b71636060431f85f50caa24fc43c893d0dda338411c8da7032a178c9948a91080e33c491b8c22a49f158467489f119b62e2405b8b1b030237e4263863f0bea195449f88790ee611fca068195265206f403a807f00fa3394611924f1b4b1f0c67849f1971202dc58d81810c7e17d432a893d03ba2624070914f18d9278e6758aab0ac22e2405b8b1b0c7e17d432a893f10f2242c3b992f719ca01fc4c9940919e1264ea05817d037606f43e2850a92a706542e880b716364be40be81bd00fe198697b8ce48b8333cc40e966319e1078630486590f1227cc9c687cf0f521ab42a1947a831308a491740b7831202dc67985c119d6254c4c98189016e19842e08ceb043e2f740f08b891556336c2228cf303ba15f450a8a19270233a4320881f19e21e2c9c687a90f4a26649b680fd0b16339a4ccd1f71b19264e2e0933d19d5254e11492fa8cc3062405b8cf3103e4fea2e0d31b031107860c480b719e607844108cea8ac3264c2c28ce48abf183c9a8453b845219820f0c6090cb1062667085610217042c67080b719e614ec44081e10312466c3078227171218fc4cc8d4b18da111c0f9817d1d064e220f0c53b11022e2431f8999142a28640f081f50abe336c2238c6d12a633c430793891b1a1ea43d291f68abf2e242af8aaa83c7028c0e741e1955607844f88cda83c32aac0f181e10b82266405b8cf313c62f7410e821112a65c4467849e395562e240708c6d01b618fc672897d127e242c49d92490b0a194c23981ff13c604942848741098e58f24f8cb890abf18fc0f08ce5267225f20f1cb890c7e2aac0f08ce512fa24ec9248999016e33cc0d18da483c302dc67981891326170429d8b890c7e266405b8cf30c8e5984674859d2b9a336c3ee892b0a62157c5ee81a3043a) (ReplayFast.packedGroup 6 0x366cb7340dd8182336c0058b890c7e07740f9844718da0e6425b40c1812a33a4050ca19142a4b3c2e04095816e2c6c2fa8b890c7e025443b88810dda34e49ce877301422f74a9b80db2cfe27aa050c09510ee1bb469c87731102030467089eb171218fc05b8b1b0bea025443b86ed273a34e4440800b03ba07cc22380dc812b02dc58d8b890c7e002c04a8883014206540cc8bdd01823384110930f19b607740f98447022b352c63640c1971218fc97888231042336c67896fb19e5028605b8b1b1712025449f88830bea18fc0de8075014203045ee817319c22a44978811482e702dc58d8b8925a6339c2bf8ce5142a28646138cf3103a33c4305878b1b1a50cc359818a81832e2444781d72ca207ea050c0b716362e2499485f5037a025449f92d3111e167432180a119ca030427d86ed10761e643de8cf102e62f740eb81fd2e1a114c4038ce1000633ca0b9c533016e2c6c5c492d30afa002c08885750b9a4e22050c095001602849908bdc81432e2444781d72c1207ea04ac0b7163617d45c4863f0016248469c939d098e025467380a1265206f403a80c119ca139c2c785270c163692060cb890c7e02dc58d85f5273a131c0058a1514321404969858d0a6624f4087854d1102036c07880eb03e254dc01481dd17ba169c6d68cda814319345c4863f016e2c6c2fa939d098e002c50a8a1903322f74088858d0a6615dc2ba810f0a9a152c36a85d301e203ac39d93ab262618ea04acb890c7e02dc58d85f512424e742638d390ee61674321800b0182339404a80a119e605cc6708191032a17140cc8bdd04424c3c6538cdb03ba1f74497950e8323030467289211a722e2431f80b7163617d49ce84c70ee64ca40de80751b4a062e005860b0fa2177c2ca852682e753e4050c921299e34e204ac0b716362e2400586230c4214c42ca80a10a9615343a080db01e203ac636807710fe237c0b98cf30c9e1f9431d85c90ba6169c29380951fed05ce5c4930519b6329c23896ca81832e2431f80b7163617d4490939d098e34e43b9857f25a624f444080c10c4607cc0f880db28d631b422389ea818302dc58d8b890afe4b4c49e888112762444271863f0bea24849ce84cb1a721a8c2ce86430aba27d40c580c1032207640cb817303e624b498488690ed2107c405870b0f761b0c3f187a2818302ec060807683231d0c2ce8b890c7e190c0058123016e2c6c50b8a131062216c0c8819b12621d9c3ba892d19e2075ca3181030e9233ca0cdc63f0c861c2c3a2892d03ae040a0c8c5f50c861d1c3618103033221a20c5c057033606f206ed3d518d901e63d3942680172aac03c857d00164f4467585610b0a58c4672853309ce134c2ff96f90a4e15347c987412909002e674818b19e2466c03c8aab01ba33acb188533016e2c6c2f7800b171219040c085b3124a22242be81dd2e1d062e06e8ceb016e2c6c0058b89155631a429a8bdc81bb02dc58d85ef00162e2432081810b6624944448aab18d22f7403c857d24620374678865919c2207c2e793b319e650a466d41138c82588a06ec0790afa044a03cc07919c2037405b8b1b15564834672807f031633a42fe953f19ce0644678840b09b606ec0be85ba89b702dc58d8ce509c62aac03f85f901ba21ec4868509098e13463cb8d82838317e43c8935325e605f4263887c8323062c67480dd0f22136a0c5caab016e2c6c06e920d19ca01fc2fc807919c2002c5c486410302588c4928423111206ec9d9840b022b4fec66d407981ba2e2405b8b1b155601e466d81dd03160454673920d0226339403f8191044a195c5ee8199287a186ca1a96fd0f321b7c3df87d519e106465c481dd001602dc58d8aab27fa48bc6748cf10c822644b118447124631b448694e526b6308a08ac58b0227002c55580b716362e249e8865f19d208946348bdc80f303745c48aab016e2c6c005811317ba31a46748199031601e408a888f121621e40de81c102fa562c2dc883f098e33943c8850d0f8e33c20c5c0b7163617e44f8411597122aac05b85571635044e06e80df844a4c3c2e887f481bb264c00580b716362e24675863f0bea4b4c49e86ed2c4633a44a28867127e242c555811301be4bdc06e8ce502fa07b403f935325f216f40a0813b19e2173426384dd06e603e4860850d19ce1b7c37085330aea308c2a185452332405c1898c6c81bf002c05b8b1b171233ac31f85f525a624f437696230f2e33a206ec9930caa002c05b8b1b171233ac31f85f525a624f4376962319d224fc43c890b11022aac50b8a1325ee254c672807f037a06ec2e181970336142c28486df0d32131c97985bd0c020644678840d1846045407c80dd03e207540ee821908fe336a06ec0df01ba20a447d84d0822b2aac05b8b1b19ca01fc4c98b8919d64b4c4a28867027604fc0708373233231b2089c9930caa002c05b8b1b171233ac31f85f525a624f4376962319d224fc43c88811556285450c899719b611fc08a879712a6478ca0696f10226062a08ac99319d602dc58d8b8925a624f4440800b0c7e17d4376962319d2265c66d8797155602dc58d800b171233ac31f85f525a624f4376962319d220fc672807f0caa264c23f893f10f2254c2de8f8323c6503426e80af022a5bc24cbcb890c7e002c05b8b1b155607740f981f502fa036c070883f18da))) (q (ReplayFast.packedGroup 6 0x1e9c9c68b0911964a7463a84db16e5355620293989a733e143cb8c9099e718fc0eb946726dd33c61fe819d19d34ecc673d2ed265133961cd94b699c310145094cad8f2e59b2611d6872e09158e2b1932c97bb3dd47a883611e192e2689f82a322612aaeb708f46840311d41004a9189624ad48fc4a17a266410c1ac9152942b4eb42dc4a1383ae17bcb1a49f98bea27d60ce964893e30a04adc87b1262127ae1128bc4932f01f40ef920892f31904a544953a5da538a4a3cc9b161231d46488b7328864bb49d949459936325c40e8c9c925f075ca73492d8ee64e62489c6450b0201fc2e348cd8afe54a2465cb0918da13745b9489380ae140c04494fd0dd513be277811c8f7b32ec665882310423344a318cd2800b1ef40028727100d0b9606183610ab25adc17241858d820a6c02d83592dfd00160c2800505fa0c1c39382f50caa434c85b90c50d76497c3ba8289058a0adc79490d721321b0402c854521aa1414b34894f12ae49fc424827307b6430c1e2906510c706e4017808a90bf1b0414e86e724f24932082c6c70ab204143a788ef10bd212e02b80330d3e1404b61812d2be1021e0da80868ef7105c1e141858d3e001417e83070f7a1c9c40390b7030a0a2416182c5056e431479490d7213200cc28180590d82599447d8903120a49fc4ab884b2afe1ba4202808a8d87140c0198fc0830b1c9c3de88070caa012c002830705fa42dc17a8dbd28a6435c0c29065218a437417a87c50d8600f43bd4185860e0bf485b945321ba0bd402582650cea36f486b83c5218a430c0c286c389e6140c4318f28830b1da43e28307030a3ca436186eb053656f484c46c38ed21f1434f869d92a2251c3bc41858f8a1a7c01984cd119a2402002d0a30e4e1ef4842818509e61a74854869f1126232c85982f50caa42940258dbd06260994856909f0cea1f143619061078a42843b4877912e225e493f8667120649cc84a84cd000a00ccb5c8f2307ae5702361cdbd215a00f436148cb85ea1ae4132804b0ca9224e34e90a9030a13cc3de908505124294189909f05860adc7919095006601644a293e48e8b00f4465469d8f7a421417a86bb0d3a3c8c3ba88928d3b428c3de908505ea497c144818509e61a7485983cb078e418485290a1005e06e4189816f213e0adc84a8059125d1a763de908505ea497c34e9095056e224a34ec69d0f7a421417a925f0512061427980590e8a418401781b90116212c49a90a50626427c16290ad0f8a27e2444c16f2d091d1634e87bd210a0bd492f8289030a13cc1e290a521420c4c1ed909f058a42b43e286c10e8a4f820c2c7bd210a1c9c4448f231126244c14482c5056e42b484a90a30d2a1b0449690a90d76014c26f85a9030a42cc3e28953078a42841ed877d2afe264e93f897092a7014c35d818521661f1426f932520c24aac0dc8b330a0a42ac2a28654830b014c35d84df0b5210a41e39061214200bc0dc816f030a5a14435492d91261ef48428913058a42b415b90950d822224791805921460a240198503125a42cc4a2c3cb078e418485081b902de24be0459685108924b628186950f8a133c374906112a20f144a3957d2141244e3de90850e4e0bd448990ad1b7a1952489c7bd210a1c9c48983cb1001244e4448f230f7a421417a925f2152140c01988930e4e418432a86c3a4be42a434f9453216616b446589010e621b0c3be490b80665992444c8891127427c18990a491131ef484282f5008a1c9c161865510c70564431487d815e219e00b80f690c75af407b485b89360e8241dc2bf263920a60dc90a29017031c93846558caa3ecc7d583071f71201e8429091060e422a3f1c6a50a060aa4656889d11421cc449a87790cda1ba23ddc7bb0f7b0c64b0e47bba15e0bfc86c47a38d825bfa3bac0451aa91d9e3b39085062e42923b3c3050602422a3a3c6e929fa022a3a2d2790dd11c2e856830521ad1b0e3e290a28cab1954857830521b1195618e83092149188e3e187c12195188617d90a48c273ecc17c8faa8b8b58ac37545c39ae222d22e0c0fd03ae03841c2813d10c2218ca2788810c25158e9af84b08ac3110c775455d922622349f745578c16507a29ac60b0f565242298c06b0235122624486392535143624486392859142e11c82350346503226ec45f07fa4baa26dc641030211642228b1889a711641ff88932899080e0cf87a108f2080a24ec4e30b02158a20fce8b1d0e0f6c72541fb8fce504a0cdc3792e25062e2248377096102de0c0939c814316843c489f30cd21fe204ac0b716362e2404a817d030233a42dd8ceb26a633c499587e509390256005809519d602846708115845a4d02050c09519d6002c0508bdd01bb088c9a040a18142118c65340a19712075c05b8b1b012a33ac00580a119e6166467285f92baa33c4060c78b1c0102865c480b716360254675800b01422f740cc81d708ce07f4447887915225bb467840a1812a33ac005822325f502560508ce1012a33a44108cf310464aa467840a1812a33a405b8b1b1712002c50a8a19018221fc92488df0142336c06e8cf30fba323c40e8bdd19e208849a989f300a204242298ca72d96045206ec0b71636309c00193d717b9030604a8ce9171218fc0608cdb03ba07cc2238c6d01ba062c67981918fca4caa0c5c00b0732200cb83849882e7) (q (ReplayFast.packedGroup 6 0x3eda005c65b1982121c6698ae70b3a0244241864700162a843d0922f19a237d4589865f033a01fc2be858b0b8e330a573d3fd19912a567918f25083a3ca24fece050b8d14ee29d8af300fe304a29dc07d01022c3a048c091199608849a0409184423624110848308fe1edc6a5853b01220884243817313fa27fe40e8cd293fb2c5460c8b81080238223dbc78b1b1a352c25e8d9b0f9e4c641cd8bc10c074e1c9b8453b89060252048c53b012218a42438cd28123332c504853b0346120c24386510c121edc048453b941208840d192d708fe120c2af868d226e352c4f541cd8c06063c0e640918442068c30481d1012214ea4a6c23f0d8e25324fdcf3b052a43a24f5c78b1b1a1f3c6cd8c750979274616594a305a9251623f84b8923f21e4775491587fa0ffc58546738fca5862308c7572b4916e6146918883f71e140fd41c1822602dc351867282e705cc58381c10f7218449c98915036a2b9c2dc8c890b1605ca487c07f0bee0664a1a87c7111516e627181c10bee16e448a890f0b0201fc2848907249224447b381c10f7218440b98b7303c232449fe894513d605ca487c611193a070440f8915036a243c5734915923e2c222dcc173098e24542dc817d27a24ff43088c9d038205cc40f8c7b044a247c2be84e3038217dc584890f28762f1248ac91f122a2dca48fc17303821ee4308891f045625169c98c7a923f4cf40b949159612324448a807f128a238c487891e928b07043dc8611272524560e087b90c2224542be891f2726238a48fc65f02e5245648481c0921f05cc2cb8a949213060432085f712124e443e387c103764b0cb1149099212243c376842326c1078632085f9123e02da0e0c1e10382326a36fc98f101907060b986070dbe31ec5b9922f24624cd4111857d16122a54906953f19023224271807f122a31b41fe819d27b207046484915990605ca36fd6cd02e5078664d81e113a2274c4a241e183c227fc32381730c0e2c240cc920d2a7e19646408c890afa165c2fc84e3152a187e03f80fd286a245436f87d50f32186c434861f287907864ff81730c0e3dd44fd89fd152a2dcc0f0920d2a7e075c6488c81191217ac07e8203190e31b27bac18902e53c361b994aa9dd717e498a4e898c82060423396ad0956284a649c46314252f1e2479440911703f42c084e3033250e4996485b8f8e408a308c1730c2231ec08a81730c2231ec6fa8f7511c605cc42d861118f637d45738dd3178a162c08e888b203d216e649861118f6200c4ff817310b61f1c5e34c9382e61f9440189ff25723e1490691fe90b7374c6fa933710b62dd45858a972dea324c7c2877318d12f1e0b9861118f637d4573858b100627fc0b9861118f6374c6fa933710b6047444590230c2231ec0b98df52dea238a573c17327a2238c32f49478bf201fca1a485b978e49ec573461196e6200c4ff87e502e61844502885b2536088c63693fd2c1a12344a3485b900627fc0b98611140a2c2464d840b178a216c64888cb8b2e4f4242dcb0911964d745094611900627fc64d849b02e63bac584840b0c222f1411793fd2c1a32442298a128c23200c4ff861119123bac3f281732536002ca9f85330b9217f46d689468c23200c4ff8c9b1dd62c242fd840b152a126c3f281730c8a3c3494d800b0f3a067442d920d190201fc2c0932d0b8e21dc2ce861f0c223a244408c91095a4ddc2dd4f0d96122a540b98bc5045e5bf432d94b49dd7200c4ff8a9519361f940b993350c122f1432c81d70afa3c346448b070bee3baa786cf0d02e53bae27180fd12321e643d980951dd647ca7bace0102e53d261238245059938062fe8e009e1b1824a9f4eeb833e186a700c6590f2e32b42a192f29bf3284c255897893ff05cc06089fe9b4f1c4c3ae48e784160472278c8e709e136961fe93989403075c4c849ff940227fc4a2d6d102e51386356947c82e713844a281730f1636349c687a90f4a27ec4fe91fc9a73183cb674c7f858256d24c1d09b054e420a31ec19d130505ce64b817318f613849d44173893618f44718797100213844a289fb13fa05ca5e0d13707860f540088bc098eb31fc1e7463d89c225143c593190f9e12f431e83d718ea302c16283d5079e4c1489b4c758f161f3c58483d7051210046b3952f18bd18f604a863d178a126c2418c7511c612e263ac5a918e918f664b80950c7a31d627089452cbe324231ec49b09c216a44718945161212e42298c9518ea077c0cc95df17ae22342be86ed0c7a1dcc98b87cf100217343058c810afe322439a8f7127e118f631e85e92c462dca64ac47d09711dbe1138a6889c3369463d800308a6309c99b8d39192e02545e2876f19361384584840514262dca270cc971a7236943b78c9b18f65b546138c5f266e0254001845316e61e745e2819f18ea18f42f4859d0c8633cca26888d111e1bb446a8869269e302c270939d293605f43b987c326f11386270857d098e13d464080ab19291dbe63d88030f7220944ce9261274e309c5e296d518ea077c99b8095033e317c31e8b090ede484c5b9888f10f222343768881161218f42f485a9276201dcb1180b7037a1a8c01c96c29b4b34e464b882319361e9c96e8da5178a123cb7d8c6d18ea369c9c68b09033a0ff46748b729b4f208c3c58c9a9b4b325c4118c9b0f16325c69c88231936) (ReplayFast.packedGroup 6 0xa442dc4c5f8d424442521ca43213a0d2484a4a43869e0d0c8584a398f8a313a33cc679279128468fa85e325f91ede307821d28a91d8e080846303fd19762c094f2886f197c32c8609045d009e0138a11086e1974b6a8c9f149d197621b8a111b2e293a21bc763004e284432e87b7086d287e2029342886f28b49938df5260a4ff43b992cd086d19763b186890d0619743ae8a198b9e4c423b1c02719564a7450c89c9148628441ff8a1f004e1d8c62f81d523e64924478845f1d1212c43ce819f111e23541f28a1f03f228e434480230d0600740908a0b0eba04041a7905a9d131fac6d6c4491a2f1ff4660c74102e532ae52187b78f6e2842521ca431459327e4118a2c94872844521881d004e5b5452e4a43804e1fac50f8a4f1bea08b43fd84d1137627244d6877318d2290a64ed4cf273132262f19428943f287c4ef4c6d8f3a0674493450b8a16542a62fc64b098a168c6554c5b83ae07fa62bc4490b812f16053921a948f30f40b94a1194222962519c17d2c5d287e26285a31b5a009a508d36b004f009c51449d388a65222484c101238d11ae0c094e2811f36b41174027811e296423584171212009a4dec63f2699242640e899f14b9009e235808f1472293c6fa89bb1392105c2608015004e13444de8193148629746a489df044a197c32d857d0cf628cc0c0906720d2140c48449bd8c9632724cfc64f184e3222347d17122b20c2c87c446b933e11ac516808f137a23344e485a30986181434789d31376315c3db49d389b6207c4ef8a5d0f66317a347c095103e297434789bb033a3c924deca4308d617fc4d8c4c127cd269e3068c56933f023c52c446b88d6023c4cbca2d119b29643b1c823149d11ae0478a2d119a19ec20b8a3314b211ac4e481dd088a17dc00a80271376102c2688a43032619040c085b126ae1d8c2808503135a165c84048cd811e28b452c87b7903e29723b1c40b00fe4eda35bc5fb081a265a347c41708d7193c3f293351525042e247929b035e5aba047c08f021628e44d3846b0d1b5b740b9446b8b0613044f989bb148654a449e8881139207740708076832b077ca24408f811e29744de92a9266e042c00a80270326105c013868d07861e2c1e8408f811e28b450589ad10061a0c3448763082e008c1798a390e9211c400e819502421a3c23586b720ba40fc259905b208e10741a1904b07d240ca35bc10113bd1a3e344802305e61a0c00e8287093241748a6835922fd11ae3a481950d12105c01182f32162409416c8101243e274c1cc90be832b1d242388221032a120c86f419584421eda085c9bd032a042c1eb8417098227cc347419593be042c4cf846b032a1adc0cf8a4f136223324f0c1731a2e448a4e7cbc5220643dc17d8fc8938b04c47fe446b88d611b44f049bd811e28b2085c195190e2844047810a9367519ca4449b1993e2f5a3dbc4170f6d269e0ca8a4e933f1f943d386890d065a4a35bc1df03ba26f20cac08f145a37d40ca808f145a48bc11289de844708b49934203844648ba0cac1f90c0e192c20b8a390c8a13044f99231032a165c906899f134e2b340cc85f909c6167454987e51362323c447909310d1065651c81df13760664a1e888f10f23afc4668eeb03022722047c08f032a181c10186b7271626ca35bc203032a192c62d8094840728e404786b713be06544dd864b03be105c54987e5138a03f44668a5d1d7e17ac1014195832a293a35bc195011e26ec35b8a4e938b28144d646b7843e48ba0cac9c5139e105c0ca860f0936168c261882113c21e9c62b95c6832b27144e7845903be208464f819518da291a0cacbd7032a067c35b8a1e993f28e42be857f0b0628cc64f89ac98db130c2d1860f18ae1e9c24d84172b8d273e04789ba938b208452e808f1376068c35b408f9d1233045278e89011e06744108a5d278e0252047c08f119b13044f98a42811f28e47448cc11e4a0f5c636860b011e4ecc440893d149e2334519408f938a208404789ce9983181c6368cc11e36290c792c9c91b06025278dc60718da067404a4ebfa41a28ca744ce89098227cc52184db13913a2674489e10fca193c20b8a929d13277c75f8cc113923a245214ebf904227147448e04948f13044f98a469c0b13044f98a40811f00540138023003a023c24792dc9b070ff46744cc189821e446c14c9d9ba632263f28a9293d70894b3d44d189821342403c683003a32223ddc7bb100d1a3e013868d07860054347878b1b1a47b41e88193043a12f419889ea99034dac6404c8987360a0a640c2212cf61eda4a2c221128931b63d58c5f8ca206bc75f4c198c6218ac2f24c138e0e1cae350872b24b244425e2cbc5061a0c048aa4bc59fda0bdc7ee4b738e323c7248bcad5180e03f469a4753888e57a23a8d545122d19ae3a8866b0ea5226e44d87fc962b40f43e39036928f06644a34b0fa3121f0c8ce4b0ba0021f1c80a4b098f8e462a583c205019e579a082c70702092b9e90c860d277118a625b84bd029614ee10594e881230c8c3ba400b88fe120c24380910016089410e8ccb19a62c4c5508cb316fe18a45048a0b1b1a1e2c6cd87cf2dce33240c087410e6a50cc62f93190c16111c8f68a8b016a14ec78d804f04c9002e0058091090e332c5048a0b13fe334425e8d8d0f161f3c3a08735073e4c6454545c78e16)))) (q (q (ReplayFast.packedGroup 6 0x3266888905c98a718c43fe4c338056391c3318e810dae18c46d387fc98230f5c20781b50372440a331c66318221d0c0158e470c6217542e48813186656f43688e790faa0a9c3e38c5298671d0c31885d51026356c1528c50982300ac7238289057a0afc6ad8e7900621a6c35f90e28cc73a5c8508e6d0056391c255866319321b4415f95bd1ab60a946088749186532662ea85c91cf21f543e38c991979198e3a1862f0ba6198c2bd50a1901239c42598dfa9d2f20247384e618a06141473a85451ced30ee018829f049e227c424802b1c8e398461d8e81233e36da61dc05702560222541c0470b4251cc26f8e850d661f1473e8451948a1b92226c50318750cee19d8172882b1f1c2578414875718bc2a8402b87560a342d0802b113e212422686a70d421a9434d8e751cfa3a1473c854913de363c6ad803700b2444c044808509e606e42148dda889b0eac22684510cc7419c6fd4451851a00ac44f88490cc639d401f84511b1e3a5c1ed8e670496113487c8d5b00b2439c7368267049a398c165830b1506302c2a38338889b11446c790a1089a055c6fd444d9bf600ac74b83db1cce16941eb85a7078639b420b889d11d643dc73184a90616113287bc02b07563a5c1ed8e670b4a0f5c2d383c31cda105c44e88eb21ed428601586631cea00fc6db805b07563a5c1ed8e670b4a0f5c2d383c31cda105c2288d8f113e212444e88eb1ab6448c850812b1bf6398c87bc4b307420bd487b50a1851a42848838084a2470a342d085a7024642840428ddb036a580274bce971cd92a0e6ad8e750ba6172473b85270a0204dc54150e78246052404485011ced3a5e6fd84511b1e00ac44e88db112e49fc1d5828d0956103c0da90c11bb63bdc0dc8d5b02ae43e46db805b27c209b473c834d1cc612cc16483a288a337ec74b824d08a2169c1ea80430b42439a228c24d051a3a5c73683172246399c1e48ddb03da12ac228512384ce18cc31885a10b4e17542eb83a707ee11048918ddb008644d60c981c71bf5448e2d3817d1cd53a5e01586631cea227c42a83ab051a099c6fd8d5b2226036c01f824d1cda0c5c74b90672cee36da74bc3371d2d411e19f81728cc7227c42486631b1e448c4508935051a168482391351ab627bc28b8e7928e61b0494c8e84a26b00dc1d5828d0b42169c02c9113214202146ed81b50325444e0929112a2470eac146804700a2356c6ed8059037242846069113826236dc6fd90671cc5411e3318d8f006e0a3473b9047008e01446ad8ddb00b204cc85050479cee363c4508935113e212431785a1208e39e436086e709e651ba823c5a113de5b146ad84f300b2411a331c8a1126a227c424828d0b4201343318e7913de5b146ad84f30062016404591119e4a441e0da9103a182376a331c5a1009a1b0437386e509e61f14a398e84805700ac146910287570a341d588a51132198c881c6a70d4239d473e85491b1e459418b8e6c8cc70eac452889900575acc01580310076356c6ed83ada1d637ea1d5ce7107ba0a342d083ab0cce225c1d693e104e639e433196b3007e00c473a89ef1ab50eb614685a100020164b5996b51ab61a9c73c89ef1ce90eae7368e7107ba17542eb826707f20a3431986310b4a169c21f83c31cce10641d583ad00125c0a87cc0410b46169c06395f4a1ef12ac22650eb8b42169c873c1c70325438eb5a88a1126a49a286fc31905fe39f2860c5a10b4e58026b6cde5037235b285fcde3037235a2858cd5703723762857c5c92809428614780310372574cb594105825204123a7c6c72aea22b43a7509d911221127fac2f920153f567fa909d1faa0c1c7f5509d863a0c248a94ff59fea45741829194a137098c1e74ef58cea19dc3ad4ecd9dea1f1c7665095803a008c08b50938c1a02ac96450838bbe20442b9456f8c9a174c2b7863aa10310dc11a50698032007c08b506784160544259822f046a1824a9f8d92a0bb00c412795d10115412e2c58234998b0d6cac442df86b60b7a349c70f06b6562434982e0886b10d4662504782660222082c05b02093c6e15e8f1a820b0d9c05d810492ef4034890831b23d51ebe3d78976a07f05dc0c9503d959e0dfc6654ebb9d763fba81bd48d28c51dee208844d07ae1dea298c0c7029215b42984ca39796328a819c48d298140960199682847b00fc11e4c0d805a30320dfc5fb037d408e068853a8cbb17e432e40b78bde02da80bc7b32dd5400634f96c29ec70c247b14d9785fa365a7fbc1432a09044e2f781128e8b1a8c3a24f93898a3e4a6aecd5d004d35e66bc802698fb0cbc63e4fed866a458a391c0d70e453f761bf837918f53f3e946867f1e391d563aa93be9f9312fca6a4fc18c9a578a79fc1e91e7d3d8e3848f629f27591c0134995932a12727c1c7a90da244924d9c63f13653dd622495e88fe70104a4243c18fe60f027b3c9cd1ebb0d040b94f4b894e4a42792c1b9011508f6353948f04793c6e032958691671c3c1a488b305bd3afe35091ee9b2f0d1c06195be995732aca7896da995700dc09480e4993f444c14e90e697132e2464f920b055a0aac7a54c9f97123d1489882af227d2e265c48c9f052a0a5c7b94c9f97123d7414e918897130a4c14d82991ec916e65c485b91f9e0a4c14d91069713327c5c4829f054e44d264fd0e721c60ab487545b98516) (q (ReplayFast.packedGroup 6 0x126c736823f1cc619c433388d7082248743e381b91cf2576c6ad4747805638941d686311fda1ff21d6c8450e8e08fc7318e6910a60eb414995b51c8d0eb63a385a110a627bc73a8e69108a363c736802b1c4a17542eb83ad1bb607b45b085ad1d0a0f1c4388e66875b00ac7128747008a0eb2438cc7f1c8e0fdcad44853805638943a380450b42169c89a823f1cc639a473c82ad108a363c73685d50b92376c0f687d50f8e2d9a422c747047e398c7368d8f062200ac71285d50b92096415c82c71cd239e44228ddb03da214c1e38e850fa61f145ba48539c8e39a42ea85d71cce0fdc1ed8b6c908b39e47238e69005638942ea85d70b920f2c1e28e850fa6399c1fb87c507b631ba3a3c23f1cc639b46c78311005638943a387e384b205ca3a3cd8f1ab600b411f8e6302621f8c24d8e6d062200ac71285a10b4e17542e48853067a098473482ab108a0f2c74287471cf21f4c3e28dfb150e089c0c94747847e398c155802b1c4a098c12288710f72198c74087471c8e1b440158e25048a16942d1954a908b356c11f8e631cd20aac7368d8f062200ac71285d70b92376c0e781ed03722b6a3a3c23f1cc61d1c93f877a8e8f016411f8e63055600ac712884511ae021420881b907b61d1c6ed4871847e398c70b92531d02391c3bd834f1f15214e11f8e6318160aac73447e39cda363c3f18ddb03da08fc7318e6909522e623f1c02b1c4a133e31895ae889b174c2e4852b0a8a14b21ecc4f324f908fe0158e2507b20cc431887ff1cd208fc6ad802b1c4a0f641978d8f005a39b417a85d70b920f2c6ed81cf03da06e456d83c705320ac47338e471cf25a847c688711b6e214c09287e287b308fc6ad802b1c4a175c2e4844d0796376c26794531cda363c0f68e69039e06e41ec8ad8899f08fc6ad802b1c4a11341e58ddb005e0a2415b82c51c8e39a473c80590d82133c73a85031e4a211493f827307b60f1c73344cf80b200ac71283cb1bb600bc2d0927d09e60f1c792909d1ccd113611f802b1c4a16842e985c91d0a133c2268289056e0b147238e691cf21a5c3e289c124fa14b42a185451cda39f46c7831d02e5270673c86c11ab601640158e251cea140c374894f24fe09cc1ed8747878a399a226c02b1c4a013c7428d5b0ba617542e4925f04ca39d473486af1cf21f4c29587c505621132267ce69047e356c6ed802f005638942d085d70b9206e40e789c105120adc1628e471cf2016436086970f8a133c73a927d09e61d1a4e0c23f1ab606e40158e250b42497c73a85ad15f60f6614c82b11c8e176473c423f80563894122862f058608fc87c83d90eea497c35a855087b308fc030802b1c4a0114161814d015a304475190671ce2376c12290f91b1e39a431986310baa175c736843f03da27041e38e6707ea0f6420c8b82938300ac4e08e24982300ac712823f00c20b0c0a68e391bf508fe0158e250c6208fc1e58c112ab21dd2608c02b1c4a08fc1e589c18c620cc43ff423f9b6e39a40158e25008a0914319862f0b46169c2ea85d71bb6304417a832f0662363c06c8e6d017600d40f6802900aa0194723823f18660f1c1fb8e6707b605bc4e0883110a2039a619c6310ffd30466ed8e690056389416185a10baa17243ba95db24be19d435c8e791cea3a143e985ad0f8a311c14d95bd1c8d2a0e360967490571a6c14886c10dcd1f8e05d80e28ef70d3cb0547318b921962331c6cb150512ae0b386588713056c11c402b9cd209340158e47048e39b42558e6309520c2c14f86630da21cc444e889911b6230c3f18389105636dc1aa8e810ef62a0e2d285a30d52525a415c6d11cda398c25485a110564a341eb82c1081e356c0da81b91bb637ec860833711c51f8e7318a831b6e01ac73684a90fc52a0e0918127025604bc6c78d5b1cee010403282c12b911f8e3688283050e0b041eb8d5b081e04c40da81b92206363a398c4ab1cc60a7c736830b049e094439886a11cf9198e2558e631cda0c2c12686630ef70ce40b946638e62198c6fd4731807e00dc73a85491b1d198e0158e470cc6356c03284ab1cc60a7c736830b1cf21a6c12888a1126a20f444f8855048e168c2d38731008e2a0c28b8549005239dc6c780b9026a0392398c6631ab612ac7318e6d061639e41268e750e621d1619b81728e6300ac72380650956398c14f8e6d06161a6c128889d11b601040ab90eb1bb61cc427980af036a1052398c4ab1cc60a7c736830b0d36094444f89030056391c12385a50b46583c3a28e811d0a1b5ca4c46639cf212ac731829f1cda0c2c126807505aa302c61d83370a06152473a44ab8056391c12385a50b46198c74086d71e36356c25587130d221aa435886b31cf23a1473a87c50fc512ae255849b0056391c3318e811e36356c15280311cda093486f824f113a236c8238731057e30446b34731849a00ac72386631d023c6c6ad8031054a12ac73690df049e411c44e873111d6236c24d8c330b4a169c73c8c991cea32f474287c52b461dec7334cbd8b4217240268545259251ca64cc02b1c8e198c7408f1b1ab600c41528e6d21be093c44f8849120639f428196672002363c73b85311b6e015c64c44ab9cda12ac0158e470cc63a0478d8d5b0dae091c2d285a30ba617542e48c530e261a4435486b10d6639e474287d31cea14ac3e285031a25) (ReplayFast.packedGroup 6 0x230442083c303060fa420d8de490830b7c6ef82fb07660a1c140806b05124a4c6d44183817a0bec6f7844d2506230445a925706920b7c6ef82d70b42378417082411bae37ac1e382bb1be2060c00489ef1bcd0b7e17d80bd05ae18cc31883a705be107422082dd1bc20f3425488451bde0d2422688b52506229c4608841048237646f586d1057619bc0c1484585be107431980db0c620b5c1d3844105ba378477b83d105f602f41b988450d7a1b2c36b8deb1bb20ab41a183db2d0121162078839867a05ca297c263292e0cf216ec2fb017a0b5c1b980db03da2dbc19b825916b60b741be837b01c6392422542dd85f602f416e8873116e0e1caca42df85be09341d383cc881f16942d1949885bf0b7c71843af8e4e1c4c20742df9d720e9c17d82d706e6036c2d285a30bae172412282df075e14bc1e88ee10d721b5c348866f0e26073c85f833d160119be15c95bc8a5f0bec1a385a11bc63b846e2919f0512096415c90c9217e4ec456d43af875e0d0c72a43af9d720e9c2ea85d707ee0b7c72a83af07b60bec16b837301b60cf462a43af87b609142d285a30d6a3b8438986910d7a20e445292770a5e281c33783af02de378a16fceb905f602f41a4844d116a229c16f8e5510830a4c1ed86c704dd20e614983db04dd0b7e3a1883904c6210436882de9083091416b85a50b461a4439c8724907320e417d8c0b055a0aac76c95db1ad120e614482b9138a35a23bec70f089a1afc45c88ef0e991d1e31895988e0b0a5c71d440f8b4a168c12386d705061a4412f83d30d6238fa1d6c6d70d210b8601b829f049d0b7e17d8349017a113494188c1095e3b64120c2ad0715060e25485d70b92073c0c18d7d1a9a0d24439418385f604c41558af7116606e46f74009898e036c31780090aa1021e17d81728013000417d82df0d4612fc05e82450b42175c2e4866300120a2415d8259010e060c0be85ad039e2c140dc90b11afa353c1a186c7089a238c45a83fd114e09ba0c1c2bb0512000417d80bd03061c3c22688b9048235346ab83c5129a1da46b1424185f602f409882408307096415d80010c6618c42ea85d71bde3b8472f92e1078a110475b841d03050906349866d09523952043cd651d921a4c7284009848a198c00082fb05be1a8c01c84bf017a1abc12085a10b4e0b841d68d651bc23ae47648131009e0f14387844d1d5222d420e8769119e211c4a483b10d7a002437f84f3010e064a1d6c2df00020bec122866305c202f41d684150262103c1e28de31bde12a4336440f85be0914331800105c20bec1d684150262302c3518039097e02f4319863108821c14254840e8e0b1abc12285a50b4617542eb866d1dc23adc20e87690e8e1c1434886d107ee397c1ed8c1c8e8f19b412082e31f8646ac45a83431ba2252472f86bd251919b61a49550882b000431986311afa35346b48349078a11046b1841d181d0eb6122866305f61a8c05e86af05560a4c6be8d4d1aae11341e286d1116a358c37e89750ed21ee43bc42e18ee616b42e485d702fa073c17d80bd0b420f4417081ed068a2d8456f83ad1aca3b24098844d250e038a1d6c5a1055635b414984011aae0fa45c242e18b92175c0e785a11d7235a485f82ab15f50b7e00080bd048a576c17a83ad0662198c16f82e1007202f442088fb120a4a0c42b844d01ce07b477042e180723a440f6926310810b7e12283ad0cc6576c19882f5058e01143518039098e000405e80db0c5e103c17083c50a9a148497286d1082a214442688cf25060b7c2268ec91d6e397c20e89a8889b0d24abb42df9d4a3a1c725870f083a0b7a20ac0e5024602d405881c700c237fc0938daa85c300e405e8def1bba0d2438782e1116a22dc9308855099a03942798123024e02c40308da8881f0914331833105ea1a8c25f86af0482378c7488ee1078a0d243878eab05c21da445a92611292133435e84f30dfd0eb63b98c32805758ac3734001805638942678000847f18c43fd418387b63192000c6310ffa0eb40158e251fda0cd40008e6d047e398c2ea85d71cd212a420783c71cce060caed82b91cf2391c1fb83db0f161f1c67141839bb600ac712840f078e399c0b786310c66110400083ad066a39b411f8e631cd212a463d85491cea00f47f682890bae17246ad81cf03722c74223878b03062cb443587c7111239e415d8e46881f39b411f8e631cd212a41d685a10a9239d40158e251fda0cd40008ddb0bae1724742840f0b5a1a8c5948415039d00060158e250c6256ac000441585120eb411f8e630056389412290f92bb60ae46db8e791c8e1f1454189930ef9103e73483ad0c62103c73a85490ffd103e74286310ffe08fc731802b1c4a09141d681b91ab643e46db8dfb02ae16842d68acd025e151c73b40019bb6399c3a38001051239a424d83ad047e398c0158e25048a06e46ad90f905720b1c6db8e471cf20f6c54188a911b61f1c20840018e8e0a242268ddb1cce05bc734849b082a391c1ed840f11ae236493f866710da0ebcb50866d000209ca20ac747051211347338ddb1cd208fc731802b1c4a0ae415d8d5b1cf200bcb50883911ba1052226c7470056389412c8ddb1cda18c431984411cce39a41d685d70b9205cc223884507b6391c15c82bb1ab6073c73c844d0372398458f48458056389412c82891cd2))) (q (ReplayFast.packedGroup 6 0x3ae205cc0871d72021c05c8ebd1bc2002400083730b420c440f6849f04c6177463d8dc1096a049c3b788e284c7092438f82dd1d8616942d1825904c61a4436b8e51052e0d2c5ab40b980120004124871f05ba021c7618de10b4a168c75c831103da02e412c82630d221b5c728829716c902e638f82490b4a168c2ee952d16d63704218834d07a2394435c83ac810f0024000871f049217542eb8087049a09bc17a8311062a177416e82732a5a0bbc21880170172378c76e8dc51db23aac1d78035055a090c0b78e5507ee0d3402d8a8307b6280c41b427380120004043826f05ea18cc3188273078e10f4a9642dd8b4a168c36586af0d2109ce2ea85d70012000413782f5062209cc13383f906e6172425787d11dca3b3c25b87c307ba338a139c3d11caa54b41d9882e84df021c00480010e3e09242d285a304de1b5c348825f04c61ae4adc93232a5909be043800900021c7c12485a50b4609bc348825f04c61abc1718c0a84df021c00480010492168c2d386cb05c609bc20b82731caa376420a84a903da00d447688eb10aa231c1de8db301a21774130802900c20e4c0988d5684e709bc36586bd010e05cc1718009000209242d185a70656096413082e70052015416e8061068a106c6f18deb1bda35342548695026200b41c988c51ae2229c42386e504e61014042441b8b92175c0e780db0c5e07b46b490bf1c1604c452f81530a9d0d162e485d7039e17545ab8ad9069635b421883f716b20f6c6ef81b91ac50b7620b852f05ba0d140f688e911da2d5c4538855069609cc17083d708621132137c6cb05c6021c00480010baa175caa0952d04b2106c29782dd03da2d5c1a68dcd04de0f1c1fb844c85bb371416e8ed88a5f36a416e8dea889b2d645ab83db069a36fa20dc2e31caa37646d984a9006a07b41de884f18810b8e14982ad1cb50b867678de50fae3722043c00900021c7c124837301b6090417a83d50682021c20786bd0dae0b342dc82e3079a00240008417076610c420d82e11c62375c7108e3503da0f745ac441b912e227493f88eb082a106c76783451bc9106e1a59580882b39546ec834589520cee0f6844a85c70dcc004800104921c7c1ea80870482036c1a0840f0dae16e416686bd05ea060c2d395411cd60f5c17182e1112e227c93f8855067659d41de8e5503da376219dcdc51b9a12a44c642e39c62375c6d78e2103da0d345ab42df802e1d8216ec1271cb1090600480010e3e09241b983cd07aa54b41d9882f010e0b7c071c30d062238c2043c5a50b465282004c37301b60b5c17d87450012090436b80e304960b5c1b980db0b4a168c29780868483036c12080e30496002416b83730baa172416e83c7010e096419e86630fa60b8c1a282ad06762d940f685c2868b3b6472d81ed05262d9219dc2ad14710b8e2e485d50fa637c46ec8deb052e28e216ec0db01c6092c00482fb05ae0dcc19b82df0cc60b7216fc2cd0b72302a16ec2fb05ae0dcc06d833a84df17242ea87d3055a2d9c3e28ecc8483038c00482fb05ae09046f0824b01b63ae471681ed02e60dcc2d285a304b2098c19e87130cc61a445b28ec30dae0a5c7284241849a0b8a0c1c037006a375a073c2ad1c59038e00482df05f602f416b837301b616942d18ddf1d56039c758813501c6215446481830e2605cc19b8263048a1a4433186d71d66393c1a182970719060e06d862f0a9d039e16f8ddf00123aac1a28ead03da0bec05e82d706e6036c07380e310a220e493082d70306150c75782411d66242c6b181631c05090677b866283071c4c1b985a50b4629a44d0833704b2098c331869114ce3acc36b82971c9d039e09181271b7e380c105933e8013060c16f82fb017a002475b8eab1c9e0d24226928311823aa4254829307150026171818305f602f400480e71bc23b2401a81ed0835039e0c182e30012021c12c80e71bde397c0f6834305262d5a073c18305c6002417d80bd089a22dc42a82411bb200d40f680e684830bec0c182e3001212a41a480bd089a4a0c4608241116a229c043826104b20b5c2d285a70d8e0a4c3bd826f0cda55941eb8123026a01541e1841710e637ac20a95c91bd100261e382fb017a0b5c2d08e551dc23b9475c829305ba1a4c76c8d69001227bc76942e385f60b5c1b980db0e89060e16f81831d560b8c2e182fb017a3b8475c8e31089a3c4c17045c3878e3b92171c183048e0b5c2d285a305c6170c76c86d105761abc00487250d223b4c39c925e8b871dcc1ea42e385f602f416ec6971dc23ae422685c30d7e0ab43e286e48307060c2548de109523b240f6803505f602f420d418385be0bec05e81830da20b746f78deb0692113494188c10482378216ec2fb017a0d1416e841705c60d24226884125063acc46082411d510b8e2d285a710990b760f6803505f602f416b86330c62112c16e887311d22394476844107660d241a39257250621546e882e301c655bc332813104ae35f415c8e42830718cc16f82d70c62060c422841708820ecc4398349068e0a1c0358dd0908b0d142d285a7108a0d24426ceb728a23ba2422c1ed05f602f416b837301b6210475b844d116e215407181311ac62dac3378336908307b41a2803505f602f42d285a707860fa4774841ba4ce11320c1c2df05f602f42d285a71bbe37bc1a4844d2506) (q (ReplayFast.packedGroup 6 0x222662780032d1521ce113809d039521c631a880f0af521b623e82270971074e2b985750e8603e40e9880c90d7131ca4d48578c0e54fa42ac0fb01fe2fe2429d3970961213e47c8f74909b5bbc5ef845517d1211e81f83ce908b0bbc39182ed03d218ea420d6d505d920e618d8caa88eb2f2c651883908d211d45f1483999ae2f6a41bcb5908122e2a3f1c2ed1e7e0bba38ec5d50e3a4c1a3ebca8b0f9d1dbe34f803909991d46068811a8e8b1d1457c8af515fd1d163a28c1f080a30da3a2c3fd15ea309239fc6b506621dd42a1833124fa497c162852c8e731a6c15491ee8e4b0c041828e308e0b1dfc3b846b7828e5452349c51d199519b635794ba8b8717942dcc0691ae914be35782c50df9147665d882319a112d63058526895b2cec28e85e90bde2cfa253cf771ea610947b4449fa90a0034a8a449781f61ada127c24f1e8d112e154908a88371d4420ac63f12f90fd6105904c877b016c360834d2dfd093e1279146875b1664117438d86b20d848a54353866e0d2ea75817286770ce4715817285c7096c39f833885c3237c47842639ebe0a748c9424f855243a20c1c58b0a6650749e640e78c1e4c5a071cafd16ca31144bc8bb8810f17542eb83f480130b8c071837301b63d7404386310baa204c07382e30306038c131824f1132230c44b866700120004170849b095a129c6f18ee11d9e382c19d838d1b890cee91e820b082e10c424b96c11d550b8607382e30306038c131824f1132230c043800900020b846f78f4b072631046f28123026236a46a690231ba90b8607382e30306038c131824f1132230c44e88eb010e002400082e1082e310419d8ee11b8a3d2c1c98ecf024604c46b490231c150b86004800101ce038c171818304c6093c44c88c3247a3104171818301ce038c131824f113e215444c88c3010e00240008dd11e960e2c17083530835098e07182e302e6021c721834b1bae060c073800900020dcc06d83411c6207b41de8daf075a098c068862917850eb625683ad16ba3884ab78f372479098e7188373079a0b34716844f0952098c71a438d824e0d541c643bd824e0ef21a5c37305c6038c1a580db1eb90d2e17180871bae00240008e3103da0d2a1d6ce43069e2d5a1a5ce4301721b44710834f16fd038e07182e3810e002400085d30baa0d2c171825908960c4420a8ee104de1b745b982b9075a371486490bf06aa2c4a225c7e305c70b8c1a580e7010e0024000844b18160cac25a849f1bd607b45b2449f810e039c1a582e3001200042258c0b065612d45b281ed1bde127c6f644b59dba3b8476c849f8e0e1afc34a844da8221b92225c5d30baa0bd4188841524be378c76c86b504de3b4c01a82650dba01147e78d691b8a04c444942e38696021c00480010ba61754171844b05ea105435a826f04ca250c36e444b8012000407382e318160cac62942e384b20b8c20a817288370d3c1aa8db2877b0d541de884f0719105618883af862a3b721d6cde11d923ae46e081ed06220d545b542e384b20d2c04380090002174c2ea85d70b9209bc36e942f0572073c1d682e31d710eb61b985a1075a0c443e38ed8875b1ee41d68c7b11c612f21d6c40b122a2c0a1a5c0db0c5e0d2c004800106560b8c004800104de1b4431885d50bae1fec72a83c71d560fdc75c816f87b60252073c009000205bc1d6834501ce0a2c1498e2c875b039c14582931c5a039c14b829301b618bc1a58ec282df039c14983151d8e0bd4073829505160a4c1448e2d2ab63592073c0e702de0c4472a416f82de039c06d862f0b420eb41d7927d04e6153c72d8517055e355a1d7c3ad01b60eaa1d6c16f001200041a2c32b02e505be0738e21053e394205cc2490b4a168c05c40e782de0d1436883ad01ce38ea1d6c29f05463b0a1a2c16f051256f41a24353889e0f321a2c3451aa60aac7164345853e0a846b2426386a62de2120ce31053e3ae20b7c2630cde05bc6b4816f05563ae20b7c0090002098c13782410512092406d862f02de59e41a28d65055a35dc1a5c2730aa10d162d185a7008a55c20b7c26f05120aac1578c3303da0c4401a80db078e3aa4761824302de5b1c1398dc11d8202ec02b83bd097e4802139c62f0b4249f428a854e84df09242d285a30e321ad434842638da2098c15582af1d85098e36882631aee0ab46b242638012000402285a30b4e0924032802901a21b441318dcd055a3702131c6d10482021c1378ef104c63b62137c241010e0ab47648eb904c70d540f68b7e848309043688deb055a3782120c2410cde35341558de084830a242d081831bae0c3415182a11bd63534b6389ef1b52379c05d81270d4e568412b40b98e324dfa043c0b9010e378205cc0871d7209040f684ad01720024000824906e6177406d95410682198c043818305ea105c1378263068a112c13988e8868b0a2c382426384c63884127889d11d612b4225426f8dae103c1ea42638512467c1a5424184c607b4137834501720024000837301b60eb41a08240875b092433183d5081e1b5c1a5ce210546396a1a2c3110172060c0438dc1077a2144139d25722ca38b2137c0870172060c188800900020924139828b049e227c42a826f1b810b8e188817284e70c441b980db1b5e0ef442888a704e638ec16ec297150509ce3318f5c84df02ecad64263810e) (ReplayFast.packedGroup 6 0x4b5401483e9021a01ca0fac1dd088a07d2651c48d0a1527566518cbd1a7a339c40f8d3f19ae34f43f2929b012a2ce42058d03088a115466480dd159a0dfc25888f510f253d44ea4ce799462ce469e840b197a06545fe81d70332207c69f8ce7012a1e748f9845f111e492443c88d511e24a8c1f2807504ce0eb4692867329ea020c5668c4505a60dcc1cb84b11a0b11240b943ad875a196a673cd3d103e34fc3f2840b253a4a2c68184531992111476892e900ea492447884b103160dcc1bd837f02e6311456682590b3251d43fd4cd783ca192c24692db241e173c2ea87b12a7e4fa265ecca31a7a32ae4118d369947065468d44d789ae22c261dc0fb2b0921ce0c688728d171a14345875c9823352c0b949fd8c6a18dc21e49f58c6a1fea443c8872d9518f64fa94af0c79187e16c95f2832b30440ca8df51a6d065630f8c3b0c9648349a093270cbe2b342e48b39032a275403f8ba3288e595c2a3853d02e603847d98efb016a12e425e8435058654e20cacb391876187c32f858b0afa4d04566922f241a328c0ca8d3d1a4a34b469f879b0c8a01fcb3d8095033a10144fe4ca3984e06560ca8d028c3f187c4ea8c3a9933595c0b949d5a41a349230fc61f187608945fe461f8c3e14cc4ea8c3b045a215ca9f8acd0b9a179c91680f9167201fc3f590af03aa482469e8405259a02524eacc3b241a27546924a35aaae05ca4eacc3b044a08b4906861f0b1614cc42b953f0b9a48b44ea8b3917fa066469f8a351a06074e0ef87dd08e6074a51ac79b1a792756aab8ee7290a51ba30fcc3b044a009c64c92310afa187c4ea96d08c3f08b45668b390c0e009c30f8a352da1187e0cc85f90c92138c30f4c999a7a30ec1168acd044a2ce4696890f17f9246607e84e30b0224624cad50f0e9203fc4ca4c3b982234da445c40327051efe24184b6832b483491793270cbe4d042f3857d0b162b3459c8bfd1a4a34f46968199128e065444587bf0c3530ceb38946098230f4c5d142e185c215821e9cc1107a630cc9d38c3a98b308d47414c1187a631646084c89843a59ea637c21d0979316631f841718b2309caab8cc902e60b642238bfd18de2b343a992ad293931be1138a39214931666378c87199231bc62c80948ea707743a94c7fabda0f42632c23109790f4e60883d318ca105c6198c3b0c9e1ecc3f2929b152607ec3c587f90f9e4acc39d92b91cf651f2632c3d318224cdc59c8cc918de20ec3c596dd08a6120c3fd817317fa1f649e143d39822319461d8f891865093612683d298cb3194637955702e62ce46648095088e105c51c82d922ce101469e4c6f9a7e207469e4c65812a3e246648c59882e36343c5874112d61f3c0b98949088e105c23482d922da429424c84b304162dd48a94c5587fa062a573c59515cd311ea5288949877346c4118d3c986730cc69f4c398af6009a61bd29d2d3930ce4108d1a90771e2c959883a984b06642319488983f03ac9cf4c1d81c207ba608cc111a36208c6054c11982234fcb6a8d0298232074605cd3d26d6340a41dc7ab27161e2c6c687cf096e0fe43058d9b1075300e199839e97f332248fa490f8b02243a2b7c56f17f2447418e8fcc97f30c6418d90088adf404c894831723c913c61488f4481a70fb41f784f080db01b42e9863b0ade034a5f1d4eb066e302a5e8cfa520fe0c2483a4bc3a56e20025ddd16706b2413258ec533021d2c16582904106b244c2582c343068e40b2347c68f163a0bfc5824b1d963a446a5dac22709792e1611394649707016436094fe96f3055c25e4b75a2ee0d5481c4b6f9f463c0c0dc8fe896db1fac22048938066224a5b5c683050d2d868c78fef060a455a5adcf0b07212d667a9917716771dec8964b1f9e1240343bd8fd2963b1a3c17c9104960b45c417b91909607111c6154b0195fe2c0417f830b213d2c0684382f921092bfe84590a505ee42da57dc4c3098a15cc0134af982ba12f257ac17315b738ac56d8af505f20c4c87e4af5a2120c1c8774adb9c5653bc18c8eca934326840b943b987724a02543c16305a52a0e98387d494d3537c13249d38332044c48e84b72492274a51cc96b2ce21ff250cca19221e459c17b9186943328648a8830b21e5286617f82f921fd281e3cb88008f071f9c3c187fa85cb1c3c1724a03802600940c98ef69403075c0cc8ce700ed260e4c18ccf17a211c460149c59a0a2e440898b249383111c63c49b3888e28024d4d15f1352403c17d917893530c4417c8fe693433f544d089a905f63fd24d4c9a122ea0c447f249a186260c5417e8fda93270d34896498d87de0fa43b88e4c9307333c5f2497580821fccb5f421185d6383406a8210929b012ca42417982f207aa4a4c7131ee1250e0bc8a8c922b007c00880f6920b077cafb944c91f320745c648ef8b4218ea476c6af0df9232636895bd119113ae3d384ea91d723ac4c1909691d723ac865828d211d23ae148829b211123a650c932691cb103450948e3a18a3ca415890d691b306642fa89b28e07555c1cc839511b237d49178afd0e06313a46ec07f176923661ca968b072a5b7462748d79f1a0fe2464c1a70b0e4864380450d8a1a467c10b418f831e072a381c65b016a1c0461c8f270f8e3cba352c7031e2900ee352803b1261231e31c9502916f1a0462c48b3977655aa44ecc3915f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47e40b9924908922b4447892b115aa0e040be971518a11bd69d287a50f524e843c58d4314ba296c68789990abe0774222817315aa0384645947d0b0a1bd469544db968a301c26d8d0e8e1b2b3c5278a4b0abd189e3a088008aa71bdca3e450d82fa31fa250cdf9094213560eb864103e6220c43c85ef163212949be43bb8fd60eea235c1bd026601da1d8c5530a9e1354a0a436b84b21894114d3730799087e2c593f084271794950960682e31da42f786470c8216740e087790fb625c440686670e1a0ec40b8862683ff341460e8172827f1e84323948b033e047a088c5ef08d504264e282130c82126c10f81a70b6e042499a8a770fca08a4840857d17b204fc0ff81110426271410f85b702124cd43f28a77093608a4840857d17b204fc0ff8bd5042f1ecc304849b266a29dc11490810fca204c99f953f2a0621540b983a1202e0b6481a41ff97d232d40eb924b01c2540c63b413f94ee08a4569411188b2077430486592a7e15f492281ff111a2244440886525e228cc09f41098212048c4e2821f0b6e084c24d87e51a1a540c94d844507422a5c11a90b68213084c5698213138a087c08481fb0fca069c3d98e7b0b6e193c24d8a9326222054a81881b0e86114c0b9948d0d260ddc60281d71a1a0b6430b81011a6504260d387b31cf6123c5e4821b042e143408880270211087e109836b138a29dc10f8bd70fca18245fc86590afa54fca818c051a66170464d4bf9938a29dc114821315a52f5e3f28dac95a3075c8fc8aa3a55a3dd2529c7e50ffa1964b2b854702e603841d08fea94a34264426c35921490dc610f93ba86d7555c04a849b042627141b5817308920dc4602884d0c8247e4958924902fa23c43f28381092220546278a5118b10e061c08ce694a3173c2f1971486e302540b9844906e2084c1b589c50936190452881d723f2067c958845f111a49245eb817d0dda23c428e869326b23bdc3f888cd189e206c3fe87fb23fa1dcc3d892b9293659ac263948d2a1234cc2bf8d2894a3084c60243718fe21124109836b138a19045288a5319da30040eb91f92562117c4468891249205f444088bf11e23dd45688ccd06ee4d640c58c4b28ca029428e881b0ffa1fec8fe87b12572509cb358743291a1b5c69882d305a204046c983c706e2412228ec7851b950daeaab821302e635046118aa317f22a5c61281dd0892126c320809515a614740708753109e0b64645887f0b06161445e88df1a6634a4213921107b603e41b54c25842634325fcc173089227141098d0d093614740b982d91846068c10d821121492a8e6c78cdd08ba32d254bca9706fe0e146304a9795460ddc54b41e3831a078a4e2c213138a2d0a5efd48d0eae1e54b0949c597be084c5fc8c9d2516114c4e289791809271610985a9088a3e145f48773184a4af44e24c9da53a2f7a612c4db184a32d25fcd3c717bf084c5a18bf917be084ca6e884d193a25e46be4bdf97f2084c6db8bdf1952309444686ed1f0a1dcc0894db787fa4dd49cc4bf997f2084c6db4c9d8426111466e83fd193936de04a8cf11a192fe666b8bf89b07162c9e64d7d97be360c5f44bf997f2084c5a18d7d08a637e46024d7da5162fe41098095168613746024bf9a78e084c6d7849b17f235f26d9c64126524b0c05b4d7d891a1fc440b849b091a35f4b828d5b285204443d892289b5f343404a8cf11685363e22b845519512fe65fc823902a2356a5e4c7b3091e2f226bec239094535de83290d30b5a43723f7c8170fde5a426bad3110e6e4cc26b6d04325fe454a6b2c48d241d358ea4393309ab750a424685e32819355e80c907306b241ba6a9c699077935366a690c495eb0ce457a4d4d895e42da674c9af0675339e1fd84b099930dfc5e949dd88aa27725e3d48d0239277622e8cb293b34a7404a4213a74e084a4dac1d70c8207cc96392ba84270304109437187b60dc2109c9b50426339c6644213936a084c24d82390f4e50a459184450fca126caf2878b216e50fc1d049b58426277494e89b509b637e42318cb2936b084c4da89dd253a2f9c5e987e508ae27624eec9b5199126de5ff84db1a0d26d60c085ef093608e43d39429091233a404a424dabf6341a109c9dd040627745e389b50fca4a6c04a8b130f4e50a459184450f16084c44088bb11c250fc32092f102fa1e2c58992dd08a611143f281732c2e0b6421387f9074e1c9c126831e842723cc49e93592a522bf41099385166217342bf8d13166926d65e387e528c626d43c593850f9e173495c89b71a261a1c3ae4bc78f4e50a46a68bc7012935360c085ef19d306741fe94e3273233a443c8773196623d43f2845d031634f6a1f8172978f06bc2478bc7253618e43f7821907f20444b2d4d1382224a124eeccc9253a344c3f292dd08a62bbc4ecc6410bde276c4ec89dd13be2f9c5e993b303ba111443f88831322237c49087730ff21d040b9856103f61f7c3f091fd0d7a0702689d2dd08a637e4673c7e50f4e1e2c9c581fb0ba21f3c73d92b91376584a664d2dd09364dac24849b7936e584a655c07f0b0204fa4eac19513aa346c69e8cbd1992566c6554cc9999234f468d8bfd1956346c0eb86090cb21f942be8a05159a492c0708d169957207c69f449d9a7a32ac68d410d81fe1272084c21b1ce61734a3280a5034e4b44af781870212) (q (ReplayFast.packedGroup 6 0x59a2382c0310e711bd63d287048d93050c3f946c58296408a05bc641016d00ce01990008ccf06545ca46299046042201ac7b9006918560aa933e8a23183428845f38f125b9a2f8d6952ca9170606886288b631934a36457f85ea38222b0c34d2169157e23e96a28aa717ec63644e186c2480a250c5ef0b6111962c0894688b744e48248367235110b62ac83670e9d10ae0f48537263d109e40f81088777067c98591f8875349145ea80ff17f50e1e03f8f7a8363307c0b54109806a04240d889d486df1d0450341b1adea06c2086c74902190db632687b52c510b860ee82e1031509de26184c5187109ae6e789d4838347dcb0241b1806a118c01a8109032227520c4d1b922ce0d848264171836209dc1fb4035806a17cc0e0403582e200d408481c103122b345fe826b088a302a135d2310afa181ca9f8d2d0b825b7464841c182e248bc30380350abd05c608481c106da09ac410936b02e10db63d392a704d70f4c0e0ce0504d634da01dc45f152100d6084803b006a0704173c4d10f1248c4173832184964e1a173c9f30f121e344f141c199064dac99a80c11a7e2b349188b391a0602541fe819d03ba111422d87dd0f42234c1d381c1096223d443c932d0b2634920e0c78b159a0e1c1c28c450c4a05ca088c4ed245900d608481c1006902868268367237100d601d8109014200d49548170806b044456683d325ba123c04a8d0105ce00d466342e786fe331a050c10901420b9a18fd22128050b9eb7d81108077080c084803b038320840e08601136209ae4f98789254e1f3c3d487a5149613820f1c20b208507064108d36832f15d4013403b8212080c01d8111014205c69a9817d2cc24e04b2f8d430c7e343c6958b45012a4bc42f88952814319440f287eb014100ee954820307a634da01ad4630e864b7422987e5088a07741e98a41147628fc51e93a70f16540c0b887f902e60ff4393873505b2315447888f3117a237c44088bb06de0db42b0842706420c7c05d805b04d209ac3ef87e10c2a0e9c1d48035188624c401d930115161a6c8e4417187a62cda088c3d31a75042608481710942065c50286090222126c0f18495038211946688c0515a6343407d84452a7e58ca0f1c4a1093604440b88197140a10dc2be8bd903c611946688c0515a603ec0eb87d32b09078e250849b022204240b88197140a10dc2be8c0915ae0eec66a419782e22d0c088817108c23012088c4a1266a04440e081e307ae05c46868a5514ae065c5a141c1821205c46a24111894204240b893351a8a04445a1419798ce116c3ee81dd088a4ecc43f88df085a1c444c8842b0ed2220c490898f0c8217bc2d886a30c8e1de40e089710f3e199c40696b90d8a065c49441e382e236ba088c17108c204446028253012905ee0d383b302f609640f182e72a924b7c458809704ee520416583f720ce177c73f422984520f3a173c2e905ce1a4401487b52b2514363ca909a88cb11942338bd4822333c408844d583021352250c10902e2118e24d969c88c3060425043e1824a3fea1c0c31b1f650b5e16b837f070a318a16bca9906ee2a92046c6eb29fa0232088c6470bde16746d2819d02220ff43d084611b6621d443b8879124e12fc35188d1131e1bb4b3983e30d920f820b8c1090c8205c4231838126d6126c24a878b190621549d293a1012a2f2c16b87a90f4a1f6c2a991f9111a2204470850c8703118c1c081708abf126c9fb822e88c704240b8846304064cd43038c8326d6269404a4463a66a2d14641936b012a33c468743bb83ae1f4c9254381a45e126cb76822e82e304244e783811042273c0848171070219041dd8c8717fe1e2c04a91f9111a2204470936b0a1a341a1ddcc870e1a292c527838108ca19041dd8d070fba4e943d487a5133205cc44387528777183c5db8a4f1496157c386837f0776025424d8c4907460fec1348e8b293e44c20b8c109139e0e043208b3d030205c45ff89b72d5a324c26e8449080e02543c583b3192e18946244171967a292c5248a4d149e04244e783810f1605c404a825303f64e2c68387cf0c16349c47b8905189105c623287a102220ff46d2819d19e221d443b88791b6623444c786ed0d4659cc1f0826b02e10e06320857f180e118c1c08c071bf22d122bfc57f26d61bd22bfcd430c822d144ef809504a6343c9d9938b11021734305893d1a564b4c4be857f15aa344c69a49df99e24dac68749cf8212334c4108cca8fa7038464c450d83ba11143ee845b0a1a4bc21ddc3bb0f1651a439d91fd0e6a4c1c37887d2938b005c14349058dee1bc4a3e4553888a077464180950f16276c4ef899902e60e1442783fb0aa62ee23edcbe7144a28a43ed42d7a74a1e943d4878b25664e840c48c83012a4dac918849b14fa26ac4d68ab523f2266422287dd111a05cc9588905110205f416b81f5244e036c72095db139d26964e28a23088a33c44dc89bb0f1626940b98d8d0e7a50ca4d2ccf1137226ec0ee84610c820e1442783fb0fa21f3c4d28afc944711843d086470b3a2c8c5118a270bde04441fe8da5033a21d443b88791b6623444c789270dda1a8c1f096730d931b240b849c594c233c455a4855a74a1e943d48c83012a062499a8a5d14b6301c56a87db93322b440b94381a74a1e943d48c87012a1e2c959860f14ba296c603899908be) (ReplayFast.packedGroup 6 0x29424a8e7b0fca23345ef958283e7190408485ed257607cc44088f30f8612c224ac05f2a6a00d42508495072e0964762918d28ea5762250c05f006a126c349449583ae017c6978d07192e1d8c080861e87cb00d402f83e48813075c0bd81a700be042401a938113aa19046d89535092a1024624449580be55540848035096223cc44081f302fa2f1438095fd23690f9624d8c36875b017c5674267a2e6473c1ab9146807707d4269817b075a1254052805f194a025402f81090f3a0ffc0cf91f90076223c1b988d507ca099c7629560892b025402f955500750eb602f8aa9207a00ea0fac3ad03ea111402f8d0683eb134c1d6805f09aa07d4a9a87b30fca017c01a849b26221d0c2508c5b112222fc68386931ed6345a0fac1f5075a017c24d8123046a260c24a90d089ab07d402f849b024608d42488bcb21a1134e02f81f517fd128607d8cca875b3a240fa805f0936048c11a817b006a43141d681a71b625a721d6c3ad0211124e7af8125208507d631481f488bb126c22e44898e1e0164363835b08c709c4456874c88bb1a4c16c8d06884f115422e8cb084371b8469341f583ea05ec0bf84270436122410d844902120eb4862442782fe07d49e3810900be0bd4224842709360e841d6918688bf553c804443b8d92031ca6882ca884f0ddc1c28a9e87eb1b8404082b2877709641664243a78e05fa10bd1af07ea43120ffc00f0a6d07d651a817f80be00d4231417b80be04244118b3c80bf042440f81ff006a085c4ea846102f6085c02f8a0503ae05fc0b98b23168a26e44dd84590fca07d404a81fb2b062c4cb0b874305b2185c0808bdf166907d6084821700be28140bd8b231a0a585c269417faaae2d120bdc109103e595c682817b042e017c502817f2c2e00ea0bfc095253a2d120bdc1ff006a085c26a89d480bf042440f821703ae07e424d805f02f61f9421b81f50f662a842be858b02fe567456541f5842e07e424d843703fe2b3408485ed0b3a192404a879d23f2067c447886902ff48342c58ac709c62b2a0bdcad500bf017c10b81f9093610dc3f2857d042e075ca81858b02e6038462b924b1985017e0bd87f300be05ec10b81d703f207fc08480350936275426d8d0f0c82182422c817f02e60e1407087530f3e22143e1843710ca26d42be87ed028105fe10b817b00be343c22c81f903fe00d44ea84db034e18240eb849b086e15f452e8a5b03f2192ca8187410b1618c43ec87e91002245c69a95a50aba1ed495088e12bda0fda01dc10907fe00ea02fc21703f2126c21384370afa05ec0eb864903fe042401a89d5012a3e142ce85ed0c821e741ff91f908be0eec0cf8773111a223c12188810dda24dc46a88690b6616bc3e483e500be05fc34c84f71f92492c0fa8cb2884f025410b81f902f6337c08483ff0fe6126c24991ae86d722340f6943682f704241b5817b084e0eb20bdc10906d6102c20487eb042e075c0fc81ff006a126c21d929d13aa2d1452d8a5d18a219041d981fb0c1245a4669817b1de62a8c0b9443b82120dac1d6c3ff01290dae1d6836b084f4a7456a436b83fe0eb45668641021217b410b81d7012a1e748fc845f07762a844469249074e4e0c37688f106d62a121d6c3ad0c121fac32c87fd2cae05cc68280e10a8e3fea1d6c3ad03fe00d44ea821714c22b5426e89d8875b126c10b81f9045e07fc01a89d50fd6075c23083ad260a1e543c293270b9e26e44dd8b4511d2523459a89191661085e213821685af0dfc60b4217842e28143ef81dd088a16d410b8599006a19cc16b81ff13aa048c329810917ee2bbc20584a126ae2644351843b0a06165c8e247df85ae16d40ff803513aa04245f38aef253a4c14205878d925a02522dacc0705af037410bc7df05ae1e342da82d70fbe1e3499a87f90fc2332410b8bd28fc307fc01a87df05ae1fe422281dd13aa19043c693350fca04245e58cc90fc202523fcc2d70fbe1e3499a8be68f1b1e343fc93c714f91fe63fc878d03fe00d44ea880d14c11fe63c68ab48f3f0e14427478d8f3e11140ff803513aa04243fc928b278e114c664878d15dd1fe60ff803513aa1fe4406ccf101291fe60ee844503fe00d44ea86410fca042491a809513ba1f861ff884f1a2d1e7e3cf93c717cd1e7e0ff803513aa533c084879f16464e6404a479f87fe58da16bc7f90fbe07fc01a89d50fc205cc68282d70f3e0384406479f82122ae4552879f14c91f863ef87e0901b19040848d0f19a62d140ee84570816214a3f0c1ff006a27543a088010ee61f843f9c4451a1d1f866878c7916891f7e3ef87f30fc220323f9c49b0fe618243fc85b52cae341452947f9a66a301a3f9c7f90fbe1fcc6db8094901b1fac08487fb0ee61fcc2059399012a1fe694e8253180d1fce5778cd716891f863f08371199216d23f0cad506fe334a3efc1ff006a27523edca0d1c710dae0c5836b02e51f4eb6980948a6f14dca37479f88ae1e362058b7683ff4e040ff45b5a66a29f20e0d3ab038107fe21385fd27ee38046e78d0f088a1e5c97b8d2b0f1a04242fd840b0bfa4bcc26385bb02fa2b5403f81bb10ee21ec440890d03fe07bc3a080db0b6a360c2be92a51a691e360848e010f190db6299836d28411e3640f8b448ef31b1cb6c4749851e35ca39ccafb1b711c4605d883889431904250470d853a))) (q (ReplayFast.packedGroup 6 0x264e6469420932308cc85b498fa2fa5a724c1c28f1ebd124e2498fea92fb464c14d918690971b2c10a478d825a410a1bdc84b0ffa1f941bd878c92e32da45ae4969815608c24a9c1c9038a17924a3c24504920cea49bcb6716ba208c5b1493184921c7c5e149298d964a7a493c1571a9502ce00b800f0165031609b80c492330cec38f907719d114ee16984b70a7612f2151c2a305160a5c88e42a3a1d20a8c8a3478f9b7a09943c787ce86f748343af8ef50b164f440c142d785ae0decb4f837d15810b5e54282d71869245e8b883432289241694e954091ef0bd4176446d88da11e45f348f3848a1f3c47987d491eb1abc41648f38d721c72478c38102e520be80b882e91d323a481c8343205d23a61a38992826f04dc098900691bf20ac794461f8c3e3dec0978f0e91bb0b3436b90ba8fe71fcc810417f82fe0b52425cd8d10951ca6372940f0e51212e5d4884b1749234e5168a5d1042293a466c0452b9506ae0d583f68d8f2d2c2228a6a88c71b1c231478d9b1a1e3245fc7a904291e363908ba910962e949068df5173a2b8c10f8ba10f1a08b41128a71121e2d4a10fc21f0b9a54fa425c81d109522f6005820b069120d608c80691069096e122920f102e06b412d967c8f3f03443cf48bb84f21262044c02d011122b6806834f1fa5221e36e9214815b0344af3406380c602b40e284bc909f00246cc47219732213c5d4434d8e42452c1a6905a8ef34c44b4e44f789ee3dfc7c081a51ef23d1c383869f0ef225a42104885a9965a72062cf09026a031227bc131201a402c27b8fd2825704ac78481271e1d0cf619e89a0834b0694784412b825604c47ce487d82623e022b3c64d0ace10d4b484855a56e4c1c3ea85cd0db9019e05880b50c1e019a429c81d1755213e40f884ba2fa2eaa157c2af052a451a034c069023120e61498f6c85570aac89e4833959e2b4c40e8ad4905704dc86a4237841608da406cf531f023d1c1a1838b118a230445392832d611fe63bd834f24c91fce0958f288fdb1fb47be82ab23691fb615782ad1ed91f860dc901a86932dd41a4834720b51f7e8c982a7230d1f4e149910e85430a8479d82af22390a8615182a11ef91f264fd82a105163d1a3cfc20b2bcd1e3625e8d4d17311d8e3e391b88e9b1a9c01f84cd2c5620aa390c34f06aa40ba356c8130cf71b641434649a3ce44848ed823d8a0608f2314ca791149187e09b812b20a918760a284bc89ef1c1c27b461994e22dfc1bf8b988c2f416c60990588b6f1c843fe45b58e260c9c2d1c96b0fd621122ccc3230e3e29a22aec71f0a1900ae015890a8a73488c36882bf048e1aa438c876d1cca359c1e0d2b707810c7e78e86890d0e19fc33b87231c1a051c12480cb074210d418f84b901ee00348bd450d864a52ca26cc06109b1135629084d489fb1b5c38f9251196e0a1c94e875a89f70f7455344f78ef622b43bc44dd8a7218ec438875a89b71ad4198877489b3053c05844d58d960b1c9e044d394ce2b6403f8b5e896329c45ce807f15c50dee24d837b2d3d12862b69228892b0104a2e446185be4faa1d2c2f507491176390969088af01f446e4449889232e407d81011579112653d8bed01fe2f3a222c0fb01fa2dea213c719106648ec1794339867232dc4198d6e88133e7c7da85ad1f750eb648a96008703001486c43419ff60b86887830122cd07ce86c8381211506c67fd910f063646da0c5c04110f905fe02090b88213388c109405f8b1a14ccb01934480774484806830122ed00d601d81f3033206c4084840b00be00d424d82e102fe1f943d98173102a114ca44924911e2062c34942e185c2017c01d81b5093607cc0fc82330212102c5e58491218d0b8601d803503e6118413541f383e6042402f882317fd07ce084805f06820424411805f05c2332c0d881730212208c01d85fb0816017c01a817f075a062c47888f508ba025468388792886538c6ce81f313aa05f430c861d195a1e5c41f85bd0aa6150c4b58d270ce613ec27e9180875b109c22b8cd885c306c4611817e83e7115c17041b18c5206c20e0c4d90bfe4f4c0e041b18076017c01a849b036211844ea932b0fca5a720d8c1b103e5090e86d835b214906c612181b086834f1cb4c41f58546422a0d8c095021200ec0d8805f006a33c44ea81912d3106c601d81090816017c01a882302fe1f9499589d508c21e3440088cd1496341c5ff873d0e6e4cc4a14403b8c5200ea0bdc5330b1a043c0d8403b8212207c01d415d9ebe4644280918e80770eb401d844503ea05ec02f8035081205740d387b31cf616dc5598c7314420e5c24a415d8076111402f8d07081207d401d805f08920424567815d07fe57fc635415d80be07d42698acf00760eb4204817b194a14742248173014a0e5c12c8ec52d2a0b544e8951b0da200748fb833906820ba4348850d0d5a113c8de90c71ede413c8e1884b02ba46fa204c3ad007611140bd805f081216dc683440989a6017c0848c2103ae332c3e98c48875b017c6a141f380be2ffa01dc1f502f6017c01a803b034e134c0bf87b3075a10240528e7b03e60dccab082591b620b5424a84c30b46269c33d4495814a3b1413c825905aa07ec04991f7068232dc0748677030e0f96adb86fa83e70eb4204817b006a4e044ea83e503ae017ca9a81f302fa56dc0fd81a70f66) (q (ReplayFast.packedGroup 6 0x4148a48295041e1c0428d91430d3e13cc72b8e55226644f414f90e9008a1abcaed88f50a460bd48a58fd3084223fc3b74105841e04144be8297052646d2082c2950a42083c37e82931b1a576cad886af008a23d4a6188851d7246dc29184b7097a46e48d9833d1ff61b14082904c8dfb083c8ca82950a421bf419e8feb1b1a221447a94c30b82465c8c8810520851bf61078e91052a1484aed95b10d5e01146c6852280cf1f2c3e680668a47221438086fd097a148ca63815700c50a2e145910080cf2594033483985ea03da14ac20f10720aaa131c263052e0a547be42aba2660aac7a34839841e16aa3e9c953216d16ae2d58295107116ae7af8299230d1486107828b0fa64402145c28d0516461a28bc7c913064402044c059011114563ba86b91001083e8be820e89b32ff41cf44d5808a1354290859b016213649b245138eea576c35c87ce841f16ac633820f1002144c64c83232a0650c43cb878b24fa2ff42c485170a2a1d7c5df89df193712cc4714c998a26083c92f8a55a8621ff2289c8010b56319c107833f049229541cc95032cae594c3f4943105e6003c64c8f4315562ff43c4930709be144c28a87d49933145cb5e4a5582e6083c2d58a55073d325e7948c939f6604cc86a45ab841e16ac645c38f2a0516ae10785ab191532464048cd29917083c19f8c838e46153a63fd08b21320a348624bfb8e461d7c94f85dd17f531de1b2836312ee17745324c6d87b6430a635c6010c1649f2633c8010f16263a631c03515c53186a8186350a9e154428b8047187202c232ac1510ca92fe67e98f4702664512107c20f064a270ea238e2e905b0e64478420f841e03cc4164937986a00d45b2482d96f6083a273cd1d006a2e92107c93700820e7c1d1832f191a20b406389c32d5251747fb957b0ffa139caab858927e21834708820f0c621fa45fc94c70eb520b61cf955710020e7c1d1832f0f1620b41ae8bbe905b2fe43558bbf105a0e3249bc39f065e0e8c4008aab0f162ff246dc8db126d25c64b888db806a30d2454c05907ba09b4454841191b6104262cd453100100ae3649485049e2da4026802a98af01bc91c4c39a6ca166a5dbcc392a5a17745db4bfd97fa22224e2c6d9138a0baa628c6d72b7231441414c559f061f5430580b498a3005c94e87609887469c7fc831b22152ede2408bb714c930e69208e0d149930ce72a8eb907b63aaa612d4e905a1308685f8eb88f0f1e1c6ae838d1412215260ecd5d071a2824545471b8dae467cadc8283090a1ecc03888150c6a1c6c7eb4c1382b201047e54c0badbe46ca181d07520da0c0c83f4c09a2ce46dc181910e97fb12cc3814bfb8daa15d25fcc4b305221c0a5fbd12528560b4252dca4b1456208452d4aab97ee2aac89e4bf797ee0a3cb70910e97ef3cec1468f6c97db01ac3a8495792ae0d724fdc533221926ee4dd835c92af12cc3dd41a1a52e06823b1cf5306ae3dda373cb95136a1a6c281890b1206255c37386eb0d7e1d8a4f0cf5313f63e02015cb95147a26d434d86c10a0600aa148c9e1052246d4146911c97bf443c147913c97b34484181917697af476c8a1836720a52f5633a8282979f3dec78481291e1d2f2e8f5914906ca47420c2c7c7030928865108f808d6f01ac35b49b5936a47625e4c35d178b12cc32a4bc3a3ca45cc184900896bf2f0c8eb85051ef10d761ae8b5e978713fc2808f7c97772eec89e4bb786c6295a388d1e5223a1c44804469b8d2a1a6c88f4b9593c64792528ca5120412dee0ad88f096ef00046e283591ca92dd678783591ea50d761ae902f06ae40e21aec36306ba44b25b4cf3b1efe0c0c7a94b5fa0a245041ac916c96bb43d4874835920510a4614889e0969726c48ef4b39a2e60d7c8e74b379efe3e044b78f7c96332c6488e8f3b0562443a58ccb19054a0a9c7be4b19a36a0aa47b64ad7a3ce45cc1b0905695a345b488b830323a10a4614d8291221d273e4e78fd295970a0413f8675001a099255ed00d1fa60d6c7ed4ab3871a2aa64ef906704852a8e8ec9005061245ba548cf7d2c7e415a544ca8915212a7e7d9829d21152a5e54c8a97052244841b291169533479c1b291ce952f2a5c1b29121053a403254bd117053a400a174c97b04fe0a04174966b0cea557a549c6bf14452a464e789dd14f20a76360869b0dca5444853424f853a093a544c9dd052229e68f3836720ad1fbe90787ee94ef295c25981f294cb41647ce831b2051295e88b91d10636400a52ac16703e5294e13f8281002e567a526c9cf13ba0c6c8f5836720b12926409966b2ce1205e9079671102d290683381f28b7f16fc6194a3f93b2452251ec9a52291278e88e830322e50a764f18291053a3cea51dca2720b128ce1b09058944f40a4181903894471a6c15495910e0928867a98f8f1e1d281e7a98f8106c23c3a4fdc35b1e8d278e88e8f7d051e451a121c2432131277e4f189df22960d5c8bb49e3a2da474c1ad914093c3451c87482a72279277e1b2835f225927768908367205127667e9831b21d1273e80683671f390cfe19f89e0937712cc1c049b7a28a3d1c096902e871b0e348a5912d06c240ba1c6c9b7071a0d6c82d49b7a2ee0d9c81c49b5a2320c0c8b749b1a2e20c0c88d49a7a3c20d9c82a49a5a1d20c0c89649a18fce1aac5444999854a0a347af95bd2265) (ReplayFast.packedGroup 6 0x47742598545239e475c1ee869f0c5209b24ffc39502e60a245ca8a270d2a30244ddc05b11471f1c4dd87a284a3094419783a084a300cc12881049133555cb4d42518512228c36086950742178417a8b5d17761f1c372895111320942451c289172a45cc82b88a32239277602c86c520ce43124c9d06721ad1ca63e387288a4314847bb497d9ff210c4801496587b63da222dc3db08b624a61e3880090c73df47878f6d1f021a5402d87c70c2f0d9c3d144fb851215bc18184dd82e6299402d869b0d821f1c3d186e518ee29344a78a572a5a49fc21893e107b6310a104c2091ff5129678483091ea50c7e3e3954f04130c248b341859efa3d4c78781851ed9030e8da86c3236100ce08282c50066030c1cb8173147e056c84c40c380660414164820901860c7c1d08325094a073c5fc86fc894b0c7c10481050066030c1d0832505ea25f48a4431f820a00cc16290e905923d1c8a48289134a218c8964209820a00cc162839502e628fc4e18a3c8187041416480331e8e40bc061875102e60c9430b8fd281870b247a3902f058a43a40189149051226948968ebf0186225c44f928310923e3cadf914b06ba1b2c7a3902f00ae395437e89b709ba4262019c10505920b140198f7f236e082419f900b063e05cc1ca839712522594365929f2a82073c94e91df0266436483391d1094a13ea4b2c10500660b247bf82c504120cfc805831f02e60e541cb8929049243648338bcb141627743494929a0b2185e09286fc863f0414162820900660c7c1cd861702a2436230bc33f236e0bd42f08c77149a4744365929f2a5a10c480b816f18850c7e17a8105058a082419f82490066402c1648f7f063e3c7439186770cfe1a2430b47d38966436230bcedd1dbe264a18fc2c5067e2994092875115420bd45268bb7125108260198105058a08240b98395064a45d418f9059070317841ab91d120ce436218fd11f0512228a104c105059200cc7bf82c5223e00c48db8edd1dbe0a2417a8209101601348ec86a72d66225c44f927f1206133428091df063e0e048ba8cc523d5082601982090943056c86c42098066416417a8105236e0b247bf82c505121d444e1849b22ea0d6466587bb09661f4c56841cf8d961282042ca9d006a29aa019c105006605cc1cb839505920b141448085067e1bf430b896512fa1b2c94f954109421fc46499067047208d41028209284e10f42e781cf079220024bec2c502e60e5419f824912fa419c3f7969d11a6277637886f713074eaca81497d8512436c7d9908b0e0e3e424b2cf3b1e121dbeb6d88a1107a1a8439946178dfa0cfc12485e102e60414144876f11ea185c365929f245215a44ab8239046a068c73f8ca30ec2003c01187491315255e7d981252041185e4ee89cf024a185a47ac8f5200e049482a48f5826604b47ce476f8bc23c3c1b383631f023ddc365929f0e93203ca814085820a00cc0b98395064a02143b780f902e60c941ca85e1072e0b141b9828911ea419c11a821711fe43d48b686a118be0f744508749107a291247fc3570e121cac88b4217ab2e0d5c10b48f5851222a684590a510c71c24395476f8bc20b243b1c7630a43419c7944085820a00cc0b98395072e0c9414986cb0bc20b24162828916ba0d745bb808516ea01640188c5f113e21243b784ddaad208e411a81b5040e022c279859b0aca15a426e40858d4205cc1ca85e105920b1414485210062317c44f88a1109220f4042905506b245c2042c05902e60e542f0839705121dbc11c81b5010a04b4426c72d0e1240e23b7c84d204117865bf80351975148679d8f0f1ea61a84384896724e90a4e55987bc80670414019829286370bd44204293858a0c0c19f82f505261b2c94f952d202e02541ed83dd188610c452b4303a21e0c6c7fd4293858a0b242908059051225dc1498a5714820b14526876f16fe1ef407084b31f6509565b4855d1f0100ce17a810505920b14144803302be095440580490bc201641c083031c1a0e8460d8ee708fe0c7c77082931d9d0c0e162830318110e060af856d093d0c0e18181b905ea0e84773838120ce08744ef8b128bc30bd46b48d6b063e2da212ac03302be151408282c9058a0a2412a85e10aba30243a8849b070212cc1ae8ad119961f4e1ee88a9194e4cdc4ff475185ea0e822f0c10505120b14164803302be151412a82f513861782362d1b9052646ba2f0c05905ea041416282890f760e842598ad105262f6212acf3b16d23de478786a10aba00fc12a8f8080670bd408282c9058a0a2436280590fa603e40a3880b001a013402480331c1a1d441d08ee71b6a11fc25c855d00b24fc4a9085e10bbe0fe404a886307ba41f48e581b9166214048e64863842e0a4c8dc403398122d2c4da83030a0200cc50e88628fa7041416282c90d8a1f4c2ae8b4b147604b447a839b12ae2a8247ac7bb02b61bf23e9c105058a0b2436282f513861f4a474c12d0ede0d9c1d0815b21b51f4e5a58a3b071a04b43b7c7bd07362a8237eca71006a2b02362c2f513862da21b2c3651eed148e5208a568a433cec18d8f08884323a450b429fa32a44cc8c991872086454c0c2c69503090a5674a8e910fa504160828d8d05290a5e3e38a22852b45f4b4642938e0e20241b28462841f49ac88d4105841e04148998293228e0ab489e42939b1a)))) (q (q (ReplayFast.packedGroup 6 0x259c82c90572b7e1b04003827084a345cc16e9038842f569440041b180560b4c082418580560b3408240a19ac6204a04bc78d232100ce082802b059500b63f990b680570414019802b2292451c0168395073605cc04b8fd313b20c24161912d1e8e44f43e380a101c204944e49099205e12cc06885dd2282096c8a588091755028689e8f4715a61f3c1e590710372298491385e32249025e082802d072a05cc1cd80330056451c8a48289012e2694161804b04da3d1c89e9485004603243e380a1136e15148a180a38a06171448540a1a05e451c72b8aa115a6224c1c6914318d623ca016c0330056451c400913d0f8e1e2c386402b814604140158397030a00b40aa8c82805b041401580a3030a0e6c2f08249072e048c019828903620b0c01691e520b23dfc8db83670f8e47ac38688930e3e52f43e791d900461ae46358a82805b0414019802b02460e6c1cb80a3030a06c416185e10e460a2405095692a5a085c04a82510d2a099c016829d0f8e0f741ed870d23420f1c3e7429da09a0d8c8d7402d88a610c414e87c707b61c344be90490f9e00b44498b8323461e441ec429d9d7210d2133cf6d089a0f742188f7684a3415c8da836307b6473c21891a4842f4e8461b40a18bc204141448a79139e02844318695005a1f1c5c1870d09e6140c3e78bd70f1249f20d8c173051215bc26e81b0830b0e6c2f0839702b2051c0af815b0aba269c79488e92041028e082802b072e05cc1cd812300660a242f08079067e0b0c32a817317860cfc5ba8bbb0f8e1c343e786b907962f440dc808d09e6140c55180530f22137a03cc39716f500ae0828033005601e404b839502e6028c2ee8e0d2482099c10b91b7201609445e5843108fa061210bc2c3072a38342ee81730512085c14e86c10d2a116c1b280590d8a1f1c372894f24fe4f841ee83db1252468222dc2c3072a17747068289096610c423e8095089a31b44ee444d92ca3db214ed1b5153210c423e816f2349085e12890090d2a085a133c3951c1a1774068817312ee099c63b8a5708fe3092133ccd31012148a051c105006600ac03c8097072a05cc051900b20b209441b3836323d64744a96843108fa46dc0c2c16f234d028e0828033005601e404b839502e6092414480a305860614360869504ce52f4a96802301aa085c14e8059089a00b422d84fb024a413482887c707ba1b9493c93e089f700b4ab48289170613cc28184fb06c641341ee8a8f012913ee25c91af23961f1c35d927d15a61c74953445baa5a12cc23f847d0902255c04a8bfb159e29c45c18a7d0afa141c679444d9f3a3fec1b1900312fa11f40b7429d9eda3c3c1b18f77086211f40b78f68842f094410b80591e11099e34a86c102e6218c02c821701421f1c372894f24fe116c9f0421784a2553c3d141858e4605cc76c8edb20ae40241288a7906c654b421a91ce81470e5427d8172812f032c915826d00820b4203cc02b00660414144821707420bd4191807923ca402c88f829d030a5a6a03cc02b012e0e8419182f50bc2085c01981050512099c226862920ce08e405580a30a1601e40c2969c80f355045fb80790f524a7a285c7ef2d362a5a226c105006600ac1d0832305a10d967948f8120ce0d92133c3a106460bd414490090ede447204bc217005600cc08283a10646179437e85e107420c8c22682f504920a242ff8629047208d40e280970146099c4c5850b00461d82133c2670e925a72133d1250f52099a386c721006a347a314ca9f0f8e43122ffca890f8e02822f2c2d1020911361448ed91db6415c8048a790e22435c092836323ba08e411a8f7d239e02ac0d181c90b3615a42f286d304cf204494f421780560c941d04185aaae0e82015c10500560cfc1618033051206141ca8173042e45d4805825106ae1f4c8e8425196fe0384550421797861b04252831f04121a54372894f24fe55fc1ee8bc5202106160c282670dfa0614082802b067e0b0c019828907420bd42f08aa904a21b043b1821720ce0e04aab8c3087030e041ab8fdb026645c21c0d1cd0266400a10bc695218a42943e3870908990616082802b067e0b0c0c29175201641647bf812506b22a820c2c02b0066041410b839502e62f0c19f82c30512061418f869500b22f243d14217820a00ac19f82c30dfa085c8059059024a3dfa10bc6fd020a00ac19f82c300660a240c283a105ea1784b808bbb0d821a543e386e512a224e4426812501870d647ed402b8066041406180c704da085c1ca802a842f030c10b8267870245d210bc1050066030c13380c704da03e406d83730dfa00ac2f084e7042e15f42a2813d10ca2504a948aa90ada166c08d945f0c1617fc4ea8720842f178417a80c704da1a6c14482170c5222a483388ff21ea45c462f95110e19085e2f080f906e60a247fb82f50d82085c3e3885f8dca254449c87328c531d8c2f0402b805605ca136c32f29a1099e2f082519326099a061c033020a0a2406191e522ea41643608359249a229447e8251072a09b41618f7f121647642a291df025a2a82136c17323ca1a6c82c89bb236d09468ba83590bc1030e0198105051209441ca817313fe0b0c0c2805904da1a544518695209a2eec8b380c310be151428291b284db00cc082825113fe0b0c0c2828922e6415cb8091b50e120164550812d21ae) (q (ReplayFast.packedGroup 6 0x3dfc1d0839f030a0a2415b8c0923ca1f1c08290591016013405191d8820b00cc00380e7074206148f2839f056e05cc08186d7050e30243e3828909360f5c78d8f7f020a15148ec890b08222402082d1e523be1414096838b0a6a2b1a073c173006645d400391eb073e0a2415f82b7057a47946048f7f0d7e1a6c3e386e70dca1514026894f23be202c49984e120b101e615391b680cf019c0734033800e01e408280330736057c1c74033800e00cc15b832f04d900ce0038105006601e412a8395071e151400383952b720bd478d827316322ff49d1855711390e3e36b82830e3627ec3af4255800e041478d8743006605cc1cf825513c60a2460487c7014626d42a2804d071e202c513438f93c626c4096850507160684563410580f204140ad882c820b001c08282b718b10416003803300f204141ca838f1c36304cade95bb0c1a0ef60d386db0db230643fe438f80f2001c019810516320ce61ca8d8d17f904160b9810516d20af41cf410582e60e7c14486e70a8a0134405810484db09b46ac801717a901e6019800700f23c6c19c815b071e0e5c478438f926e0e7419781b7836e3ca219cc0790742001c36b82472aae234c16fcef504290a5e810812d21a909ce78d8f531e761c24350872d12be495c58c961a80f300cc00381cf056e0af403c814707421ef417a81a504e6435c86d908b218a1afc14b427380d608e483381b104a34f8cb4e41b1a7463e0c14341a59ea606c47c040798066073c03c8033000e073c15e82b705121bf41d087bd05ea281c1288545034a1922128c1a520b604b48f041cf839e05641d141cf926e0e8c0a3815b073a1ef41978a07036f112c86b41b186be14820d2c70703620d8482b81a5205106c687a9173034b0aa43954033800e00cc05d8185857e3e34adc93371dea1d7c9088842823f09dc44d410597b2289c4d89639025a3582081c00d10cd00ce00382bf0da256f400382bf006624dc63e8007057e0e8c0ad908b054a431205dc00700b73e3413b86d100b3091c44d4033800e0afc1d1815b1e5100ae17a839c800f36340039149005644cc1bd8035020a0a244c78033067a3f4c18a8059228e1a5402d913d0b821f1c8178c41118a230c6b8893908a1016e0038105005600cc1698059a29244cc7e983151ece0dec01a8289058e3d1c09880588067263c003914900560dec01a8105051200cc19c80bb097a055c184836500b502ee19c818480b744cc89682fd205e1084a6b8d9680b30e4c461893904a1001e015800718ce01640e781b080b3319c0158105034a001c19e82d30de2016402d954125824a7a02dc1050056251c0d881a518ce12f4169805902a61bdc3788afb042901660d2810518ce00ac16986f1096e06c40918007067a0dec14480bb00b6016205dc6f1253e4b043b080231261016e01a805a80b305ac2298123067a3a4c74791951ebe461c7f5904300b2465c2c6922880b302ec02c83672aea1c1c455874f08c6212442e855b100a022460681030bf206dc08f94f6834b06c4015800718ce06940e7c4bd02c6073a0d2c02b020a069416942678ffa511c22e41a58056319c00381b1097a06940a981ce84a31cbc3328732839f0e3c3fe41a5820a00ac003833d036205ac139812306f600d4144826700b709c41a681a50722231445381cf00b615841284267a32a3d7c8218267232d09ce36592430b1e48a2133c05905120d9c3838bb108c5073e78787f920b506c6633802b020a12dc0038f67067a0dec14481cf058e17041ec8267077a0414015894718ce001c19e81b1039e3d9c02282c7096e17041ec87cf0d7212f44d682df04e608c445f912484e7002c139834c85bf04140158c67000e0cf40d881cf1ece0b1c25b85c107b226b425e8bbd01561ea41188931069a002a139c21d08fe0b7c05741cf98ce00ac08281b1096e12f4003894705a61bc437b81cf0416425410a41cf928e04ac4d68214836300ac003833d18ce073c2e081b0839f073c015800718ce0dec0828289096e0e2c1ec827304cd0f661449195230e464c82183d90f8e1a5402d8617232d0f6619e8289232a461c8c990430d821f1c34a805b0dca253c93f93e107b6461421894712a5906c60e781b084e7049c070905720b2413436087c70d2a217a0e7c02b000e3d9c19e8c67020a0b1c25e84b7071604ac473855507b203140e7858909ee490c139867f0acd0f661bd8feb077b0384a388172825704ac2494365818e14ea003cd8d18ce00ac1bd8035020a0a240198339030a12f40ab8309000e061401584bd02ae0c24364842122fa2efa19cc03318ce00ac08282c70676032c02084bd02ae03dc16380a1991a1ff4b2b86310c560ce2019c02b020a0b4c1b28c6700562be41b28c670056251c01986af097a051407989c3077a10843fe84c1134202821b2c02b020a0b4c0198309020a00cc12c8364877b54343fe438ba2fa20ca1b2c02b020a1abc4a394d10876008c210884b01432efc3f280a0800f0bd4076853b000d0c26065832929a10b0e31d843501aa1d8214fcabf22fa597214ec4210bc1069618a81a523d649fc1a7951884e322b44b0827084a309448f541a584e2069418a877b23d509c6784877b2019099e804900b1f3a553c34a83bc84b740247ce954f1aa509464378270800f108414f838b118a2304453928304a2) (ReplayFast.packedGroup 6 0x91c19e84bd028a2efc6ae81c50dae085208fc6b92d1a016c6ac8927041104166c6803118ce0cec08284b7090216dc674410580623d9c633802d000e041408f8caf0979047e0038031067654ac633802d1ece091c36884bd028a047a082d68d00b602ee5bc823c805b45f46c6802c80b3003402295b3041100b60188007005a0cf40c28f671066016415c812b097a1e7c25b40598062001c016833d1ece0dec4198bbf2d1a0df474a8e911fd603840b98c8b2cae540c082845d025500b60188007048e02ec02c86d703c600b418481a5096e12140e793ea834b00c4003802d06f600d440086b9145a016436b81a4805b078c02c803106f600d4003833b09fa032c9ed8761009a019403885331ab615d448c904b005a0a7a0f1c00700b21b5c1238ef50eb61a2410a405981b600c41bd800718ce078c9208819012a016418484bd096e090424381c5199632cc5e9863f03ba268ca2641e398ce00c40038059061212f425b8241042e07161a48d6c80b3319c018833b138602ec25b81c500b242ec23e92d90ff90166018833b18ce270c00384b7097a090413b8059038b19fcb2b89ae817700c400381c5017656e48fd8007038a1b5c141801d048e0b7a05dc007038a1b5c14180bb020507160f181c5061200c400384bd096e09046c6826d103227c2136cbbf2d1a20cc1be8d6c848301ac10594ac84131fb48c9918705623d7a0f1c1c5061200c410482d70f7a465c8a990b706c2078c11a41c58062001c19d81c5048209b40188d8d04a109b6920881905d238ba128cbbf2d1a20cc1be87df2201090600382470da25b1c08f423d854244047af82a9232508266c68250838b00c41bd8035145a30d419d80cb000e091c1048b191f8e3e1c03280412796071471c8235005207242d393ed2a3e0efc1f593a30ef10826018837b006a30d400386d105ae44044cc9186839f007408182e30429042608482411d21025e7af9043230e463c8c987c71125015e30f80971ebd013648281f68067255c7944031800e00cc01886d7253e555c4174031800e013415e82bf051200cc9378057072e05cc0e789770ade1afc34d8031000e00cc9378057009a0e5c0b982bf039e15bc34d89770d7e0a2418187070e51073e00380330a1a1a2433f8677034b091c10a4057800e013415f82bd051200cc93781a5072a05cc4e189770ade1a6c35f80570063447c8db8f7f0062438a02bc007006649bc02681a5072a05cc15f89c312ee15bc35f869b05120c0c38387c70dca253c49981cf14ca015c40185bf102e121c3a58555248d073e0b989731c1a2fb423e855514ae20243a54057800e00cc0268395138605cc937805714c906961d080bbaaae0612058c8f5179d01e636895b300e2315a026c0070066013436b8c51253d013602680bb00f20e6449b800700660c949378b1902ca322a03cc00700660e8c03c956f015a4a3406881af0cfe157c1794079800e00cc1d18339064a49bc6308b1880b71b44a9d404d800e00cc9378fcf02e60e745298819009a29944bb805794ee0da4648404d938600ce0038033067e0adc03c8057009a016c8f2803322ea001c19f82b701623dfc0e78399034a24da0e7c04d000e00cc19f917500ae016c8f280b11efe0adc1d181a5067102c68f58edd1dbe0adcadd95bd01620e640a68a330f7902c60228065119a569c0584057800e00cc19f82b7039e1b5cadc8283073e0e74006805704c9073e0b98033000e0cfc15b925f1546013402d91e522ea47ac565839f073a20640458f7f0a06085c1b082d906be4164808815508fa14a467e405b809a3b7476f800700660cfc15b86d10a5e19b4305805b2b7256cc3d5806f0425069615891b6820b01944668045020a02c2026c007009a00cc19f82b700f31b5c141801d048e200435c821480af3bd438d8485279d01360038033067e0adc03c81a500b601341cc89370732178402b82b1031205546454057839e2b5a026c00700660cfc03c805b034a0adc123817317862b2c1ce8057100e0a0c006804d04c9069603c800700660cfc15b8209073217840d295bd0db208f212ad13b0fa908f66c68778834b06945034209867e05cc252808b8eea19d43374079800e00cc19f82b7017601e404583a3067201d40038033067e0adc10483a32ade206411e82b1042e46e48b3835f193646ba11ed1e70066001c19f82b70746085c64d8b38842f36345df420980660824158821703122a8210bc3e120990826804905715ae049455041cfa3ce264c59c408b800e00cc19f82b70116019446680450162183433783bd2b7506166c6969c811701e417a80bb00663df47848f53017a022c7a98b3712b64a0c0d295be81173e0451088b9107a25ba03cc00700660cfc15b839e80af0f5c24d8173067e497c55185030d2a19d435e8265009e2f44104831f0372104c4aa86e2809b19dc10b4033806612840198007009a0bd4197911f00f20a2415f82bd072a47948db8f7f0e0a1f1c018889f1142212449a8185039e14c482c80570a0615148ec405780ae022c0da823921b1073e8f291df0a0a1baa0c2d1e5152647aa03cc033009a0cbc88f82f5000e01e478d8f7f074606141c791e50a8a0aa411e91d880f300cc026832f223e02ec8f281cf00f20ce2082d5bd2b76069c28f92a081cf1ecc4f8404d8066001c0b980e71e36))) (q (ReplayFast.packedGroup 6 0x1c0c295db05c606b437882450517234c8fe41ad85260224a3182ab12e105564fa854c81130614122800702aa02240d6831f051612f40a58277067f541c988431f851606b40aa8185096e121c18f8245000e4c4420987ad0f62282c8fe431f82aa06b41458089030a001c25b84871fee09dc1de428b835a06140aa800726221eb43d88241051605cc0f187bc85170914138c997039d0906122854707b106b604481552d3a0da465f838c817b213c748408982aa061400380890482200c13882af017a048c145849b06060c7c0d6430385a63fb2145c08902aa09044018271055e0b4c46d40bd811205541698155048202f4044880304e20abc0c28245000e3fb44448c17090e104a05ec08902aa09044018271055e0614003828b06f60a8c1818393026227847a980bd1ef909c68999153232e3d7c1318488848302240aa8271055e09020d6c2af067e06b2157c263055d09c6899826304830b4cb46408982aa0614003834f02460e3c04482ab0482126ca6584bd096e22f42298271063e05cc3f292b9248609140e783dd0b1e009a138c22702aa05142108bd316262dfc3f2897926560652120c18502aa0d3c1c782ab0112048c12280070516236c3f292b924860f740a4858f02a6009c6a681cf063e05ca044c38f069e048c0aa80072266465c1208f5f04e23faca6582892b1222ac424808909e6558c366931084e30e3c4018155030a001c1388fec871f0d3c0918155000e5a741b4861d071e0efcb4e849b063e33021dfc15505550d3e1f583e1071a06141a78155096e121c40c83bf10060a2412280070fca4ae41ee857d08260c0c2088094882710840f19095039e05ca208caa117a633446658127033e54cc5bf43eb82aa0e34401834f04e30a2413843e1877e0e34401834f0512055413882a3060604c47a98f6d05f612bc40643dda6221eb412283d995f647f21dfc38d030a001c1de854715f50ef635a824507150e360aa8185000e0da41c6874102e6078c5df439390fa40321c8c2fb1ea50e3e0aa8241177d0e36003837b80960cd4a42434f82aa532c155968c855f0abc7a340bd817a0bec3be433f8726203446288a7067e452c8bb91e70686252a1a4cfa5200a16b4807433f9ffa2cea18fc1e3072223144538b1f05f62d62155c5ab055503160628f5f1fd604cc8c84303a01a3f4c7ed84891e1109c619f913283c7090455e82fb069d06b67f582711fa5055600381850d6a091419883030692055457d81e307360994006800f063e06b424381210a660ef20f1c1e30693001c0c2830306620e343de839b177e4c4439a955c8607061400386b5048a0dec1c7831f060612cc5548a0b03590c0e0c28303058a0dec003838f063e49043a3864f0d6a091425c8487023a41a484a8533077a15ac1a493bd0e290ef62b9908309da48521c7c185000e1ad41228277071a2efc1c5d3110e6a4cc21bdc00706bf0cc41d04303800e0614133c331073d03ce0798352830b06141af826706a60c0c1add547097903ce079835a86d310845df434fa25a0d3c8bb435f8606099c1a981850516050c165435b95fe05ca181c30304ce0d4c003835b0a82151c1af842113be031c24384ee86bf001c1a9854715f64c4439a873b14124cc21adc3030e8e193c1338353000e0a2c06393e30fca4c442ef87350e762a34b16955f041a04621a4d331110d0cfe8a9919709123d7a11bc23711be42da181c26706a60614003833f06920c0c19c4349867e099c1a9818506062efa19fd69d04ce0d4c0c280070a8e1cd41718afb14b65b22181c42113be090452188bd1fee0b2a133c18504ce0e6c1494267830a0a4c1ca8267060605cc9f1833b89660b5a133c00706660e841818267018e15042a38c2709dd099e003833307420c0c2a393e3030a0a242598266860706140038303063e2aa419ccd9b14160b8c39a8a09064b1f5c5458854863f2aa45df4303830a0e345df800705c61cd418187870f9d0c0e1c68c1d177d0bce00087251b310ba6b2e8ace84cf436c84c90a504ce4352171c77f26310a8e5608ad310462b3a121c9e523f906160c282a306a60b8c1218c1685c70a8c0c28007182e0904542837919810b7e7188e9105ee0002151c1851566305a14bd11d20120c048b94273a22e45b4180900284cf1c3c2169020830b06141a98215052e09cc0c28353042a001c25e84b704ce22f47fb842115420e0c66041858546061216bc7671f650a8e555816118fd0616148827305ae2aaca3187b9093631fc25989df054606144048d4310122b54412899b126619ac2aa85832af2302a16bc29129962acc5df42a3a35e45041469116854353ec5a1429fa56e50ca14bc157225e422a139c27312e2518c46d427385260d4c1458215028609cc003428b88421ef2139c2670e822602133c28b2265090e210814504850906899915306b6465a10bc2a3226627dc8c942158a2e1f2489941e395521ef20e7c73d1ae9069695b93f2830b452c890828d2371047e14b8f28820b051412040318d5e01e46b3402d938a2922003d17d1b1a0414633802d0062001c12388010d720614a95811f097a12dc1109447093209e413387fd04ee4eaa08fc00710020414633802d00625a3408f800700b6041440086b918ce00b401884bd00b2082413281631915061608288010d72319c0168031000e) (q (ReplayFast.packedGroup 6 0xd8e210874105d90d761a78061067e007c6bf92c10f4e15f43278007096e12f43ea8453090e203c0a981630b92098c2138421182a2bcc5d788d916ad0d3e030833f1afe12dc25e82d3090e058c118433f803e001c38986cb0eba15a42b2856d00c2193c25b88710a8e0cfc1a980b905850cfe0308007003e1c4c36586a92582193c1228663084e108450581a4849f1a44983877f271a08c2094ca5b11a60692030c01f000e1c4c3ad86850d0622dc030824f02510c0e3a083a0849f1e2c3eb41a991a62a2a030c129000e007cb4e806103522524093800702525a7403081a9003e25243af85710e261d6c369824f18622efc4198137096e12f410587412d3a12f4419817306f20a54118424f86ca050c18182ce83530184b4e8129000e007c38981a9049e0cfc25b84bd2ad21d7c3ad8bbf0daa1b4c21095d706562fec39182ef05da163490881e3086a59044278294869b569498c433f849e0184166812886731fdc85741a980c204a400f800705a61c4c365926d0eb10186b4e8129000e007c3898395073605cc4a4875f0eb62efc41986d5067243c4618806109b625345fc8c970ec612cc1c04061803e04a4b4e8007072a05cc4a4875f177e0e6c41987130eb61b5419c8c3121e214cc36986850d0655a419f80610d921534179804705ae254c8bd80af0cd2146460c81a904610cfe00f8129000e252416843398a6655a490885750a8e0ce426d803309660d742da8e551b8a0d8c7674339aad2030c070839b072a0b4419c85b5297a54b46e281e31b6a03ec5a9433986760d72061cfd31b323e742da80c2864b47747bd850323a90c7e9d5877123ed0b26003812b0523151c02b428b85ae05ca138c0070e820e7a094c129049e4e8212dcf5306023cea127c0071292007a094c007003e385cb468129042b085c35a8263008a1d041324129ad1a5a7470b871302520e643af875b09da163429985751436053497a925f049d04a6b468e17073e0cc41484127897a052c16940898112049c0944197a2e60bec804412f898613140cb4089825e3e7200fc0070112007c12d9241247a085212dc01f000e0224124821501a2070c91e87f128c209c210ac01f000e022413b8249067d061638c8249266259ac91e4129a08604a48c840b3a1e209dc38c8249266259ac6fe401f8166001c04482c90d6a096c14581852bae0cac00f8719097a0b4c672816305de011429b8dcf05d902ce003808905920cac38c8f1d000e0224164825b0516007c38c824904ee02cc00386b5030a575c19588330256011425b821518ca11fc4b5421582560a240b980ab2702137c5fa80e104290b2612d801f059a0b22186c7190b450b2600f825b042e007cb4680070112092438c89ed01650a2e00f800701121c64124969d11a602ca097cfeb025e401a12dc28b0112001c8788277003e1c64124825b0736261c05982912d190a2e044800721e209dc00f8719049202cc0038089064e1c64286817321e220cc5df89cf01c22fd212dc089000e43c413b801f0e320924b4e80b39b3602ca10acfeb1fa6096c802413586561ad409a41e3802e3212059c8550f9d007e00380890e320924354801f06560614177802301660b8c19240b38112001c00f80b30e320cac17780d103c61fac5df834d1d2a3a4442241e38112001c00f832b12d5061619581358e3229a2059c089000e007c19586a90e320b14534401f800e1d0400380890166007caeb871902e630f415584b705de035c21a82ec803f007c003808905920c9cb5d813502ca28e439193050a9a27bc28d87890e0104d6044801f000e0c9c6384127826a049c82a40e388fa0bb2059c0070e825a7400f80070112090437886ef0f524e9405981c2803f078c16580070e8202240c281e3042a0a2c00395d702da038c0b98c3d0a8614f44f982ab0e3212f411382ef001e007c06a81930c760abe3fb83d4855738c4748830d1b31038e0038a850e82038a0b6cc49026e2a140b6816b044e088407c8afd16ca2ee40eb9401111a22042cf89bd02fa4d4c622428b83c60854165897084830924171828a83c7061400386a901121c64124832721e209dc171869115161bbc36781e3048214f42bd859b02ce28e455584b9182e0aac21a8e551b8a0d9c77042ab987e3b8a120c00701121c64193850d14721c8c0e196630a9a003c26f41e3811209240038719030a0c9c17190f104ee2a2c1ce4185830a0854165968c830b5a7400386a901121c64124832721e209dc0f182410a7a06141cd8bbf1472070c3f580d51f82166c379931f1cae3b8c1b38dc6848302c4419839b0309078e00395d701110616555968c826f06140f19191026e3dea0f1c133026a3d7a0c2cfeb026e3c22071c7192bae0bbc068812a811302249d08007030a038c3a095da835b2dfc589897917a5038e04493a1000e1d0407180890de20614162800702e60b8c12081e30671038e157831f000e061435a81ad0112091415584bd096e089c110845301c6054c2108c1681c72bec2f980e2863f0abc0038741000e06147f681ad01121ad40b9826503c6013c25e878b096e4acc005922704610abe00381851fda06b404486b50662099492f878b009e27cc0ca82af073e059c6bb42af8f16055212ac04504a906b604481ad2741098e13182af22650a4e3a08006835b001c3a0808928c6) (ReplayFast.packedGroup 6 0x1ad41a6869081870aec9d0408985c64adc3eb4061a56e1f3a00fc061003e030c00387410739018600f80c3000e0d74442821511b5007e0618007011208341998f2d000e030c044820d0666007c0ac83a0803f001c0618089041a0ccc1d08007003e0224106855d02b6152411b80610fca1fec003801f0d960cfc6d3420d8112030c0038303053a02241458151041a030c167d0d7218a1f1c165429d841a4e82145c0890186001c181808900c2193c003801f072e05cc14584db02c20a7416b428b851604bc0448397041a01843f2864f000e007c38982cf049252f4a968723001e0354477873b085651bc85786d50a590b3e061835d0d260834b8082cb0f8e2eea165cd1f006a2ea2145c061003e001c04481670c9e0a2c14ece0b0b690a2e106808902ca059c0038543046f408486b90a521323ca4869821786b21b0a106c0070112030c1818089000e083487882c5072e0544145420d8112001c00f86cb1b4e01843f280c306061b2c35487130a6648442c687fb2ac604bc3c481a5002651ba044c0610186001c00f8089041a1b2c3ab95d70bc2108416981432d51083604480610fca030c003801f0e260b2c3a095d7041a0b3c364829c841b0224030864f0fca001c3a08173003e1c4c06182cb2bae0b7c0668a8d042e1d743fd83630ae20d941b495630d260a8c7ee913322a60d5c8c688110b7208349e294e90c1a08da1b4c64f0f4e4b743e685c286cb05140794363800e007c389875d00c21f943fd833fa4221e2cab142cd82ae03ca14ec0c305390b2e12287fb2b4a1e2c4cb42178112047e2a3800681130224003801f0e26018432787e5024d022610b811f00c21f940618007003e1c4c12286b50596009c99888150e82022447385e10dfa3f7485b408981121bf2165c007048a085c03087e5003e1c4c3ab85330ff60cfc2a6421780c21f943278007003e1c4c093811f00c21f94061864f000e007c38982450d6a0a4c29e82cb004e1d742cd93310d96205410b84eb0d260a8c2108fdd023a3a44106863a859701843f2801f000e1fec061864f0e261d5c2b6840f108a10843498a0b05c640da08fc01f059a001c08f82ca859b0b34061811f0d2601843f28007003e1c4c1b1875d0d960d943a085dd06d20b4c054814b09ce3534b0f4369922e46421b2c16b0842027c054832b0e464caca374363800e091403087e5003e1c4c3ab92f50ff60cfe26095a4859b01843f2864f000e007c389812700c21f9400f80070e2616343ae86d3102a1b2c061811f0d26085c210814f05a5098e4ea8ba2842f1f9429e87fb06ce0f2c05e4169932e47da08fc0610fca193c003801f0e26047c093c3530e8205cc1558844823f001c00f8713023e1d7436593a0823f001c35a824500c2007c389875725ea13040d240c382d2049c0308007000612cc061839f066231fc38140c3824e001c03080032daa37f461387e502d2193c1ca80c3023e152410b82d11fee151c1318b7706c5098e2598aa11996435c86a90992116434c2c2874c842f0d7408f800700c2007c61387e502d21c4c3658da72ac6151c90887fb1f26006cad2411f8186049c1ca8173000e018400196d51bfa0cea061c127000e018400196d51bfa12cc61387e502d2007c12286b509b61fec06185470f0a3e4ca46811d14a2151c259811f1541030e093839500c21f9400f80070ff60b1426d824502e6000cb6a8dfd0966309c0b4864f0e262a6c1ae826300662a8486b80c317761f1cb8b8ab682d3001c00f8061024e05a41cc839b0e26000c42084b3042e051c0ac8aab14a2305a10bc12700c2000c2598007003e05a41cc81730e26210416b416987320e6c32787130d6a136c7f685992aba497c13292bf1f124bd4006800f00221f9461380031c2e07ac09084b302d214f431d8e551da63b645bb86c31ad1049e093821700c2193c003801f0e261f9461396d50e820d940b987fb059a0cfc1a982df06c72a34066834f922a07aa19fc71306ca309c7f6833e859b01843f280070e8205cc00f871306ca5b546138127042e193c166835305be03ac546969703d6250c1e642cd8e761d047f6925f04ca4bd40228beb02d50b2e16682cb0d96559a093c0610c9e001c00f87130fca1d041b28173024e0d3c10b8061184e049c7c987e50ff6007c0018811000e1c4c99b864f048a0f1cad286cb0daa025425e82d318660d6e4a98230867f09147c98713067e098e308811c824f001c3a08173003e1c4c0308365024e0d6ca75412780c21f943fd800707962e1400f871306ca4cdcb6a8c2706ba085c54d836305a6049c04a8b7904c50d8e12287130d9656921aecf8900c10d3e165835305be4d8a19fc42101122a82131c42102d633446598b1317a601d49ca8d9c842f0184003801f067e0d741b184b70a8e0d3c3898487267e098c10b836517c5098e35a874106ca0994210804504c6305a1b3c64f101e0b0a1b2c74110810d8e1ae8007003e018419f834f096e12f416982cd1e92121c4078481267e001c35a87410ff654b42108785141652344b4859a86bb0d74030801f000e1c4c2c6875d0da64afc19f834f097a054c0b1826306c6305a1aec01f000e0cfc1a78a8709790d3e38986cb2ac61d742b69210867f0184003801f25820cfc6bf834f06ba0d94275859a86cb151c389856d242202d4131812b1502))))) (q (q (q (ReplayFast.packedGroup 6 0x281c0d080898f8e028a016c07102e6015c02c801f10664cdc00196d5005a0cea038c173003e001c38986d70eb6000c420833a803b015c02c801f048e001c0958aa1054620ccb6a801d04ee07140e7896a803b001c00f805700b204ac1518833266e5b5412387130dae1d749f58461003a0d4c35a834d291901860d6919280af018402c800700e2015c19983a080af0224030805900ae1bf2044c11f00e3018402c80070606018402c801f048e001c09582e928c61c4c36b875d0e820b8c41783530d6a26b481b406180b2001c04480611806001c00f8059011201840458fed047a0b24542406181121ee402c801f000e0a246cd80710f9e4a5c3bf854900c2481409780b90af205ec5af80bb1942349a0bdd1d51ef6028c8ee40bb96be2b1a05cc2470e261b5c6d3948d0eb501c60038d9b2bae016400f82470da20afc25b84bd0a8e04bc05c80710e26093a05cc487001625240e24089800e022402c801f011602e405d839f066202c458c8a84817702c405d40b9800e007c02c808900c2022e35495b3003a1cd4045406180c2150c2ab4061a52e091c2cd87350a7a15ec36b875b00c24b74242817a8113001c00f80592742091c36882bf05761be41a987190172090c09780888487166c3a0864d061908de1988b18836f091c6cd8061260e3152084c12b1fda08f205dc209150902ce8fb824280e309dc00f80070d521b4402c82470e6a093a02cc007003e02cc02c80bb02be056403883331fda0e7416680970212065e58c968c8213001c00f80b301760164199839d059a057c0ac807102b61ee4aeb8fed0a9206dc60b8ad704b6281a038c6d10d5256cc37f922300e2152425a40bb8166007c05d8097000e02cc02c8fed003e1c4c36b875d2b7a0a0c00e8109047a065c46d81691111065e38986d7048e0182084c7130d52065a05dc059000e575c0598fed003e357411b81c50f7a305c5df80bb0da21aa4ad98d670dfe01bc3d5860b021107d60fa90d6832f1b5c1238e17032e4b9a073c3911e11016614580b3003e025c02c40799a4200d45d5405980b20a2c13b80b3003e001c03c969d12e2366c1ce87bd064e0cc439b818901162b5c153808d811a4482045c2470da21bfc305829e80f3016414580b3003e001c1cc817300f2488cb468bbf0116261c3b68a531632058464a408b95ae062415882a7140e022c01d808da0520d8487a407980b20e641458277003e001c03c82470e3214e40e1872301aa0a4a03cc01f016601641cc80e7000e366c0b9808d05e60b7c03c93a085bf38cc1a88e6e81cf17649d0408d80b20e640b9828b0166048c00f80070502359cadd8acb0db22c643ea8c170c16023202cc28b0166007c02c809781ce4c4202cc059016625c4b4e800705161ef40e281350e32048c00f958d012e1f3c3fb8126812f366c13b82470da21bfc305829f0e6e1c649c5809681c70a8459e4059896e0a2c0598123003e001c39d87350e82038c02c8819012d038e0718a5280b312dc13b801f048e001c0e28353177e305c35a805904ca1cdc9d0878b0da2359c9d5898c812f0d4c0b9826524be003402295c30412025a161c2092d190a2e00f800701660b0c1668007003e0e7419886d705060074389875b2b721eccab48f1b048e1f9439e91f7102a16947ab807905162c6446d42cd8dae1c4c3ad93372b710b0e00f80b3000e1c4c36b875d2b7a59320cbc58f0c1604bc14f41698dae3174adc40b3803e001c1448169057e0af41cd80b32bae065c3de829d940e2b5c0c487c70a92096e05181a184b6476a0cbc1690166057c097839b003e0afc00f86d7000e1c4c0ad824700c20b3a059c169072e05cc1cd801f057a0afc15b82890246091c003819704ee1ef4059808d0b2a14a40d086b307165a72059c71905de1c8c06a82932d3a1cec05942939b361f3c98383390fa90236503834100760a5c3e380a304b6150c29f8d510aee3d842828d230f9e02342ac84290fc1096e829836122dd085681c83012051065e0b4839702e6007c15e82bf056e001c38986d70eba1d6c4178341052e1f1c2c692110a6635442ba92971ec2096c7844097812e07140cb821505261f1c2578b5b0d321bac37285030d7e3e0210ac215200900de802911923ae00dc8c74293a3723fec7fe9166842b476c7fe916e841b1a9c93541ada0ae0d1c8b94037806e54020d2c693050e071400b81c282d3001c00f81ad02d24c4436c824704ee21620bdc01d27d505a60038713003e1b5c0d6817b0eba1f943278247034a265c10695d7105e1cf40b493310b4a205416184270aca4a740b5806527d508360d280070e26007c36b81ad0eba1f94106835324221fec1669474841b1b5c3898247041906960038713003e1b5c3ae81a50b1a04ba0d2c0071b361c4c00f86d7048e06920bdc01f035a001c38986d7266e4fac00e8065048e1d7400c817a835b001c00f8d5d046e091c10a95d7038a1ef45df8d9b096e12f42f984530016089c0d68194842b001c00f8d5d046e08545df81c50e320b7c149829c85bf071438c828902460aec15c832b02d60bb42a187eb260a025c1e5884f108a3b8c1aa8dc6842b001c00f8d5d046e0b7c33f821485bf001c00f80c306a61d0414ec17305da30f43f5812685174c1c95b831e846f091c38986d71dea22dc3484215848e09dc17191fc841b) (q (ReplayFast.packedGroup 6 0xde019801d005a007c7c68037233e025c0cb801f005a00747c693a0806f00cc00e8007005a43c400f8f8d00d6091c1cd839502e6015c99b8059006e00ec35b94ad0a8e1934b1681af09061cec57d85cd0ba612e48bd836c80770d0414b803b0f8e3514404804c806f4cdc02c8f8d0f564a5c01b4057805a0e540b9801f0066007400390f11f1a01ac0fb82870db61b649888037177e015cb1686b680af0d0414b87c71a8a025423b804d867609ca01bc39b1f1a01ac3ea87cf0b921fdc91f95e702364d149f885b1160e12e2019c01f003a00b40038033056e0cc41ce4033856e0cc456586b504ca003c7f6925f00d60e7c0a892f52cf60482016c01f005a00748cf8097000e00cc0268057251a1a0c94a806b2b6655bcb4e8971006e4e8c1a9923d00c2052c0db4061a59607d44c84057a51a1b6403595b3233e095404b969c809b4a34ab7806b097a052c71c80610db21b6c33a8fed008a573c4668fcb00c6072414a95b1109e4f4a01bc143092a091c87c80412ae600dc0d38067274500de0a184951f060a12019c01f005a00748cf809700d656cc019802d041225c2019c033003e0074016919f00d6001c946956f2b66025c36c82c30f9e1efc3ea87f7247e045a019c01d097a051400f801d005a467c03595b3012e0b0c00e802d041212f40a9816c805b007c00e8007005a00dc15c806100d65a743f28033009a0d4c0448ff6809b48f403680ac8067091c019814f16e6013457d81ce806f00b400f801d00d6015c03d94ad006e5a743f28089a536022201bc057003e0074035807b295a00dc3df951a811307dc356407b803a015c0a280072bae00dc079406d809a359202bc01d000e00dc1a9923d003e2dcc016806b0e7a015cb4e8c37009a2dac0c24057803a007c003803706a648f403594c913a100de01b8007003a031c19a801f057600b4a68801d028a12f41674037811600b400f801d00d6001c01b969d05461f9406290e5014500de0458007003e007402b82bb005a01ac25b806d00f62efc41980c50a8620cc144874102e600dc1bc9193230e02248c7408b805a007c00e806b01165a743f2809f01474c44ac1867a813f00b4045801f000e1ad400e82470e261b5c0fb899703f61a42045c007003e0074016806b097a12dc11381530442114c0368afb00f62fd4071808b032a25e4046cc07180a20745ff408b848e1e0c6e788bb23f901ee242867b262101b638986d70eb612140fb405b96be0c9202bc32b16e500de0738f5e805b007c00e805b0572018401b806b058206c43e78247000e00b4a3188d300da55cc02080c71fee43e40bf93f900ae182c950406d803e016c1608007003a0ae43e787f706a61c6492e812680c312dc2e084bd020a0d4a01bc007003e016c6cd82c10f9e0ae4144801d048e048c019814f028602a404f814b0e322dcc2e08d4d05ea28b4688930721ae1f5430094731a3600dc26584c909fe083c8c8405b803a016ca8d8535003e09e416a800700c201ec6cd806b048e022c96e89490bc20ba404683531eb654542a38afb275615240368d4d10560574688406d9b3645ec326806d02521c5c2b9408b803a016ca8d8061003e001c1f4808b28c61f9424787130dea42542f8408b803a016ca8d8535003e09e416a800700c201ec12382e9011a0d4c08285470b0e3534b1d8d11070e2caa03dc06b096e12f43cf810504160d4c15d81b104610186003801d00b6546c030929d247a0d941a94061803a016ca8d8535003e09e416a80610246001c14482471292178404583e9011a0d4c7ad8149028a161c2518b2b1a2201ec2a4815d21162bfc10690d2811b1c6491e81a911a60f02045c0071b36007400f824704820d4c0a48afb27561bd48fe4071806a2e72030c01d003e001c25b84bd020a016ca8d835308fa48f202dc0c3003d0166389925a80af234c3bf91fc8067050c15c8352803b007c00e8033057a3c6c04b827700ca56cc94a800709b601641cf8327036e5a345df808d15ae0a9c0c44033803e00740328059000e00cc02b95bd2b661b5c04b826d026a094202bc033003e091c003805704ee016cb4e87e5039e4c44ac186d90349016e02b801d003e0ae4160805b2622206436c90ba80b7007400f84b700ae0ae40198007177e071438c95d7089e0f3c3fb8741148e049a02bc01d003e0ae4160803300b2001c38986d711ba1d6c99b929d02160a8c34980572bae01843a081731fba286482191530f8e03ec16c8be880af0ae41a9874112d500ce00f801d00ca016400380332b7a4a54ad98683036d00ce00f801d05824e82016c065058206c43e782b9048e1c4c36b88dd256e14d400a80ae803b015c02c801f000e007402d802d0066300c003805900ae007400f805b005a00cc03881092b725a3499b88da806704ac1d1839f046e1362016c2a310664cdc4f8401d80ae016400f8247000e0a2400e8033057e00b413b808b26221b6442c408babae0a745df402d866600b41d04033800e007402b805900e200cc14882a280e3001caeb8059038a0a445504033800e007400f802d8e261b5c3ae875b266e4fac2a389fa803b0164003801d0606007c00e82b7057e0a2402b8059048e001c1ca807104ee00b40588033152212cc29e854300062efc045876d03861fac98280d51f8242bc21e859b0ed613a48fe408b8312) (ReplayFast.packedGroup 6 0x1e2c9d08d8d046e12e44fa894909324e2cb2585cd0c1605dc81f96011dce01442bd859b0a9908466438499042108de3c593a11b1a0f5425e82c504cd07860f08c748423183c3c593a11b1a4e241ea83d1096e1aac3d283311781083e201837d04d20fd20dec181111a223c440887908d5039649f8879127a220449d924903ae06040cc94012de601da02ec81d180900e607280390ca60174b6a883280bb039401c81950ca606f402e822710da5a3c25c84bd02e612041cd80952d1a3514201857e80bb5b5401d820f0c7e35145a281810332021c04a840500ba1ddc962420fadaa301a0dec0e5007206542f4803b0c7e194c401881d0fd630140438095033e1e84a458479111a223c37688d5037a21cc113968f177e12f41cd968d04d20f9c1d38229039b09943ca938e837b0a849a58112810f0ecc23e8e3d25be5324043801d288d010e022804307a903969b58038817f092c1228228807300e407280bf274e4cdc55a8d0d012a089cb4784bd02e60e6c2bf8403185902fe0728039032a00ec05f87e5266e000c22981bd19b62f9c6708b22837b00ec2f4863f17d22c940c094f7111a1bb49a585b281cb194c0a181732aae00e205fcf89007300e40a78195144a28a405f8d39164502fe6c693a100762f9c5148a251a1e02fc04a846d2b8a30b439a82e3151502fe3c589f51b1a4e84329931710761734305894908a623642be8573049900e60ca8653028605cc10780bf00722b541cc81cc817f194cb6e82a12d1e20ca01cc4730fba07742f4859d0c7e190c0c08c8f03322364446888f11021bb4495887900ee02dc05f81bd00721404072885124c2044c35184cc841f00ec603881d2dba30120e6c9d30ee6189a01dc0350076063468f820f03925c140e69686839300ec0c686532d3900ee9b581c9031a084401a8cfb274e00ea108c20f031a00d440e936b1a3d083e0e4818d006a33da106c3791975082e34186890eb62bea0fac78b06410736329818d113107260c68653000e5894329818d2dba555cb4e41c1a88a072a0c6cc27031906de1348fa8831b00ec6da821d0346194c0e48123031a08341ca821102e6001c0708447029e1edc28989752a710636105800b0382072409181b7007608740d186510ca607340ca818d2b7608341cf8703041e0cbc04a800704d207840fa8fa8841f23ac0fb8e071be60a346fb420d98de00ea0c6c1231b6a08740d181cb243205f40c681870e0231bc1cf870303c2048c32988eb048e56e413f956f050230e4340873923da328468541f783ee1c02105c03b043a12e20fbc6792a4e14420fac1ed20bd07260e08653039220ca0f0c3cb16e1072601d8db5038208746a586530362053a0e2c677196d07060db803b1b6a087430787b7097a4e246c6878b0f4a136c8f641b7991200ea0d8c14302e506a61ca87be807700ec0d495570ca65b74b4e41a98076194c0db81a9036106de9b581b1806a00ec63d8653035b069400341a998465a720d2c44719ed068623f84b68077309c01d40579422015cb82403b8ca600ea05dc123017500c615d8030832f03241a7418980961e3a030c40700c1061658e810280f7065403d4021804210aa0b6d653076105764648d66818f00d4063414d84c20f540248336829353aca4a89cc807719440a6800702ba05b4419803b1b9e11fc0f287eb087e065421e81812cae511c9828173061a575c1e480e11b0900ee0a6815d000e05b44198bbf0bea053c0a4809508d20614b4689f90c7a100413488751a8a234401d4185800e053c223817302ff09641ca87412676540a0a4c14d000e111c0b9815d02da20cc3288483035e0fc4aa9968d00fa05fc52e8d45081a06140ca81490e0234ac05a9366830b0604a0c88770dda1d049a3811282ff05340ae800702da20cc22381730906554cb46807d0f7e0dcc1f881af177e194440e847114b205fc0ca87970292200438080b506623cf47b7417f94b20fc40d781810e82540c46388010fd208643b995a501f238dc3da841b0b060fe46948d33233e54820b6c78b298a36349b5809502da5b742fa817305c6111c6878a29156a289431e8c2d02f71cd43eb416d9966111c346415d800e08844a28c81029e111c608414f9a1e2074686414d800e0a84b6e8173088e4dac59141498b4207ec0e04143888e001a099d25512d604ca09ac5330b124844a0d93cc82670bb41758e2f01aa154433b800f11de137a094c0952886347a093c5330b1a3b5c0878c1e824317ec2069530823f00d45a9411b98c62caa085d52d0b7d042697781be820b06743ce891281e7044c0ca40e788b25492063c83707f60ffc5b340c58dbe21fa061c8831242044a004cd470012357a05dc1b500fa134a05cc10d28462422058d2e308c902b607e80a310c232aa051d44b1012591204fc3fd033a11542b1409789c601fc2c081e081171e6c4ca40899cf655c40d5407b97de00d45a7406d957600d453740679656101404a406388f61782030c1b512ba10046714059975a2e442398b54809b013457840578bba542a026cb4708e62c9201dc79d0f2500de4ae874480672754333402d805a01f40408b32805b2b240418a62803f007c7f0812d1f31007e092813320750076193830c800f007c00e802d000e053415e8270800f00b401b8033003a001c878874102e60e840a3815105ad))) (q (ReplayFast.packedGroup 6 0x1d0440087730f2a48340c180b5023a0ea40268f11005a2272026c701009a22cc634807d0d4903eeaab803f2cae2ad453f829f01f502861b78741017e37d450196572aae12dc24c80f302a656c440087fd01421e549d58261078e1ed431a8631241a060c142927d0cae50c406980ed035503ee05f8df5007e29c453f813d14c503ceaab80bf1bea00fcb2b84bd04ce12e49fe865b2a26539401680b50e023c9c797829b054e3c8478f83e9065e0c8c198927d1df63c8c54a8f311ec63caa05fc03f017e309c5fa803b1a8102fe0799337007e2fd43138797017d03ce01f96572aae2fd4a898231270202fe01c8d40816f29d453389d314bd010e0cf93df08064c2a01fd65702fe03ec6fa95572cae56c402187f5044a17242e785d10bfa181425e8267097259ec32f850f032a002c05b80bf0ee603cc01f8b1b041e2cc2079c64105862abc1398181179a25fa05fc2bd100102de05a8a7115c602ec077840d1ee5010e07d8df5017e2d4c53e8aef02ba2ee201fc37300fa10342fd965705ea06540d386410302506443b887b0dda22bc07985b3016e20043e08777064e0cc415982b5052608a41ea803f04ae0f5c81f8897008649fc9418f6d04ea3d4207dd55717ea03ec07180bf011a00ecb2b81a303520964675819d080a05343cb8292834f06540c0827109663dbc3ed907a8347555c5fa968d01f6038c419815d82ba0dbc0ca415d830209e4a0c40fbaaae02fc0468bf5007620ccad8821d0346099cb3d94e5199633ac201826901f6188c84b8e07041e527c3068d2681f7057472881f6817f595c0bf80bf1bea07e4aab9657049603ec57e88b3027b53dc12d888c81f702fc6fa965703f2092c0d3813d03fa0dcc259828b048607043138797032a03ec8d787c7239d0a2e0cc8e4504f321dc12dc6ed0539090e591846f162507f605f8df52cae07e412581d7034e12dc22981fd0486070410582510f2e065407dc5ed01f5094658787c1161103ee0eb81fd16462c4c3a088010ffa1dcc31a80fa8417461c3e3919281f71904a4e888d0dda16bc26380fb0afa152a0e0d20d0e01069eaab80bf2cae29c455a82c30bf60a7c0d3840d02fe2a120d3ca1304a224ba09ec0bf1bea07e4aab9657097a099c25c93fd264e197c32d94e506e6114c0ca85e70afa1c0405a824b11ca0b0c471862316462c4c07dc1d70c8203eca4e836b2b0904e612c828a817f595caab81f9038208c49c082c11a0e2fd40ca86410bda20cc0038153177e333c07d949d111a22443768865017e04f41b9839509665a3412d81a702721dcc3e087c31002413c8e094a711ad04e632085ed0b6616bc0be81ed027104f61189381032a17b4aab81532cae0b0425b84990e82069c9c0819517ea190405f8833000e595c40087730f2a16cc2d7817d03da0a5416682cf04f2082c09cc13d0272140403a921b1a4d0b3e400879513050b3641983bb2d1a082ca228b88852b069c14a867f0f6a1b44ac78cb6852b0f9414a41c1aaae2fd40eb8833000e07e4b2b95b1097a099c25c8373072a114c24c8bbf03fa03ec0718c5b2702069c4468891032a1bb443285ed0c8207042d987730c461f0c400928f0e02381c30694c6838305f40f681c0859303ec16487c71b9a40c4822842706862c52164cdc1160a109c58a425b97ea2efc04694e104b633aa161c8331bea2982160c03910a50a7e239829e8497092c5b242bfaaae2fd215ec33105250a86318862b298e4eaa14fcaa508de2ae214ec0f30c4d082e1058c48852b4a2447683d485274c648f640f38ee61e5c079418d967a06345714291839e4ae446e401b803642545e34083851210040418269016a3d144bd95b92ade2f720a6c19507be0532145c17d11aa4cbc1e6414d84b20e541ea8177141e211cb00814d29b251c20e2d0bb0df6558c0e242878de25962142d27d0a960cd4a37405d93fa017421c428381364fd20bbc3d502ee0f3a140cbdf1ed909de59e821d17fd09ce20684011559084e7468e8b0425092e1258b8e84e33c9c8318a0d26d109b63ce888a84cf1c0c25e425b83ae222a12ac14f1a0d083e4eb8985115e083a0fec1991c8a246c0fe425182fa16ec0ca424f972623e45c8424b94e22b8c5a9849716fd082e1058cca84870df45894241a662509a037c28104fe0b6c36c8a0d00de48ca11ec5ef0b65082e1be8ace83c3312c01c8b66837b214c5d24153a12a357209acd5d02a6082a02ec54b2bae153201cc03b03c208f4b6a805d03ae00e409181950bd218fc3298bbf048220740438095033e389c679888f0afa16142c181bd11aa34ac69a82a12cae54849a781351292424cb464241adaa194c5df805d0246351444a8c4708f622349248d29284a1bb449d8d332a5215f4b2b92110a664c1477394850ee621ac2a6423d83c200e40ca85e9007618fc11e814f17ce4cdc00181d708a6509467f8cdb27be223437680bf0fca206c8be8a9b0ff61cd43c29331291a4c4211ec653028605cc11e819500720784329814302e6555c3298bbf293a223492486ed127654a42be87412a06200431a877310d6152a11ec1e10076555c02ec05d180d08de9c687cf0d564c1a0f0d36b1f120782108c1d70bd2066411e93b483c300ec11b878b2742321c19093a504221aac24c87a5096e44dc0f091ec847b06f446c42378ca600ec01c81230462) (q (ReplayFast.packedGroup 6 0x38c00e854d106615f40708c3a809f006492f817310021ad47f682650c06003c02785bd02aa12dc0ca80fb086252520aad3050032200435a817324be3fb4132804f001e52542de819503fa05540b3839e841f34242238ba683fb35dc2048305215241842d690b281f726a407d8dc306920bec83a85ad22dd03fe380920d04a903ee07d80ff1d7507de12c83cc8107020c86c908b061e42da0f9c17d03024d4c0ca4015802a0a8207ac01501e9074600a9612839f0054a9141cd802a09020e2c015046d049e00a81268113005404440b3802a02ca02fc01500bd008600a8020837b00540e741ab802a1f5a0d4c0150f5d069e00a947c83470054a8b418f802a56920c4c0152da1061e00a96aa82d300543aa4165802a22c20b1c0152919054e00a93aa816b005495b40a7802a4cc2050c01523f9027600a8690805300540144093844e362400ec01902e600746fa809316c60274b6a81431855027600a801d1bea27a469c968c81274e0400e803916c9007604e801d044e183ca2c9388803b0274113818f176a0cb40b2801902e637d4003801d014e2b9ca2380a1012602d2053c227013a12e46fa818300aa072c0c38bb5065a059414487010cfa359c867817f02c50076113809d097237d40c18055031e2ed4196816505120064186801d299627c457380a1047501562e485d703a1007600a8227013a072c6fa801902e6001c5fa844704aa4c141e4828916da0074380867d219e135a00ec735044e027425c8df50306001c0c78bb5065a0594144801902e6048c57380a10476029c0b4827f2ade007402a8152830700640b98485192a05ee5fa814304a905964398019051207320b1c16302ca5b8479d828d1e8d059600c817302ca0a9414c8fbd063a0c14876830d21c1059600c817302ca0c5c18e83051e820c3479a41659dfa0a3477f4163803205cc140816302f60594783417f802a307a0bdc01902e6058c0b28fc5051e3f420b2c01902e60c5c1829115061a43ca0a9c15f02ca0bfc0a9916a82cb43ec815912b05ca449a0a9c2ff02a502d605a912905fe460a05ac319060e43ea00ed0091f9a367c6d082ff003a02d2053c01902e60c1418b90fb1c760c32050c17b0072029a04ecbb502b2089c00c8173013a145405040a78436350204ec17f176a029c0b2809d02b24e04a37417f976a136c1138159003205cc391802c82f70a240778ba882c70c6418e8fc482bb587c68e4153854a3d620a6c6d71b4d052e19782b71ab1028605081f2827b456c7f1831122e504e6124824529260d2a09ac01504925332058c31721f5013600a803100321e2c9d08d8d06420b8c354936b02f647b430196e504c9009e00a88011b36181ca194023833248345ce85f9121e186c5d487990c0e02c200ac02714b2008c26880148047009c4cb8a4f103a2a6c52e4015802a008c4e48035145a006401c8a9b149e35e407b8138804f04d401384c113e60132013c13d004e1644918413d826a13044f9813d02a65b34026413da582267a026c04d139104e601384c1098a198209aca2d006a2722097c5470cb104862f5819d030201fca5f40f399f200d45c840e9945600d44e340bf8b023442018c031266e194c05f8039190e2fd205fd381006102860508319062e3ee2050cfa7063a4242018c087003205cc32981fb000e028405f965f10764e2c3c58d8d2742065450185c90b96182c4b58ae3139203a493e95db006251e41e280f302425b8c0c44121935203ec5b780ff85f23e842d68fde81f70c4418290730b5a455a079c0192bb612cc63e8409060a428c83081b91e4503a600c817302ee0f54b00835309661d9ca9c40bf81424cdc3298bf4816b3efc7ec82a71fc502860439337003205cc32980390286597c0a74093ace204ca041c08306160c6485e4083a10e0c4c848406f939a38bc56d402d8ece54e416b4019adba02fc05a80a1003200b4b478b3f073212dc2298d4b044204f46004019805a0e6425b84531a960884b4780bf016a02840418019266e021c04680e3026a341c0eb94f7012622344ea88e10f2e4cac19086250fb201ba00cc083005a0e6425b84531a960884b4780bf016a006404680e301d2024c1354019805a5a3cb6a8018810700b41cc84b708a6352c110968f017e02d4050808310060234071968d033253dc2fd8093081a223c4ea892f10f205f4090883f1a4d020e05a80a101064cdc6a14083805a0e6425b84531a960884b4780bf016a028404180e90322065459e8bff0127274c3e18a1281075b546e7808d01060652037c259012601ba074c02d0732352c25b8221093100660c88a03005a352c3f2839904b200644e881630296055c054812f28e20a440e240198032283473540bfadba595c05a80a1005a0e645c68ba7037a5a3c25b8c27266e0644570845316a22e1c5be84ad080a0674aef81df0f3a4e0c44794e702722d8a05ac02d045a352a050c0b52dba028205ac36f0071028632982be81072d0467795c5189901be1d383b5085e03a4aa1402dadba00b2026c039149d00fe363844501fe2d32016c0bf1bea00fcb2b95b1009a1fd411285c90b9e17442fe860504ce12e432f967b29ca143c0ca80b5005a002c5a1808303023c9c7978f17053601bc79040839716020c5cf404d86de595c01f80bf1bea555c07d8ba901e602842598395032a) (ReplayFast.packedGroup 6 0x29840118b43241a2cc45a2808b16250166011920d001600640b9805901c202340eb81992dea27540c08c69140201dc3e18883123e34a2046c01902e6002c02c80e1004648346fa81152dea275405b808d015a111c60380df1a1d02de320801902e63014694822501be59ec686809503ba111c09040ad8c8e06042ce80192dea05cc070920d1bea1e6c0468447015a02540ce8405037e36cc9cc887510ee21ec25f877311a2154c4408865260a0f8c03b8cfd03b2076c03f81050996139427a88310276066c08340ad810e27ac5f3408d8302190400c81ef1106248411e87c31ff60eb483c40598046002c08a801902e62b54569805914fa089406f93fd156a27540ee84470c820604084967b0129016656996f5016e27546a48ab48047045401189ab0311008e6fa802313720622011c00b241a215c917822503e6008c02c89db0311016632e8a370311008e5188188801704545d5800b14e248c42be96cd16a637d45718857241a2e845ce802301fa02b47869642801704545388bab1752023411280df0cbe2e3c02c800b097102369068b9d1bea12c457185fb0f3629c45a98199121e2e84a9f858b0a6617342ba81d301f22e3c3f590af03aa482420280870129010e273801902e62e940218d432daa050c68340438086139c07184b7174a06d407b827703ae4e0469b8641003205cc0498acf01c21674525808d1a0e4dac23e9447260a350466580950e6a1dcc2f68379112a04fc0c7888d111e224444086ed11aa21940f885af269e02ec0be84c71892034c69340f789ce010c25e40e3967a010c2738ba501c6341c9b58d41016e06845ff40e381c6139a046c0190361010e273801902e6010c0468d0681c700640b9808d82862e92021cba509ce5b546a1936b1a821e6c3f58373003205cc525808d012636d49c08acf17fe065407081d70b3a17b43208087012a47c409f888d112211e444086ed10ca07c440d9447260a05f439a87730f0a02742d784c70176349c069801f18920f341d3804281a71bcca8440bb89f213d40a0408d89ce4dac6a08b3d011a2ffc05bcdcf260a021c0ca8773143e0252046cb3d09ce4dac6a08019269202542028dcf260a24b40ca407d820603dc0b280cb087d01662c585931742022c5ce404f8002013c17c82f71c61013e74882ff1c5100c67d683131f710046008831105f23c0200fc019009e1ae46ac95cf079600240188059003e12cc7d88efb03723e7a00fc07d003e013c3c583c7016d016603e801f009e1e2c1e380b700b200c400f8019009e1ae46ac800909663eac3c583c71f5e1074ae783cb039601f407181832daa27c458b8af7036e2c3203ec0310012006402786b91ab2573c3c5808d09663ec477d865b0e023edc158807c811b37d402c8031003e00640278797032a1ae46ac95cf078e0f2c3b98173097210e4112808d15c6111c591408d811a3c147808ef9083a06045c7408d822a00640b9920d011a111c55a8c6908ad023605d8a7080b300c400f80090032013c35c8d592b9e0f1c1e580071f663f6c7fc8ffb1f4a3c246fa84b3037210e48018425164500c600f80090032013c35c95cf0f1605cc018800700b212cc32d90c50e021c2c471807d8f8e313a02ccdf50032013c3cb81950d72573c3c583c70ee605cc0018439022a023402c80e1156a31e4161405988722e3c5388ae300fa129a018c01f0012006402783c7079605cc182803100b2111c07081ed20c212cc11684391569016602c80311bea04545718b6500fa29c202cc031003205cc182801f0012013c35c95cf0f160f1c1e58f231ea23c647a784b3044a07b40018f550872016420c87c701fe3d62018c01902e60c1400f8009009e1ae4ae7878b078e0f2c0188f231e323d3c25981ed00063d5421c8419049d00c600c8173060a007c004804f0f160f1c1e5803101a620a48304031803205cc182801f009e1ae4ae7878b079603ec0e59061214607b45728ae115b2100c0188adc81f7007c004804f0f160f1c069c4b3016f000c21c8154811b2d940708a84803f006402786b904ca003c00f81c3288d007e00c896c803b3fcc182915a802306cc7814009803a12f4027878b0012309c1128154801300640b9804f0d723564132800f003a03ec3fb8797032a0034ae7878b0ee60024327933713e2532c5c48011000e02345b24011971200640b984bd045608b405b8117025600442238b5716920b245b34011981e30bc1648bb28013007400c804f0d720994008800f03d605cc6ac80fb292a1fdc25e84b70f2e065400695cf0f160f2c3b98155093208ac08a81c1022e07f41048b892b0e48347e0800914e2111c55a400997120fbc1f6864b0706007c32b80d3042600241588e9c841300640b98c1716ca2bf405b837901c22dba0fec209025602da0d9c3051e99055600c817b02e503ee00e8019009e1ae46ac896d0679023601c8b02803b0074a23401f8256007c1828ff11e0604b47cd401f803e3d3200ec01902e6013c35c8265001e12dc0e187970f160f1c5b683cb1e6e2b2c23f84bd032a004400695cf0ee6007411581150366045c0468b8916ca2bf405b8c1703020de46ab408d8c5a18cc380860513cd007600c804f0f2e1e2c1e386b904ca003c25b81c316da18dc0ea81731ab211fcb6a8453032a1dcc92f8bf52d1a02345df89d306ea)))) (q (q (ReplayFast.packedGroup 6 0x575c00041ef83de382a0eec20b000b0c240028e1883b702c408e81db03e6491c22f87c705c1076e08e81230f8e491c0ed8305044d048e091830503b9086e10d82aa827b04f418282fb2325089e18b9026843f2d8417d831122dd08765b082f91fbd070e7f181c32011086e6c8830b1b1508569238f94842700041828d8684230ddc56041eb83d6435a105ce191be60c64705412382463fea104d0c521460c147d84203800a41aa0fece131baa16b470f41f7a156435417f908c834b175c2e985a7034901ce2e685d100e507ce10a81da83df0bfc6f941eb8e1642b47db82ff1fda423a0ecc7bb003102c614b80b1060a07620eed0f31fb20c5c8b341db9f323e5c17f8f9c83b30bfc7e6408d81f610d404641d383a640543e18ffe83a71f0458541cb8dc23d920e4d0af0cb106fe0e4801d837e0c44182801d0f8e45420e4c20b08be0becaa69172837f06fc7f482f91fb106fe0df87c703870be47f941bf8f8e3f8a091cfd905fe3f1207ed1e9236a1f048dd408d81f603f491d808c816302c47f1403f824600fa0a7c49b029d06f618d801882db0b1c26a40c78002031c17c83071d41031e74882fd1db90186124867f0d0e1c640b640378e8a031c01b8061165906ee5768b1115d106960398028822f045c1a241a382ca11020cfce9d1d3e18ea02bc48d00ad063655f803b14d9053e02188230595046e01a83d31a31008e0118b9881ff068c16940ad815a33d45cb40e58d3e481a043c6dd013901e6122802902fe014c2a6404d809a2bbc00a8b450236374c0c6405981fe5c12026c11b002a2d144dc8f850f2a45f402693110e6a029a026c015168a0644571803900863e143c28795266e02540cf96d51646077c001845313721d0c0b1920d022a2cd4598947714c10056401800b802a002c02c8653009a2fd202cc01500320164223800b007201e46e7814e80f30054026800a80b300540058653000d00560438079002a347c40e8074802b1e2c04381bb17e22e64400801500b2001c660936b034900560438b9903762fc40eb807901d2005427380e5012a47c423c92491276105468881bd2cc2346a0dec78b10020844595873503890396b2f8c872716346c59585e70c16039420a8d108377021c5cc81c900e9021e03c81bb1042021a0ddc07910420054021407d85ea01f20b9c1f702e501be17a806e82930bd40a440f581ea05ca00cc01902e5042e17a810a80af0bd402b413385ea04ca0c5c2f5031506de17a8764836b0bd45fd41b385ea0c320d8c2f52b9d065e17a8196835f0bd4a0b41a9837a05ca0d0c2f50385066e17a8a68830b0bd40c2418385ea28e20bec2f529a1050617a8914827f0bd43f1413b85ea5bda094c2f51c5d048617a849e822f0bd4a4a410d85ea2dca084c2f51015041e17a877482070bd481940ff85ea5a1a07ec2f52ce103ee17a872281f30bd44b540f785ea576a076c2f51b79038e17a952c81bf0bd4a5e40d385ea5212062c2f524bd030e17a925481770bd491240b9866a05ca05bc33102e502d6194817281670cbc0b940ad85ea31ca051c0ed02e5025e17a8264811b0bd4175408b85ea0bc203fc2f505dd01d600580278086021c00ac01500f2009c09181f9086e162c68a920d1a222e640eb80b91975009e074881f08ce0b2c918857d0c0e00d4906858b173a2e8407e964510c2515c5b28287004e02d43f490cc802b01e400a881f05964d540748d8d0fee009a00acb9917e2022c04693350236005406d80e102e64834a8187411a22360ca188d15098e025a00acb99266a046c059818105961904074812300ea07c44418879124202b40948113014606bc3b987c10f863ffc3fd81bb0d56005403f86051a2102ce0ee8cf70fd61fec3b98113124a108c1298128815b2e640c082cb10f224840949419022624dc3b993232962589467b40a39732046c0c086410b52283ca0b96570e8233dc40081dd0ee6030c0f8407597324cd408d8181059616a4074812303de220c43c89210252506408981af03f624dc3b987c10f861fec40081bb20f246d47fd87e901661aa403a8a0f0da2505c19981a92c2902360469335165502365cc808b00f202349068d10811b181c046953f1a29023603f81810bde16742c084e3011a02543d587d10ee6044c491890d25c64e42046c6470f4206749818eea8117018c173807905964cd49e8811b0b2634442c58d1500fe0234051808b120d028e27185fb27a215f49c885090f8e131c50a408d90ea022e488810d1975021e005804300b21bf403c808701ba2fc2043c035103e2d4c10182ca80b301e437e96ed1196018c165881f140a2e645958d4919ee4c143b98113123a492402c4063974600d468d405980c653da011c443171d002e021800b022a37d49068059168a298459880230bfa54fc3fa8b3515de075c05c8b12804737d4011800b13aa0164045953f010e2cd2045c00b1bea008c4ea8641003205cc08a805914c22d0c5a2879b241a17340438b35043e162c91687430cbe0894577808b16461f743a984730189022e29980190fd648fc08b8ee7020651ba043c59d1bea008c02c8b43241a2cc42fb8b45001600640b984e30116111c591808701be025409f8aee811704546fa805914c2483459885810016190400c817301c22d140458b2301be2bbc0eb80a307e5022e08a8df500b2) (q (ReplayFast.packedGroup 6 0x3bdc6fa96f50325002695f8dd3003203048be92db262203e490681150ce60024259865f0b16151c30a806180c208540368fb680c3018400c80898b8e01b63e3820880c300649239021060a4072004c0c122fa4834339811526221c4c95f801901f24cdc6fa8f850fca374c24d86530c9e200c030806d001205f414481bf104e063cb7a8785133a1af43ab927d003635c4923807d043e04f434c86e480fb3e6c7ce82f91f3101b60a4804f00cb065c54640618032005c0f193eb05a6007c02780cd06a5015610d82ab06220c5c714405397e201345098062807b07d40c440378b4200dc0ca8631007a014c072803d0c6201548d690c880ab014c02a815b016631f402590c100c20194183922b0001019602990c118fa00f401b85a1005e49f47768ec71dde35ec6f6850303722cba030c0370b4200bc93e8ed31ad2308476c8503165d015601e85a1005e49f4317854b00aa014c2d085a702be580402980b3009600f401b80550b420244915820280a71684017927d075600f601e85c906be4c342e484aa807b00f4b4e85d50b924e2201ec0370b4209142ea85c90e8e198c3ea8cbc806f314c26d84cf016e018401b804b1fda31f42a3803d073604242e485d50faa04bc7f6828921921684017927d0c5e174c2ba80530ebe309c1188e131baa353c7038dab1c2a06e40dd902480a7172409786310baa014a01ec061006e314c35a814b016e18cc2ea85d7047e0f1c1fb8731007a0014b74849108ea383a01ecc5309b6133c8648388806f1684017927d0c5e153401b806518a602dc0b38750806f01940308c530b4200bc93e862f0a9a059c03682250b16047426d8245003e0adc12e803d006d01b603285a1005e49f43178c53099e18cc2a681670966136c86480b7048a169c2eb82310b3608640e7825d275d01960308c53016e172499380071bfa084a030c06118a6019426d84cf2192172499380071b0e37546a78e0703da06e4571406580c2314c26d84cf016e1ad42d0802f24fa091431986310096052c08481a5019611041e381fc80c3314c05b82450c620184025815b00fa12cc3a8406198a602dc2d0802f24fa18cc318862f0a9a059c3a884b3260a0f1c21e40539026055201bc6330c5e00da01ec2b7058a02dc2e985d504de038c36e403781b20692017c0a9006e00f401785a113de0f2c06280c7078e0b140f98053024a3a82029c31302dd00f63188d16806f02a40178053048a18cc318862f0b4e174c2ea85d70b9205c4296806100323304076854f21f202d407a80a300020194141809907960f1c3c58441011200dc75c8de11d5200f474540618ba61724296802f00a61aec12285a50b4e1754062810702da026c15c80ab017204d418480612422027436e8659033608e40364171805e150c62940ed8b4218bc2e985c90e7e02cc2a740a98c621ffc05480ed0b4200bc2e985c90e7e06c405c83b301f1031e2e985a10b9200bc39f80c501721bcc13740a98c6234f401780a90b4a091431880c50de6074205cc001018e152405c40a981da02a40d8416d8ba617242ca953c8153091401785a100a60f1406285d728b6169c2d283c30c6618c42e985d50b921ffc39a80a10e7e15242a180b90a5a0a0c00082b9015210c409a86dd043206d40de822f00d903b63188d3d02da0dcc0178053048a169c2ea85c9018a077406380ed02de0c4c75c8eab1b321514065802902e20a0c15d809507b639520eec02f07a203140b6837300a616842d385d30b9215242a180b9000209bc379852d0156064a0b7c02f018a0dcc02982450b4e17542e48ec71d6a031c0768da30a8a032c014817105060aec0b78e5c82db00bc31885a10ba617240b6873f0ffd05b6017816d0362031414484f31d4e3a2c7438ea10ed2152405c800104de1af43798e9d0f8a1a5c34e86e8836318c469e416d8c621c9c3ff4125805e03143938053048a169c2ea85c9018e03b46c88545019600a40b882830576107c04a40ed81da0ebc74840ed86220c74750403d8032174c2ea85d70b9210740768dcd007a26fa076c41d0032536c45a88cf114e19c4076803d05ba3942076cec307b6396a01ec4a9055a30a2017c02f024a164c2c4859509e618bc2e985d50b9203b42a886b502da14ac26d81b1017202ac15c800104de1c6436e803d033706f43af416d82da0b1400f83a482db1ad405c800104de1c64379819a81db00bc09285950a8e05b407682c503b907ce8648c21009905b60928547005e16542e985c90a5605b40eec309018d05b631880e5a9da1ffa05cc0b91b320be46c840b9860a0bec748402f8c5e07cc12285a70bae03d40178099243602e431891ac805f02d400080b9003204942c9859509e616842d382392c0200f470c8e131baa353c34f802f099a240c4b180e4807b08e470982450b42169c022816d032638546ea8699007a133447d928303ba082c05c8309016643e470c80011bfe365c6d5420b8c5e07ce660855083bb001403641258c5e174c2e4854b0a9a149c29280f7017102460ca8b29006a2b7a036c5a10ba617246c38e0b063a0c141888e19000237fc35a873f012243c46a78dab024a01b416283a480db353c70985d30b923854295850300d900160ee804b0612001406980010a921ad46d58e131c160be46ff8c7d09b6052c70a8d4f042e37da0eec1dd03de) (ReplayFast.packedGroup 6 0xb6004801f04be0914016805382a6028c3c287fa805b00240018001096e007c25e802d00a60064122867f0d0203940bd4053803e097c122864f0fca45f424387fb0e6a1e14053809d10264ae436b86d506b60b4a016c009003e000c25e800704be0064122802d0fca45f40c88f890ff61cd43c280a7013a204c95c86d705a6055c0df820f00722ea2016c019005a01263c5817a805b002400f8019048a200400dc0ed02f5000e004801f00320b149d0801b0966000c0bd402590b6407a00dc0090972007c16293a1065a0e6c01b825f0032091401287e522fa121c3fd80650e6a1e1405388130036058c03040258012007c16293a102a90026005802d008601242ed80830fca45f4b6a8003090e002406f80648013010c0418049160200b48be854703ee152439a87e50ff63e2499b96d50322002404981470736056450194cb13e200940c7852903d60784055824d028603ba016c02d0093012402183530966000c005404980860124027d6d500150126041804300f6014c024804f09660a4c0018066809f020c0398049008601ec02985db009e02143fd80650f16309c0aa4073809201ec03980858fee0a4a039c08302b6013c021822101d601ec2ed813d151a05e41e640498106010c03d8053266e01243fd80678f160552024c1fb0086020c03d80530a921cec39a86390fee05dc19083d5034e0124033960125e601cc2e880d30462120c10c407382fe05140ab827d00e5019e1909337038a0552029c5411bea0454b7a8225025e05040cb90af2c020aba021c01300771e2c014c1250ff5009e123873b0e6a14749bd809d04f600a2009c07b00161f943fd878500264ae407480a08027176c0418013009e01ec1a9800b0fca2a340ea87fb0f0a1dcc9958549010a1a3c056873b0e6a458416580e900c61f1c053818f102620540b186d708a6009c0a780431732057401d95dd00a5009e2f080db140a4d049fb804d028a055c033807700461082009c0e900f61cd401387eb0ff6063c3c280ad0e76020c00580a726224ae40b180990a8e15240ac815b002614a40a7815d03ed0266013800b00f61cd43f587fb031e4ae404c40a5814a0b4204cc08301620b2c3e38098804f02b403d8083018e194c906934127ee05840a885cd0b9e48b40138673262200ac0a682d0818f053c0d68b98815b031c04180ad0ea204d206fc1ef000102b6063969d018e020cb828007015a053c09140c7810603d4063807b0a8e10da063c653018e197c32c85c90b9e009c03d85db01061f9440a8751040e2a341a940c781061d4404240ab8a66593a046c0f11436174c02f408586a6151c57a402d805a020e51a800a80fb28bc01a89ca80f745f4005406d806a2e8202bc009001500c68be80310cb2151c3f2807b006a083400a4031818200d42fe8609006600c43f287fb0ee600d467b89c1009900c62e7864f0fe20014018881300ae05140ab917d00cf17342e480f1245a2a343458da702ca1b5c0394057a6820012018c373000a1fc409c929d0ff645f450280590d6201b422980c1032200d4165806700a5001602b87f10c9e00c403e8235000a03340be8751026a575c041407d8fe2079465180ab268a0482018c05900ae08d43278751016e1d4405c81b30061015e02b87f10c120dc432c917d0a8e01ee3fd917d0ea205243588659006a04e403d85a50e8e02f499f8163089236a40f68d8080f745f4327953f006a1d44224811d036601f406380e10422021202bc64f00ae01ec0fc822f086e4c9cb06917d0b9202343a88547017102ae24685d70baa040ca06407b80ae030401a87f1253a1fec02c8773045e2bac5f98bdb27fa10140ce939b00f5015e01a823900ae2fc402680430332075c05580e10c7e17d406f81f127fe2624441812d2971037e0c087f12656046a055c0df006a02ac7c48ac281bf5b54536803514e1008607180df0dae00820a4c3cb0292052e1a98055187a06ca0a4c7f7079605240d780cb01922f840278a8c82931fdc1e595d7027b03ac2a3854917c2013c3478a8d02ea04f40498a050092002c9d3814f145600a40c3818502b904f69959600826b08d458041258fca002a041c23501050096012823b024a13c479c41258552327a091c03b1731042638f81cc81eb1d441a940ed8e6a0b8c072c78b035503662d0808c818f01f481a8305208502fe09e81c2817302e405f8311060a427a05fc621216d02e63098fac816f361c6ff83111c1502ce06a800f0c7602d4017859b016500c601890d9217a0c447dc4031816e0c7401840b7a16e0c547d940b58a7e150c33488ef005e51ba059c0cb280d021e2e985a5010d009611d82a7004901de089921700ed02a605f8d1480db483c40a8713014d00560368015031a29b40608ac3266a02a200ac18d002a380456240ab8f720a8a054cacd009a3e143b98113123a49246aa8aa7253a4f1c54e8ab1242629ea051c15301421ff204dc21f0439026609183408123003c04b406d802a2b12012c29b05623cca009c0130a8e45f2009c0090cbe056c3a840099ba6006406080090b9e1eb43d8801322fa04bc906953f2ac6369c92080f903b6091405040138012173c1114009800602440048677004a004c25981d900da0022048c013001219dc0128af500db1ae47c24025a57e23dc00c40138e7600260048013004a))) (q (ReplayFast.packedGroup 6 0x684004800d00024dac013400b801a00040a54009801a000402380068003001c0118001019606da000c0070082008c015800d007600242a385490a82018400080431071000607b85d3005e000487c8575004a002c1c282f900de3b52005c6330c623a6474d84ff033d001e0058007001a00443fe8af5019602ea008c00b000e004409480088023007400580230a8e1504097865f00921e042e4807080170034003814b1ecd001e0118007061200749068025000e0074015800d0016031452a86b5005a4dac0e080208017097400f824504be014c33f8007001a00440188a550fee002c95c80a705a64f6c40940118ca600da003c01d007a0034019801d0ca6001c008833d241a009400985430136140c01a80be8027007490680230016004c0244033803a012c01181250ffa151c2a08033039100860108015070602040e5404781ee052a01cd17d0071010e09280cc8073194c03a40379f0a01d2018c79724f900b608b80910689001e003800d80460162003c00d00f61524003802d00f600e4006402d80f600342a3800d00f63fb43298031005a1bcc37880358ce601d2016c03100f6196430286072ac5000e015838500aa000c005400d80460032014c06102750036015812b00f60434015812b006a00dc03d81370a7a001c32585930b160d4c05c865700521ad401680cf040a046441a8069001a01ac04b82d30f96547201bce910262366201acf5f1e120e140708054806314a402d80248057019c011c03700160074018804301820054502804d008e018c7c28a350ee60194015803508160ddc5c7802301cd00ae02a89b30055011e465801c8087047c0274037803a00dc4658062806f01cc005801d0076015c04a948309164b7c01b93db255d00dea41848b25be1c7c70e81e90c6e18cc3f883b9076603042cb864f021e1d5c01b812700ba04fc0bf80792ac616d4023805102e605ac021802080af01cc012800b003a00c4502804d007601b402b85330b2e043c3f8864f0cbe4fdc2e485cd0b9e42bc9bd805f245a205421981e701e2054403c835280db002c06080150f3a10140ce859d0bf61914271933310d221d44478065265208045a9405780da015a039d20d003900c6b4480128007000c018400580060012038c003011d01be00180a880c7000c03140238006008a033c0030df9019600185e080c3000c1db405980061d4202bc0031a2901560018b98809f000c5f84049800610da021c289251a256201bc9fd087a55b40b24033819220e2013c1bf002b000c1654013803a000c01280c1278e3e1499a8773004e0644019801319c62cb45cd819d0226060449284231dd6037400a401381ba000c06093351f0a45f435886730fca00dc20b864f002628d439a8133015a1d4405387852622028c36b81bf1fda062c16940278322030413180030b3a3e148be86b1004a009c01d8035266a4f1c01b84170f0a013404a80dd0c3229c404f810500462e840b181a88077000c0744037806e00ec01a8b8e807700ac01bccd7003900ae0018cf6804f000c01a8025004e3e2403e8ba7278e3e148be933517161ac45728057170200ac06e8a728057000c079837f013e110c51a40278ca60072012c07100063442010c003126d0076001803b2d3a1f949958055000600ecb4e8a350fca004c3fd801d0ea21a4c010804300560f1c024863703aa0f2c030877300b2053c5cc804f093a009c06d8e53028e023403b9465004a2c9c0808aea804f000c01d969d146a016401080430fca206c00e81070ff61ff439a801300560f1c0a7804f056e012403080a726224b6c029825d0daa0594044823320ce39fa00ec00300760084021969d0fca1fec1e38049006e018451a800700aa079c0a78b99009e001400e864f0fca4dec00987fd00963fb401380fe80ab000c01d969d018e28d2024c00300765a7451a802116da031a01bc00300760084021969d0fca206c3fe87350026029c98887fb146a001c2eb8633081e000401b83c716da1b5c17c869307ee107c16c8cda8043000c030803b2d3a1f9440d87fd0e6a004c053931125b628d4327800701f600841b380d92bae01fc2d3800f00ca0154015875102da02940ff8167029e2e640c9804903da361a032c00300765a7451a87e50ffa1cd440d8013014e01fc007931125b603e4219816901f60d9caeb864f0042018404b80b5006e02cc16984bb016d0186001803b2d3a1f9495c87fd0e6a1fec0c7801380060914124801280af359424681092e09013e0018d1e8093361418b8dd68007015c0014039abae0022016c7f70c75007ea9f858b0a6617f4a37401b848a1d7c45b81110141000e027800280330f1c982400380ce091400f804901da000c003801b171e012439d873500ce091400c817b00a6193c3f29337184e06440de80a725721fec66d8195007200b49888773078e018410782f90dae024c00e841f00c9019e00c807300dd006e00d801f0106019a039c0730031020e00c8d8d00e71cd447b800880cf019c0aa406f80de000e00c81830005019e00d801f000e006422380731752001c00c844700364cdc6138067012a2d4c0ef826d16c901ce00c810b0011006e00c80490e6a01cc12481bd00350126400801922fa0122039c01900ce0b640164067800e00642238b7e80c300640a180391a12336c5f28a1f1641) (q (ReplayFast.packedGroup 3 0x3401e80150026004400c87e500e9006638c808b01aa030c09d819f0622367a009c023000e000c00287190116002c993803d002a071c32580090002003407e87f7017a04ea008c0050006002400687c700260c44745801104a1004e0008005000600240e98d9500231fdc014400b8c0a18240f14005800a000400680090ff606fc3c58014800b000400683530d6a001c0228097001204e43f487e70fee06ac0134003801200340008139000e008c3f5800b008a004400b80030032068a001c1e900c21ad40228097057204e438c80d101ae18ec2ea8087005e078c00e85d3005648b4b6b801b0006001401f8dba8023) (ReplayFast.packedGroup 1 0x3a00e4660807b003a008c0038003000a1c64045800b001e005c32c80010b2602ba000c003000a192c32980090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41620 : (runProg 6 (evenMask 217) (s41620,get4 s41620 0) p41620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41620 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6999 u92 92),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),Z4368,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1421,Z5304,Z1421,Z1421⟩,⟨(R u107 Z2271 107),(R Z6248 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z160,Z3452,Z7278,Z160⟩,⟨(R Z984 u87 87),(R Z4785 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1602,(R (R Z5477 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u113 Z2512 113),Z6438,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3637,(R Z7425 u94 94),Z320⟩,⟨Z1101,(R Z4952 u87 87),Z1101,Z1101⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨(R Z2679 u120 120),Z6718,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z472,Z3860,Z7618,Z472⟩,⟨Z1212,(R (R Z5112 u78 78) u87 87),Z1212,Z1212⟩,⟨Z2056,Z6030,Z2056,Z2056⟩,⟨(R u90 Z2976 90),(R Z6853 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3274 64),(R (R Z7059 u16 16) u94 94),(R u65 Z29 65)⟩,⟨Z811,Z4536,Z811,Z811⟩,⟨Z1474,Z5358,Z1474,Z1474⟩,⟨(R u45 Z2309 45),Z6294,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z180,Z3496,(R Z7321 u16 16),Z180⟩,⟨Z1001,(R (R (R Z4822 u56 56) u87 87) u120 120),Z1001,Z1001⟩,⟨(R u64 Z1629 64),(R Z5521 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2529 49),Z6478,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3710,(R Z7458 u94 94),(R Z352 u87 87)⟩,⟨Z1119,Z5007,Z1119,Z1119⟩,⟨Z1882,(R (R Z5785 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2725 113),(R Z6765 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z3978 u78 78),(R Z7697 u94 94),(R u107 Z542 107)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z5174 u56 56) u78 78) u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6084,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3018 43),Z6904,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R Z7108 u92 92),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1517 u94 94),Z5402,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2336 45),Z6336,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z205 1),Z3545,(R (R Z7343 u16 16) u92 92),(R u1 Z205 1)⟩,⟨Z1025,(R (R Z4864 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6542 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3761,(R Z7531 u94 94),(R Z379 u16 16)⟩,⟨(R Z1147 u94 94),Z5050,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u102 Z1979 102),(R (R Z5863 u56 56) u120 120),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u126 (R u102 Z2780 102) 126),Z6789,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4143 u78 78),(R Z7743 u92 92),(R Z590 u16 16)⟩,⟨Z1293,Z5211,Z1293,Z1293⟩,⟨(R u43 Z2214 43),(R Z6130 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3063 64),Z6934,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R Z7175 u16 16),(R u65 Z115 65)⟩,⟨(R u90 Z926 90),(R (R Z4747 u56 56) u120 120),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1579,(R Z5428 u87 87),Z1579,Z1579⟩,⟨(R Z2486 u128 128),Z6392,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z261,Z3591,Z7398,Z261⟩,⟨Z1065,(R Z4916 u78 78),Z1065,Z1065⟩,⟨Z1784,(R (R Z5668 u56 56) u120 120),Z1784,Z1784⟩,⟨Z2648,(R Z6590 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z396,Z3814,(R Z7579 u94 94),Z396⟩,⟨Z1164,(R Z5082 u78 78),Z1164,Z1164⟩,⟨Z2020,Z5984,Z2020,Z2020⟩,⟨(R (R Z2838 u87 87) u120 120),Z6821,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4252,(R Z7784 u94 94),(R u109 Z657 109)⟩,⟨Z1383,Z5257,Z1383,Z1383⟩,⟨(R u107 Z2239 107),(R Z6194 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3125 45),Z6965,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3220 64),(R Z7004 u94 94),(R u1 Z9 1)⟩,⟨Z755,(R (R (R Z4406 u56 56) u87 87) u120 120),Z755,Z755⟩,⟨Z1431,Z5311,Z1431,Z1431⟩,⟨(R u107 Z2275 107),(R (R Z6256 u16 16) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z164,Z3458,(R (R Z7297 u16 16) u92 92),Z164⟩,⟨Z989,(R Z4799 u87 87),Z989,Z989⟩,⟨Z1610,(R (R Z5490 u56 56) u120 120),Z1610,Z1610⟩,⟨(R u113 Z2516 113),(R Z6453 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z328,Z3653,Z7430,Z328⟩,⟨Z1105,(R (R Z4962 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1859,Z5744,Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R Z6722 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z489,Z3867,(R Z7647 u92 92),Z489⟩,⟨Z1222,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1222,Z1222⟩,⟨(R u102 Z2076 102),(R Z6040 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u126 Z2984 126),Z6860,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7073 u94 94),(R u65 Z34 65)⟩,⟨Z821,(R (R Z4540 u56 56) u120 120),Z821,Z821⟩,⟨Z1488,Z5363,Z1488,Z1488⟩,⟨(R u109 Z2319 109),Z6302,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z186,Z3503,(R Z7325 u16 16),Z186⟩,⟨Z1005,Z4844,Z1005,Z1005⟩,⟨Z1636,(R Z5529 u87 87),Z1636,Z1636⟩,⟨(R u113 Z2549 113),(R Z6494 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3718,Z7479,Z357⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨Z1886,(R (R Z5811 u56 56) u120 120),Z1886,Z1886⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R Z6770 u16 16) u94 94),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4032,(R Z7702 u94 94),(R u107 Z551 107)⟩,⟨Z1266,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1266,Z1266⟩,⟨Z2155,Z6102,Z2155,Z2155⟩,⟨(R u107 Z3033 107),(R Z6918 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R Z7119 u94 94),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4693 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1533,(R (R Z5408 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6352,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3550,(R (R Z7355 u16 16) u92 92),(R u65 Z225 65)⟩,⟨Z1034,Z4873,Z1034,Z1034⟩,⟨Z1745,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1745,Z1745⟩,⟨(R u49 Z2591 49),(R Z6558 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z383,Z3769,(R Z7535 u94 94),Z383⟩,⟨Z1152,(R Z5057 u78 78),Z1152,Z1152⟩,⟨(R u102 Z1988 102),Z5956,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2807,Z6800,Z2807,Z2807⟩⟩,⟨⟨Z609,(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z7761 u92 92),Z609⟩,⟨(R u90 Z1343 90),Z5221,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2226 107),Z6138,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3076,Z6938,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3405,(R Z7183 u16 16),(R u65 Z125 65)⟩,⟨Z941,(R Z4753 u78 78),Z941,Z941⟩,⟨Z1583,Z5447,Z1583,Z1583⟩,⟨(R u49 Z2494 49),(R Z6410 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z276,Z3601,(R Z7402 u94 94),Z276⟩,⟨Z1077,(R Z4923 u87 87),Z1077,Z1077⟩,⟨(R u107 Z1818 107),(R (R Z5694 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2652,Z6618,Z2652,Z2652⟩⟩,⟨⟨Z401,Z3820,(R Z7589 u92 92),Z401⟩,⟨Z1168,(R Z5087 u78 78),Z1168,Z1168⟩,⟨Z2028,(R Z5994 u94 94),Z2028,Z2028⟩,⟨(R u49 Z2902 49),(R Z6830 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z664 109),Z4294,(R Z7789 u94 94),(R u109 Z664 109)⟩,⟨Z1397,Z5265,Z1397,Z1397⟩,⟨(R u43 Z2243 43),Z6210,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6972 u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3255,Z7012,(R u65 Z21 65)⟩,⟨Z772,Z4496,Z772,Z772⟩,⟨(R Z1435 u26 26),(R Z5330 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2298 45),(R Z6264 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z172,Z3464,(R Z7303 u16 16),Z172⟩,⟨Z993,Z4806,Z993,Z993⟩,⟨(R Z1619 u87 87),(R (R Z5495 u56 56) u120 120),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2521 113),(R Z6458 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z335,Z3680,(R Z7445 u92 92),Z335⟩,⟨Z1109,(R Z4972 u87 87),Z1109,Z1109⟩,⟨Z1873,(R (R Z5757 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2700 49),Z6740,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3881,(R Z7654 u94 94),(R u90 Z505 90)⟩,⟨(R Z1226 u56 56),(R Z5145 u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2084,Z6054,Z2084,Z2084⟩,⟨(R u90 Z2988 90),Z6871,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,Z7090,(R u1 Z38 1)⟩,⟨(R Z825 u78 78),(R (R Z4606 u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1503,Z5372,Z1503,Z1503⟩,⟨(R u109 Z2323 109),(R Z6314 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z190,Z3517,(R Z7329 u16 16),Z190⟩,⟨Z1009,Z4849,Z1009,Z1009⟩,⟨(R Z1646 u16 16),(R Z5537 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2553 113),Z6510,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z3733,(R Z7502 u92 92),Z365⟩,⟨Z1134,(R (R Z5025 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1890,Z5844,Z1890,Z1890⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z6775 u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4048,(R (R Z7734 u92 92) u94 94),(R u107 Z558 107)⟩,⟨(R Z1279 u26 26),Z5196,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2177,Z6112,Z2177,Z2177⟩,⟨(R u107 Z3042 107),(R (R Z6922 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R Z7137 u94 94),(R u65 Z70 65)⟩,⟨(R Z905 u26 26),Z4698,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R Z1545 u26 26) u62 62),(R (R Z5414 u56 56) u120 120),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6362 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,(R (R Z7362 u16 16) u94 94),(R u65 Z232 65)⟩,⟨(R Z1039 u92 92),Z4895,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1756 u38 38),(R (R (R Z5581 u56 56) u87 87) u120 120),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2605 113),(R Z6572 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z387,Z3794,(R Z7568 u92 92),Z387⟩,⟨Z1156,(R Z5068 u78 78),Z1156,Z1156⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z5968 u16 16),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R Z2811 u56 56),(R Z6808 u92 92),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z616 u92 92),Z4194,(R Z7772 u94 94),(R Z616 u92 92)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5230 u87 87),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2230 107),Z6158,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6949 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R Z7206 u94 94),(R u65 Z130 65)⟩,⟨Z959,(R (R (R Z4764 u56 56) u78 78) u120 120),Z959,Z959⟩,⟨Z1587,Z5453,Z1587,Z1587⟩,⟨(R u49 Z2502 49),Z6418,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3614,Z7412,(R u102 Z286 102)⟩,⟨Z1093,Z4934,Z1093,Z1093⟩,⟨Z1833,(R (R Z5702 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2663,Z6678,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z423 1),Z3842,(R Z7599 u94 94),(R u1 Z423 1)⟩,⟨Z1173,(R Z5097 u78 78),Z1173,Z1173⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨Z2942,(R Z6842 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),(R Z4314 u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1407 u92 92),(R (R Z5273 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2247 43),Z6226,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),Z6976,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3262 u128 128),Z7041,(R u65 Z25 65)⟩,⟨Z776,(R (R Z4500 u56 56) u120 120),Z776,Z776⟩,⟨Z1467,(R Z5337 u87 87),Z1467,Z1467⟩,⟨(R u45 Z2304 45),(R Z6278 u16 16),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z176,Z3489,(R (R Z7311 u16 16) u94 94),Z176⟩,⟨Z997,Z4812,Z997,Z997⟩,⟨(R Z1624 u87 87),Z5500,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2525 49),Z6466,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z3688,(R Z7454 u94 94),Z348⟩,⟨Z1113,Z4992,Z1113,Z1113⟩,⟨Z1878,Z5774,Z1878,Z1878⟩,⟨(R u113 Z2714 113),Z6751,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3886,(R Z7658 u94 94),(R u43 Z519 43)⟩,⟨Z1241,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1241,Z1241⟩,⟨Z2093,(R Z6066 u94 94),Z2093,Z2093⟩,⟨Z2999,Z6888,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R Z7098 u94 94),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),(R (R Z4660 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5386 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2327 109),Z6328,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z194,Z3525,(R Z7335 u16 16),Z194⟩,⟨Z1018,Z4858,Z1018,Z1018⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5544 u87 87),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z6534 u92 92) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3756,(R Z7513 u94 94),(R Z374 u16 16)⟩,⟨(R Z1143 u94 94),(R (R Z5043 u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1930 109),Z5854,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u102 Z2770 102),(R Z6783 u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z579,(R (R Z4106 u56 56) u120 120),(R (R Z7738 u92 92) u94 94),Z579⟩,⟨(R u90 Z1286 90),(R (R Z5204 u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2203 u110 110),Z6120,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3052,(R Z6928 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,(R Z7141 u94 94),(R u1 Z91 1)⟩,⟨(R u90 Z920 90),(R (R Z4712 u56 56) u120 120),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1575,(R Z5421 u87 87),Z1575,Z1575⟩,⟨(R (R Z2482 u110 110) u128 128),Z6372,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z244,Z3582,(R (R Z7366 u16 16) u94 94),Z244⟩,⟨Z1044,(R Z4905 u78 78),Z1044,Z1044⟩,⟨Z1771,Z5658,Z1771,Z1771⟩,⟨(R u113 Z2616 113),(R Z6582 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z391,Z3800,Z7572,Z391⟩,⟨Z1160,(R Z5076 u78 78),Z1160,Z1160⟩,⟨Z2006,Z5976,Z2006,Z2006⟩,⟨(R Z2834 u120 120),Z6813,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4237 u56 56) u120 120),(R Z7778 u94 94),(R u45 Z625 45)⟩,⟨Z1361,Z5247,Z1361,Z1361⟩,⟨(R u107 Z2235 107),Z6178,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3105,(R Z6961 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z152,Z3434,(R (R Z7248 u92 92) u94 94),Z152⟩,⟨Z971,(R Z4770 u87 87),Z971,Z971⟩,⟨Z1591,Z5463,Z1591,Z1591⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3620,Z7417,Z300⟩,⟨Z1097,Z4942,Z1097,Z1097⟩,⟨Z1841,Z5714,Z1841,Z1841⟩,⟨Z2674,Z6714,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R Z7603 u94 94),(R u65 Z449 65)⟩,⟨Z1204,(R (R Z5105 u78 78) u87 87),Z1204,Z1204⟩,⟨Z2047,Z6012,Z2047,Z2047⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6849 u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨(R Z1411 u92 92),(R (R Z5294 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2251 43),(R Z6240 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R Z6983 u94 94),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,(R Z7001 u94 94),(R u1 Z4 1)⟩,⟨Z750,(R Z4375 u87 87),Z750,Z750⟩,⟨Z1422,Z5306,Z1422,Z1422⟩,⟨(R u107 Z2272 107),(R Z6250 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z161,Z3454,(R Z7293 u16 16),Z161⟩,⟨(R Z985 u87 87),Z4790,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1604,Z5478,Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z321,Z3639,Z7426,Z321⟩,⟨Z1102,Z4954,Z1102,Z1102⟩,⟨Z1853,(R (R Z5739 u56 56) u120 120),Z1853,Z1853⟩,⟨(R Z2680 u120 120),Z6719,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z480 u26 26),Z3861,Z7623,(R Z480 u26 26)⟩,⟨Z1213,(R Z5127 u78 78),Z1213,Z1213⟩,⟨Z2058,Z6032,Z2058,Z2058⟩,⟨(R u126 Z2978 126),(R Z6854 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3283 64),(R Z7063 u16 16),(R u65 Z30 65)⟩,⟨Z812,(R (R Z4537 u56 56) u120 120),Z812,Z812⟩,⟨Z1475,(R (R Z5359 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u45 Z2310 45),Z6296,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z181,Z3498,(R (R Z7322 u16 16) u92 92),Z181⟩,⟨Z1002,(R Z4823 u87 87),Z1002,Z1002⟩,⟨Z1630,(R Z5522 u87 87),Z1630,Z1630⟩,⟨(R u49 Z2530 49),Z6480,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3712,Z7462,Z353⟩,⟨Z1122,(R (R Z5008 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1883,(R (R Z5798 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u113 Z2726 113),(R Z6766 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3990,(R Z7698 u94 94),(R u107 Z545 107)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R Z5179 u56 56) u78 78) u120 120),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6086,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3021,Z6905,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R Z7109 u94 94),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4680 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1521,Z5403,Z1521,Z1521⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6338,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3546,(R (R Z7344 u16 16) u94 94),(R u1 Z206 1)⟩,⟨Z1027,Z4865,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6550 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,Z3763,(R Z7532 u94 94),Z380⟩,⟨Z1149,(R (R Z5051 u56 56) u120 120),Z1149,Z1149⟩,⟨(R u102 Z1981 102),(R (R Z5865 u56 56) u120 120),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2787,Z6794,Z2787,Z2787⟩⟩,⟨⟨(R Z591 u16 16),(R Z4144 u78 78),(R Z7744 u92 92),(R Z591 u16 16)⟩,⟨Z1306,Z5217,Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R Z6132 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3065 64),Z6935,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R (R Z7178 u16 16) u92 92),(R u65 Z116 65)⟩,⟨(R u90 Z927 90),Z4748,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1580,(R Z5430 u87 87),Z1580,Z1580⟩,⟨(R u49 Z2490 49),Z6402,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z268,Z3595,Z7399,Z268⟩,⟨Z1067,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1067,Z1067⟩,⟨(R u43 Z1789 43),Z5669,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2649 u56 56),(R Z6592 u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z397,Z3816,Z7580,Z397⟩,⟨Z1165,(R Z5083 u78 78),Z1165,Z1165⟩,⟨Z2021,Z5986,Z2021,Z2021⟩,⟨(R Z2839 u87 87),Z6823,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4258 u87 87),(R Z7785 u94 94),(R u109 Z659 109)⟩,⟨Z1384,Z5258,Z1384,Z1384⟩,⟨(R u107 Z2240 107),(R Z6198 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3127 u62 62),Z6966,(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3222,(R Z7005 u94 94),(R u1 Z18 1)⟩,⟨Z758,(R (R (R Z4408 u56 56) u87 87) u120 120),Z758,Z758⟩,⟨Z1432,(R (R Z5323 u56 56) u120 120),Z1432,Z1432⟩,⟨(R u107 Z2276 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z165,Z3460,(R (R Z7298 u16 16) u94 94),Z165⟩,⟨Z990,Z4801,Z990,Z990⟩,⟨Z1611,Z5491,Z1611,Z1611⟩,⟨(R u113 Z2517 113),(R Z6454 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z3654,(R Z7435 u94 94),Z330⟩,⟨Z1106,Z4963,Z1106,Z1106⟩,⟨Z1862,Z5746,Z1862,Z1862⟩,⟨(R u49 Z2692 49),Z6725,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3868,(R Z7650 u92 92),(R u90 Z495 90)⟩,⟨(R Z1223 u56 56),(R Z5135 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u102 Z2077 102),Z6042,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z6863,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z7077,Z35⟩,⟨Z822,(R (R Z4574 u56 56) u120 120),Z822,Z822⟩,⟨Z1489,Z5368,Z1489,Z1489⟩,⟨(R u109 Z2320 109),Z6304,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z187,Z3505,(R Z7326 u16 16),Z187⟩,⟨Z1006,(R (R Z4845 u56 56) u120 120),Z1006,Z1006⟩,⟨(R u64 Z1638 64),(R Z5531 u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2550 113),(R Z6498 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3719,Z7480,Z359⟩,⟨Z1128,(R (R Z5017 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1887,(R (R Z5813 u56 56) u120 120),Z1887,Z1887⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6772 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4034 u56 56) u120 120),Z7705,(R u107 Z554 107)⟩,⟨(R Z1275 u26 26),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2174,(R Z6106 u16 16),Z2174,Z2174⟩,⟨(R u107 Z3035 107),(R Z6919 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,Z7125,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4694 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1540 u26 26),Z5409,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6354,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3553,(R (R Z7357 u16 16) u92 92),(R u65 Z226 65)⟩,⟨(R Z1036 u92 92),(R (R Z4885 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1746,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1746,Z1746⟩,⟨(R u113 Z2602 113),(R Z6560 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z384,Z3773,(R Z7536 u94 94),Z384⟩,⟨Z1153,(R (R Z5059 u78 78) u87 87),Z1153,Z1153⟩,⟨(R (R u102 Z1990 102) u110 110),Z5960,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R Z2808 u56 56),Z6801,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4178 u78 78),(R Z7769 u94 94),(R Z612 u92 92)⟩,⟨(R u90 Z1353 90),(R Z5223 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2227 107),Z6140,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3080,Z6940,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R Z7184 u16 16),(R u65 Z126 65)⟩,⟨Z954,(R (R Z4754 u78 78) u87 87),Z954,Z954⟩,⟨Z1584,Z5449,Z1584,Z1584⟩,⟨(R u49 Z2495 49),(R Z6412 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3602,Z7406,(R u102 Z277 102)⟩,⟨(R Z1089 u87 87),Z4927,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z5698 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2653 u56 56),Z6620,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z402,Z3823,(R Z7592 u92 92),Z402⟩,⟨Z1169,(R (R Z5088 u78 78) u87 87),Z1169,Z1169⟩,⟨Z2029,(R Z5996 u94 94),Z2029,Z2029⟩,⟨(R u113 Z2928 113),Z6833,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4298 u56 56) u120 120),(R Z7791 u94 94),(R Z665 u78 78)⟩,⟨Z1401,Z5267,Z1401,Z1401⟩,⟨(R u43 Z2244 43),Z6214,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6973 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3258 u128 128),Z7027,(R u65 Z22 65)⟩,⟨Z773,(R (R Z4497 u56 56) u120 120),Z773,Z773⟩,⟨(R Z1436 u26 26),(R Z5331 u87 87),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 Z2299 45),(R Z6266 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z173,Z3465,(R Z7304 u16 16),Z173⟩,⟨Z994,Z4808,Z994,Z994⟩,⟨Z1621,Z5496,Z1621,Z1621⟩,⟨Z2522,(R Z6459 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z341,Z3682,(R Z7448 u92 92),Z341⟩,⟨Z1110,(R (R (R Z4975 u56 56) u87 87) u120 120),Z1110,Z1110⟩,⟨Z1874,Z5758,Z1874,Z1874⟩,⟨(R u113 Z2708 113),Z6742,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3882,(R Z7655 u94 94),(R Z507 u78 78)⟩,⟨(R Z1227 u56 56),(R Z5147 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u102 Z2086 102),Z6056,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u126 Z2989 126),Z6872,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3322,Z7092,(R u1 Z39 1)⟩,⟨(R Z826 u78 78),(R (R Z4608 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1506,Z5375,Z1506,Z1506⟩,⟨(R u109 Z2324 109),(R Z6316 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3519,(R Z7330 u16 16),Z191⟩,⟨Z1014,Z4854,Z1014,Z1014⟩,⟨Z1659,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6514,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3735,(R Z7503 u94 94),Z366⟩,⟨Z1137,Z5026,Z1137,Z1137⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5847 u56 56) u120 120),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z6779,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z559,Z4076,(R (R Z7735 u92 92) u94 94),Z559⟩,⟨(R u90 Z1281 90),Z5197,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2178,Z6114,Z2178,Z2178⟩,⟨(R u107 Z3044 107),(R (R Z6923 u16 16) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,(R Z7138 u94 94),(R u65 Z71 65)⟩,⟨Z906,Z4700,Z906,Z906⟩,⟨Z1572,Z5416,Z1572,Z1572⟩,⟨Z2435,(R Z6364 u92 92),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3574,(R (R Z7363 u16 16) u94 94),(R u65 Z233 65)⟩,⟨(R Z1040 u92 92),(R (R Z4898 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z1768 102),(R (R (R Z5583 u56 56) u87 87) u120 120),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2612 113),(R Z6574 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z388,Z3795,(R Z7569 u94 94),Z388⟩,⟨Z1157,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1157,Z1157⟩,⟨(R (R u102 Z1995 102) u110 110),Z5970,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R Z2812 u56 56),(R Z6809 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z617 u92 92),Z4196,(R Z7773 u94 94),(R Z617 u92 92)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R (R Z5231 u56 56) u87 87) u120 120),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2232 107),Z6160,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3102 u92 92),(R Z6950 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z139,Z3418,Z7215,Z139⟩,⟨Z960,(R Z4765 u78 78),Z960,Z960⟩,⟨Z1588,Z5459,Z1588,Z1588⟩,⟨(R u49 Z2505 49),Z6420,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3615,(R Z7413 u92 92),(R u102 Z289 102)⟩,⟨(R Z1094 u87 87),(R Z4938 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1837,(R (R Z5704 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2664,Z6680,Z2664,Z2664⟩⟩,⟨⟨Z429,Z3843,(R Z7600 u94 94),Z429⟩,⟨Z1201,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1201,Z1201⟩,⟨Z2043,Z6007,Z2043,Z2043⟩,⟨Z2946,(R Z6843 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),Z4322,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1408 u92 92),Z5274,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2248 43),(R Z6234 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3150 109),Z6977,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3263,(R Z7044 u94 94),(R u65 Z26 65)⟩,⟨Z808,Z4502,Z808,Z808⟩,⟨Z1468,(R Z5339 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2306 45),(R Z6280 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z177,Z3491,(R Z7315 u16 16),Z177⟩,⟨Z998,(R Z4815 u87 87),Z998,Z998⟩,⟨Z1625,(R (R Z5503 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z6470,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3690,(R Z7455 u94 94),(R Z349 u87 87)⟩,⟨Z1114,(R (R Z4998 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1879,(R (R Z5775 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R Z6755 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3887,Z7675,(R u43 Z521 43)⟩,⟨Z1244,(R Z5154 u78 78),Z1244,Z1244⟩,⟨(R Z2100 u120 120),(R Z6068 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3005 43),Z6889,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z7101,(R u1 Z43 1)⟩,⟨Z830,Z4673,Z830,Z830⟩,⟨(R Z1514 u94 94),Z5387,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6330,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u1 Z195 1),Z3528,(R Z7338 u16 16),(R u1 Z195 1)⟩,⟨Z1019,Z4859,Z1019,Z1019⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R (R Z5547 u56 56) u87 87) u120 120),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2558 113),(R (R Z6536 u92 92) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3758,Z7517,(R Z375 u16 16)⟩,⟨Z1144,Z5044,Z1144,Z1144⟩,⟨(R u109 Z1931 109),Z5856,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R Z6784 u94 94),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4108 u56 56) u120 120),(R (R Z7739 u92 92) u94 94),(R Z586 u16 16)⟩,⟨(R u90 Z1287 90),Z5207,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2204 u110 110),Z6122,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3056,(R Z6930 u16 16),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R Z7142 u94 94),(R u1 Z100 1)⟩,⟨Z922,(R (R Z4718 u56 56) u120 120),Z922,Z922⟩,⟨Z1576,(R Z5424 u87 87),Z1576,Z1576⟩,⟨(R Z2483 u110 110),Z6382,(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z247,Z3585,(R (R Z7367 u16 16) u94 94),Z247⟩,⟨Z1057,(R Z4906 u78 78),Z1057,Z1057⟩,⟨(R u102 Z1774 102),(R (R Z5659 u56 56) u120 120),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2617 113),(R Z6584 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z393,Z3810,Z7573,Z393⟩,⟨Z1161,(R Z5077 u78 78),Z1161,Z1161⟩,⟨Z2015,Z5978,Z2015,Z2015⟩,⟨(R (R Z2835 u87 87) u120 120),Z6815,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4238 u56 56) u120 120),(R Z7779 u94 94),(R u45 Z627 45)⟩,⟨Z1362,Z5248,Z1362,Z1362⟩,⟨(R u107 Z2236 107),Z6182,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3119 45),(R Z6962 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z156,Z3436,(R Z7249 u92 92),Z156⟩,⟨Z972,Z4774,Z972,Z972⟩,⟨Z1592,(R (R Z5469 u56 56) u120 120),Z1592,Z1592⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z308,Z3632,Z7418,Z308⟩,⟨Z1098,Z4946,Z1098,Z1098⟩,⟨Z1844,Z5716,Z1844,Z1844⟩,⟨(R Z2675 u120 120),(R Z6715 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z455,Z3852,Z7607,Z455⟩,⟨Z1206,(R (R Z5108 u78 78) u87 87),Z1206,Z1206⟩,⟨Z2048,Z6014,Z2048,Z2048⟩,⟨(R Z2970 u26 26),(R Z6850 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4354 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1418,Z5295,Z1418,Z1418⟩,⟨(R u43 Z2252 43),(R Z6242 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R Z6992 u92 92) u94 94),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3216 64),(R Z7002 u94 94),(R u1 Z5 1)⟩,⟨Z752,(R Z4378 u87 87),Z752,Z752⟩,⟨Z1423,(R (R Z5307 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2273 107),(R (R Z6253 u16 16) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z162,Z3455,(R Z7294 u16 16),Z162⟩,⟨Z986,(R (R Z4795 u56 56) u120 120),Z986,Z986⟩,⟨Z1605,Z5480,Z1605,Z1605⟩,⟨(R u113 Z2514 113),Z6442,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z323,Z3641,Z7428,Z323⟩,⟨Z1103,Z4960,Z1103,Z1103⟩,⟨Z1856,Z5740,Z1856,Z1856⟩,⟨Z2681,Z6720,Z2681,Z2681⟩⟩,⟨⟨(R Z483 u26 26),Z3862,(R Z7634 u94 94),(R Z483 u26 26)⟩,⟨Z1215,(R Z5132 u78 78),Z1215,Z1215⟩,⟨Z2067,Z6034,Z2067,Z2067⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6857,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7065 u16 16),(R u65 Z31 65)⟩,⟨Z813,(R (R Z4538 u56 56) u120 120),Z813,Z813⟩,⟨Z1477,Z5360,Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z6298,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z184,Z3500,(R (R Z7323 u16 16) u94 94),Z184⟩,⟨Z1003,(R Z4825 u87 87),Z1003,Z1003⟩,⟨(R u64 Z1632 64),(R Z5527 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2531 49),Z6482,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3715,Z7463,Z354⟩,⟨Z1124,Z5009,Z1124,Z1124⟩,⟨Z1884,(R (R Z5803 u56 56) u120 120),Z1884,Z1884⟩,⟨Z2731,(R Z6768 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),Z3992,(R Z7700 u94 94),(R u107 Z547 107)⟩,⟨(R Z1253 u120 120),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6088,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3028 107),(R Z6908 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z7113,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4684,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1522,(R (R Z5404 u56 56) u120 120),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6340,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3547,(R (R (R Z7353 u16 16) u92 92) u94 94),(R u1 Z213 1)⟩,⟨Z1028,Z4867,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5571 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6552 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z381,Z3764,(R Z7533 u94 94),Z381⟩,⟨Z1150,(R (R Z5053 u56 56) u120 120),Z1150,Z1150⟩,⟨(R u102 Z1982 102),(R (R Z5870 u56 56) u120 120),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2803,(R Z6796 u92 92),Z2803,Z2803⟩⟩,⟨⟨Z596,(R Z4172 u78 78),(R Z7754 u92 92),Z596⟩,⟨(R u90 Z1341 90),(R (R Z5218 u56 56) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2224 43),(R Z6134 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3067,(R Z6936 u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R (R Z7179 u16 16) u94 94),(R u65 Z117 65)⟩,⟨Z932,Z4750,Z932,Z932⟩,⟨Z1581,Z5443,Z1581,Z1581⟩,⟨(R u49 Z2491 49),Z6404,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3598,Z7400,(R Z270 u38 38)⟩,⟨Z1068,(R Z4918 u78 78),Z1068,Z1068⟩,⟨(R u43 Z1793 43),(R (R Z5676 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2650 u56 56),(R Z6594 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z398,Z3817,Z7583,Z398⟩,⟨Z1166,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1166,Z1166⟩,⟨Z2025,(R Z5990 u92 92),Z2025,Z2025⟩,⟨Z2893,Z6824,Z2893,Z2893⟩⟩,⟨⟨(R u109 Z660 109),Z4266,(R Z7787 u94 94),(R u109 Z660 109)⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨(R u107 Z2241 107),Z6202,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6967,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,(R Z7006 u94 94),(R u65 Z19 65)⟩,⟨Z764,Z4470,Z764,Z764⟩,⟨Z1433,(R Z5328 u87 87),Z1433,Z1433⟩,⟨(R u107 Z2277 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z166,Z3462,(R Z7301 u16 16),Z166⟩,⟨Z991,Z4803,Z991,Z991⟩,⟨Z1614,Z5493,Z1614,Z1614⟩,⟨(R u113 Z2518 113),(R Z6456 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z3656,Z7436,Z331⟩,⟨Z1107,(R Z4968 u87 87),Z1107,Z1107⟩,⟨Z1863,(R (R Z5747 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2693 49),(R Z6738 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3875,(R Z7652 u94 94),(R u90 Z499 90)⟩,⟨(R Z1224 u56 56),(R Z5143 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u102 Z2079 102),Z6044,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2986,Z6869,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R Z7085 u92 92),(R u1 Z36 1)⟩,⟨Z823,(R (R Z4576 u56 56) u120 120),Z823,Z823⟩,⟨Z1490,(R (R Z5369 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u109 Z2321 109),(R Z6310 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z188,Z3506,(R Z7327 u16 16),Z188⟩,⟨Z1007,Z4846,Z1007,Z1007⟩,⟨(R u64 Z1640 64),(R Z5532 u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2551 113),Z6502,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3721,(R Z7492 u94 94),Z360⟩,⟨Z1131,Z5018,Z1131,Z1131⟩,⟨Z1888,(R (R Z5839 u56 56) u120 120),Z1888,Z1888⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6773 u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4036 u56 56) u120 120),Z7707,(R u107 Z556 107)⟩,⟨(R Z1276 u26 26),(R Z5191 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2175,(R Z6108 u16 16),Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R Z6920 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R (R Z7128 u92 92) u94 94),(R u65 Z68 65)⟩,⟨Z883,(R (R Z4695 u56 56) u120 120),Z883,Z883⟩,⟨(R (R Z1541 u26 26) u62 62),Z5411,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6356,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3555,(R (R Z7358 u16 16) u92 92),(R u65 Z227 65)⟩,⟨(R Z1037 u92 92),(R (R Z4890 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1754 u38 38),(R Z5578 u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2603 113),(R Z6562 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z385,Z3774,Z7543,Z385⟩,⟨Z1154,(R Z5066 u78 78),Z1154,Z1154⟩,⟨(R (R u102 Z1991 102) u110 110),Z5962,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R Z2809 u56 56),Z6806,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4180 u78 78),(R Z7770 u94 94),(R Z614 u92 92)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5224 u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2228 107),Z6150,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3092,Z6941,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R Z7193 u94 94),(R u65 Z127 65)⟩,⟨Z957,(R Z4758 u78 78),Z957,Z957⟩,⟨Z1585,(R (R Z5450 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u49 Z2496 49),(R Z6414 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3603,Z7407,(R u102 Z283 102)⟩,⟨(R Z1090 u87 87),Z4930,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),Z5699,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u56 56),Z6638,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z405,Z3825,(R Z7597 u94 94),Z405⟩,⟨Z1170,(R Z5090 u78 78),Z1170,Z1170⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨(R u113 Z2934 113),(R (R Z6839 u92 92) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z688,(R (R Z4300 u56 56) u120 120),Z7798,Z688⟩,⟨Z1403,Z5270,Z1403,Z1403⟩,⟨(R u43 Z2245 43),Z6218,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3143 109),Z6974,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3260 u128 128),Z7029,(R u65 Z23 65)⟩,⟨Z774,(R (R Z4498 u56 56) u120 120),Z774,Z774⟩,⟨(R Z1439 u26 26),(R Z5335 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2300 45),(R Z6274 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z174,Z3467,(R Z7307 u16 16),Z174⟩,⟨Z995,(R (R Z4809 u56 56) u120 120),Z995,Z995⟩,⟨(R Z1622 u87 87),Z5498,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2523 49),(R Z6460 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z344,Z3683,(R Z7449 u92 92),Z344⟩,⟨Z1111,(R Z4976 u87 87),Z1111,Z1111⟩,⟨Z1875,(R (R Z5770 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z6743,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z512,Z3884,(R Z7656 u94 94),Z512⟩,⟨Z1238,(R Z5151 u78 78),Z1238,Z1238⟩,⟨(R u102 Z2088 102),(R Z6062 u92 92),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z6885 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,Z7095,(R u1 Z40 1)⟩,⟨(R Z827 u78 78),Z4650,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1507,(R (R Z5378 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z6318,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z192,Z3521,(R (R Z7333 u16 16) u92 92),Z192⟩,⟨Z1015,(R (R Z4855 u56 56) u120 120),Z1015,Z1015⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5539 u87 87),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z369,Z3737,Z7507,Z369⟩,⟨Z1140,(R (R Z5038 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5849 u56 56) u120 120),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6780,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z565,Z4102,(R (R Z7736 u92 92) u94 94),Z565⟩,⟨(R u90 Z1283 90),Z5199,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2201,Z6116,Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R Z6925 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z88,Z3378,(R Z7139 u94 94),Z88⟩,⟨(R Z907 u26 26),(R (R Z4709 u56 56) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1573,(R Z5419 u87 87),Z1573,Z1573⟩,⟨(R Z2457 u16 16),(R Z6366 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z237 65),Z3575,(R (R Z7364 u16 16) u94 94),(R u65 Z237 65)⟩,⟨(R Z1041 u92 92),(R (R Z4900 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z1769 102),(R Z5585 u87 87),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2613 113),(R Z6578 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z389,Z3797,Z7570,Z389⟩,⟨Z1158,(R Z5070 u78 78),Z1158,Z1158⟩,⟨Z1996,Z5972,Z1996,Z1996⟩,⟨Z2827,Z6810,Z2827,Z2827⟩⟩,⟨⟨Z618,Z4230,(R Z7776 u94 94),Z618⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5232 u87 87),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2233 107),(R Z6170 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6959,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3432,(R Z7218 u94 94),Z141⟩,⟨Z962,Z4768,Z962,Z962⟩,⟨Z1589,(R (R Z5460 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3616,(R Z7414 u94 94),(R u102 Z292 102)⟩,⟨Z1095,Z4940,Z1095,Z1095⟩,⟨Z1838,Z5712,Z1838,Z1838⟩,⟨Z2668,Z6682,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z437 65),Z3845,(R Z7601 u94 94),(R u65 Z437 65)⟩,⟨Z1202,(R Z5099 u78 78),Z1202,Z1202⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨Z2949,(R Z6845 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R Z695 u16 16),Z4326,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1409 u92 92),Z5276,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2249 43),(R Z6236 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),Z6978,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3270 64),(R Z7055 u16 16),(R u65 Z27 65)⟩,⟨Z809,Z4504,Z809,Z809⟩,⟨Z1471,Z5352,Z1471,Z1471⟩,⟨(R u45 Z2307 45),(R Z6284 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z178,Z3493,(R Z7317 u16 16),Z178⟩,⟨Z999,(R Z4816 u87 87),Z999,Z999⟩,⟨Z1626,(R (R Z5505 u56 56) u120 120),Z1626,Z1626⟩,⟨(R u49 Z2527 49),Z6474,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3707,(R Z7456 u94 94),(R Z350 u87 87)⟩,⟨Z1115,Z5002,Z1115,Z1115⟩,⟨Z1880,(R (R Z5779 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2719 113),Z6758,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3889,Z7680,(R u43 Z522 43)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6072,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3009 43),(R Z6892 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z7102,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4674,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1515 u94 94),Z5398,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),Z6332,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3536,(R Z7339 u16 16),(R u1 Z200 1)⟩,⟨Z1021,Z4861,Z1021,Z1021⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5548 u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2575,(R Z6538 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R Z377 u16 16),Z3759,(R (R Z7522 u92 92) u94 94),(R Z377 u16 16)⟩,⟨(R Z1145 u94 94),(R (R Z5047 u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u102 Z1972 102),(R (R Z5857 u56 56) u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u126 Z2778 126),Z6785,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4124 u78 78),(R Z7741 u92 92),(R Z587 u16 16)⟩,⟨(R u90 Z1290 90),(R Z5208 u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z2206 u110 110),Z6124,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u64 Z3059 64),Z6932,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,Z7149,(R u1 Z101 1)⟩,⟨(R u90 Z923 90),(R (R Z4720 u56 56) u120 120),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1577,(R Z5425 u87 87),Z1577,Z1577⟩,⟨(R (R Z2484 u110 110) u128 128),Z6386,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z249,Z3586,(R (R Z7368 u16 16) u94 94),Z249⟩,⟨Z1063,(R Z4909 u78 78),Z1063,Z1063⟩,⟨(R u102 Z1775 102),Z5660,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2626,(R Z6586 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z394,Z3811,Z7574,Z394⟩,⟨Z1162,(R Z5078 u78 78),Z1162,Z1162⟩,⟨Z2017,Z5980,Z2017,Z2017⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6819 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4239 u56 56) u120 120),(R Z7782 u94 94),(R u45 Z628 45)⟩,⟨Z1365,(R (R Z5254 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u107 Z2237 107),Z6186,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3121 45),Z6963,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z158,Z3439,(R Z7257 u94 94),Z158⟩,⟨Z982,(R (R Z4780 u56 56) u120 120),Z982,Z982⟩,⟨Z1599,Z5474,Z1599,Z1599⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z309,Z3633,Z7419,Z309⟩,⟨Z1099,(R (R Z4948 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1847,(R (R Z5721 u56 56) u120 120),Z1847,Z1847⟩,⟨(R Z2676 u120 120),Z6716,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z459,Z3854,Z7608,Z459⟩,⟨Z1207,(R (R Z5110 u78 78) u87 87),Z1207,Z1207⟩,⟨Z2049,Z6018,Z2049,Z2049⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z6851 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4356 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1419,(R (R Z5299 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u107 Z2269 107),(R Z6244 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R Z6993 u92 92),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3218 64),(R Z7003 u94 94),(R u1 Z8 1)⟩,⟨Z753,(R Z4404 u87 87),Z753,Z753⟩,⟨Z1430,(R (R Z5309 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u107 Z2274 107),(R (R Z6254 u16 16) u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z163,Z3456,(R Z7295 u16 16),Z163⟩,⟨(R Z988 u87 87),Z4796,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1608,Z5489,Z1608,Z1608⟩,⟨(R u113 Z2515 113),Z6450,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z326,Z3652,Z7429,Z326⟩,⟨Z1104,Z4961,Z1104,Z1104⟩,⟨Z1857,(R (R Z5743 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R Z6721 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3866,(R (R Z7643 u92 92) u94 94),(R u90 Z488 90)⟩,⟨Z1218,(R Z5133 u78 78),Z1218,Z1218⟩,⟨(R (R Z2075 u38 38) u56 56),(R Z6038 u16 16),(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨(R u126 Z2983 126),Z6858,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R Z3287 u62 62) 64),Z7069,(R u65 Z32 65)⟩,⟨Z820,(R (R Z4539 u56 56) u120 120),Z820,Z820⟩,⟨Z1487,Z5362,Z1487,Z1487⟩,⟨(R u45 Z2312 45),Z6300,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z185,Z3501,(R Z7324 u16 16),Z185⟩,⟨Z1004,Z4839,Z1004,Z1004⟩,⟨(R u64 Z1634 64),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2532 49),Z6486,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3716,Z7474,Z356⟩,⟨Z1125,Z5014,Z1125,Z1125⟩,⟨Z1885,(R (R Z5807 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2734,(R (R Z6769 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),Z4016,(R Z7701 u94 94),(R u107 Z548 107)⟩,⟨Z1254,(R Z5184 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6092,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3031 107),(R Z6917 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,Z7115,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4692,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1527,Z5405,Z1527,Z1527⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6350,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3548,(R (R Z7354 u16 16) u92 92),(R u65 Z221 65)⟩,⟨Z1031,(R (R Z4872 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1731,(R Z5572 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R Z6554 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z382,Z3765,(R Z7534 u94 94),Z382⟩,⟨Z1151,Z5055,Z1151,Z1151⟩,⟨(R u102 Z1985 102),Z5954,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2806,(R Z6797 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z602,(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z7756 u92 92),Z602⟩,⟨(R u90 Z1342 90),Z5219,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2225 43),(R Z6136 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3070 64),(R Z6937 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R Z7181 u16 16),(R u65 Z118 65)⟩,⟨Z936,(R Z4752 u78 78),Z936,Z936⟩,⟨Z1582,Z5445,Z1582,Z1582⟩,⟨(R u49 Z2492 49),Z6406,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3599,(R Z7401 u92 92),(R Z272 u38 38)⟩,⟨Z1076,Z4922,Z1076,Z1076⟩,⟨(R u107 Z1815 107),(R (R Z5689 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2651 u56 56),Z6616,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z399,Z3818,(R (R Z7588 u92 92) u94 94),Z399⟩,⟨Z1167,(R Z5085 u78 78),Z1167,Z1167⟩,⟨Z2026,(R Z5992 u92 92),Z2026,Z2026⟩,⟨(R u49 Z2898 49),Z6826,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u109 Z663 109),Z4270,(R Z7788 u94 94),(R u109 Z663 109)⟩,⟨Z1386,(R (R Z5264 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6969,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3252,(R Z7007 u94 94),(R u65 Z20 65)⟩,⟨Z767,Z4472,Z767,Z767⟩,⟨(R Z1434 u26 26),(R Z5329 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2278 107),(R Z6262 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z167,Z3463,(R Z7302 u16 16),Z167⟩,⟨Z992,Z4804,Z992,Z992⟩,⟨Z1617,Z5494,Z1617,Z1617⟩,⟨(R u113 Z2520 113),(R Z6457 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z333,Z3660,(R (R Z7444 u92 92) u94 94),Z333⟩,⟨Z1108,(R Z4970 u87 87),Z1108,Z1108⟩,⟨Z1869,(R (R Z5749 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R Z6739 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3880,(R Z7653 u94 94),(R u90 Z501 90)⟩,⟨(R Z1225 u56 56),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2082,Z6050,Z2082,Z2082⟩,⟨(R u90 Z2987 90),Z6870,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R Z7086 u94 94),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z4578,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1492,Z5370,Z1492,Z1492⟩,⟨(R u109 Z2322 109),(R Z6312 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3512,(R Z7328 u16 16),Z189⟩,⟨Z1008,Z4848,Z1008,Z1008⟩,⟨(R u64 Z1643 64),(R Z5535 u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2552 113),Z6506,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,Z3724,Z7493,Z363⟩,⟨Z1133,Z5023,Z1133,Z1133⟩,⟨Z1889,(R (R Z5843 u56 56) u120 120),Z1889,Z1889⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R Z6774 u16 16),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4040,(R (R Z7733 u92 92) u94 94),(R u107 Z557 107)⟩,⟨(R Z1278 u26 26),(R Z5194 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2176,Z6110,Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R Z6921 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R Z7129 u92 92),(R u65 Z69 65)⟩,⟨(R Z904 u26 26),(R (R Z4696 u56 56) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1542 u26 26) u62 62),(R (R Z5412 u56 56) u120 120),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6358,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3557,(R (R Z7360 u16 16) u92 92),(R u65 Z231 65)⟩,⟨Z1038,(R (R Z4894 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1755,(R Z5580 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z6570 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z3793,Z7554,Z386⟩,⟨Z1155,(R Z5067 u78 78),Z1155,Z1155⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z5966 u16 16),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R Z2810 u56 56),Z6807,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4188 u78 78),(R Z7771 u94 94),(R Z615 u92 92)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5225 u87 87),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2229 107),Z6152,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6942,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3415,Z7203,(R u65 Z128 65)⟩,⟨Z958,(R Z4759 u78 78),Z958,Z958⟩,⟨Z1586,Z5451,Z1586,Z1586⟩,⟨(R u49 Z2499 49),(R Z6416 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z285,Z3613,Z7411,Z285⟩,⟨(R Z1091 u87 87),(R (R Z4933 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),Z5701,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2662,Z6674,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R Z7598 u94 94),(R u1 Z414 1)⟩,⟨Z1172,(R Z5091 u78 78),Z1172,Z1172⟩,⟨Z2035,Z6005,Z2035,Z2035⟩,⟨(R u113 Z2937 113),(R Z6840 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4302,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1404,Z5271,Z1404,Z1404⟩,⟨(R u43 Z2246 43),Z6222,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),Z6975,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3261 u128 128),Z7032,(R u65 Z24 65)⟩,⟨Z775,(R (R Z4499 u56 56) u120 120),Z775,Z775⟩,⟨Z1466,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R Z6276 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z175,Z3488,(R (R Z7310 u16 16) u92 92),Z175⟩,⟨Z996,Z4810,Z996,Z996⟩,⟨(R Z1623 u87 87),(R (R Z5499 u56 56) u120 120),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2524 49),Z6464,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3684,(R Z7453 u94 94),(R Z347 u87 87)⟩,⟨Z1112,Z4991,Z1112,Z1112⟩,⟨Z1876,Z5771,Z1876,Z1876⟩,⟨(R u113 Z2713 113),(R Z6748 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3885,(R Z7657 u94 94),(R u43 Z516 43)⟩,⟨Z1239,(R Z5152 u78 78),Z1239,Z1239⟩,⟨(R u102 Z2090 102),(R Z6064 u92 92),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6886,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R Z7097 u92 92),(R u1 Z41 1)⟩,⟨Z828,(R (R Z4658 u56 56) u120 120),Z828,Z828⟩,⟨Z1509,Z5379,Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z6320,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z193,Z3524,(R (R Z7334 u16 16) u94 94),Z193⟩,⟨Z1016,Z4856,Z1016,Z1016⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z5541 u87 87),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2556 113),Z6522,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z3739,(R Z7512 u92 92),Z372⟩,⟨(R Z1142 u94 94),Z5042,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z5853 u56 56) u120 120),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u126 Z2769 126),Z6781,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z573,Z4104,(R (R Z7737 u92 92) u94 94),Z573⟩,⟨(R u90 Z1284 90),Z5203,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2202 u110 110),Z6118,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3047,(R Z6927 u16 16),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R Z7140 u94 94),(R u1 Z89 1)⟩,⟨(R Z908 u26 26),(R (R Z4711 u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1574,(R Z5420 u87 87),Z1574,Z1574⟩,⟨Z2479,(R Z6368 u94 94),Z2479,Z2479⟩⟩,⟨⟨(R u65 Z239 65),Z3581,(R (R Z7365 u16 16) u94 94),(R u65 Z239 65)⟩,⟨Z1042,Z4902,Z1042,Z1042⟩,⟨(R u102 Z1770 102),Z5653,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2614 113),(R Z6580 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z390,Z3799,Z7571,Z390⟩,⟨Z1159,(R (R Z5074 u78 78) u87 87),Z1159,Z1159⟩,⟨Z2003,Z5974,Z2003,Z2003⟩,⟨Z2830,Z6812,Z2830,Z2830⟩⟩,⟨⟨(R u45 Z622 45),Z4236,(R Z7777 u94 94),(R u45 Z622 45)⟩,⟨Z1360,(R Z5234 u87 87),Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z6174,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6960,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3433,(R Z7229 u94 94),Z146⟩,⟨Z970,Z4769,Z970,Z970⟩,⟨Z1590,Z5461,Z1590,Z1590⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3618,Z7415,(R Z294 u78 78)⟩,⟨Z1096,Z4941,Z1096,Z1096⟩,⟨Z1840,(R (R Z5713 u56 56) u120 120),Z1840,Z1840⟩,⟨Z2669,Z6692,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R Z7602 u94 94),(R u65 Z440 65)⟩,⟨Z1203,(R Z5101 u78 78),Z1203,Z1203⟩,⟨Z2046,Z6010,Z2046,Z2046⟩,⟨Z2960,(R Z6848 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z697 u16 16),Z4328,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5281 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6238 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3189 126),Z6980,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3271 64),(R (R Z7058 u16 16) u92 92),(R u65 Z28 65)⟩,⟨Z810,Z4512,Z810,Z810⟩,⟨Z1473,Z5353,Z1473,Z1473⟩,⟨(R u45 Z2308 45),(R Z6286 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z179,Z3495,(R Z7320 u16 16),Z179⟩,⟨Z1000,(R Z4821 u87 87),Z1000,Z1000⟩,⟨Z1627,Z5507,Z1627,Z1627⟩,⟨(R u49 Z2528 49),Z6476,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3708,(R Z7457 u94 94),(R Z351 u87 87)⟩,⟨Z1117,Z5003,Z1117,Z1117⟩,⟨Z1881,(R (R Z5783 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u113 Z2720 113),(R Z6764 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3976,(R Z7689 u92 92),(R u43 Z531 43)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5162 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6082,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3016 43),(R Z6901 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,Z7104,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4675,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1516 u94 94),(R (R Z5399 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2333 45),Z6334,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3540,(R Z7340 u16 16),(R u1 Z201 1)⟩,⟨Z1022,Z4863,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5550 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6540 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3760,(R Z7526 u92 92),(R Z378 u16 16)⟩,⟨(R Z1146 u94 94),Z5048,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u102 Z1975 102),(R (R Z5859 u56 56) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2779 102),Z6788,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4142 u78 78),(R Z7742 u92 92),(R Z588 u16 16)⟩,⟨Z1292,Z5210,Z1292,Z1292⟩,⟨(R u43 Z2212 43),Z6126,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3061,Z6933,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3390,(R Z7174 u16 16),(R u1 Z104 1)⟩,⟨(R u90 Z924 90),Z4735,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1578,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1578,Z1578⟩,⟨(R (R Z2485 u110 110) u128 128),Z6390,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z258,Z3589,(R Z7374 u16 16),Z258⟩,⟨Z1064,(R Z4915 u78 78),Z1064,Z1064⟩,⟨Z1781,Z5662,Z1781,Z1781⟩,⟨Z2628,(R Z6588 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z395,Z3813,Z7576,Z395⟩,⟨Z1163,(R Z5079 u78 78),Z1163,Z1163⟩,⟨Z2018,Z5982,Z2018,Z2018⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6820 u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4240 u56 56) u120 120),(R Z7783 u94 94),(R u45 Z634 45)⟩,⟨Z1371,Z5255,Z1371,Z1371⟩,⟨(R u107 Z2238 107),Z6190,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3124 45),Z6964,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z159,Z3451,(R Z7261 u94 94),Z159⟩,⟨(R Z983 u87 87),Z4781,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1601,Z5476,Z1601,Z1601⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z310,Z3635,(R Z7424 u92 92),Z310⟩,⟨Z1100,Z4949,Z1100,Z1100⟩,⟨Z1849,(R (R Z5734 u56 56) u120 120),Z1849,Z1849⟩,⟨(R Z2677 u120 120),Z6717,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z466,Z3859,Z7609,Z466⟩,⟨Z1209,(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),Z1209,Z1209⟩,⟨Z2054,Z6020,Z2054,Z2054⟩,⟨(R u126 Z2973 126),(R Z6852 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4366,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1420,(R (R Z5303 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u107 Z2270 107),(R Z6246 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z6996 u92 92),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41620 ok41620)
