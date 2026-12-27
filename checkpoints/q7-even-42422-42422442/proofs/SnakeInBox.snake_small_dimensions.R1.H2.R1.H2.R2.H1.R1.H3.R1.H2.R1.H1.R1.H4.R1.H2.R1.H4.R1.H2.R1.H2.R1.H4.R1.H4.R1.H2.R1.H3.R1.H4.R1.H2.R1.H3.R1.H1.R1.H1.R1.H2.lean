import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s35473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 9371954901322555981888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 7674638258362913259556) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810447) (lf 6862963501421172195358) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027697860) (lf 1062972118612672548) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1076488969238724782) (lf 8781442906086034505770) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 113260972589096) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 666607515668217864) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 8781587025672157134898) (lf 2056315) (lf 2056315))) (node (node (lf 6510092319) (lf 95661001654288) (lf 6510092319) (lf 6510092319)) (node (lf 1126002723126591642) (lf 927843783054671924) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 8781442890692871716878) (lf 778319) (lf 778319)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 7379481339386699038744) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 139651667968076) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 1153011673150717988) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1400971) (lf 13086654480) (lf 1400971) (lf 1400971)) (node (lf 11745452175) (lf 100066161770526) (lf 11745452175) (lf 11745452175)) (node (lf 131405532684431) (lf 1004417077522071594) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087123332661300) (lf 8560226092389193351210) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 2080579607) (lf 14228676692) (lf 2080579607) (lf 2080579607)) (node (lf 30239992635415) (lf 7379535393577343860780) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826967) (lf 9445480638052814864392) (lf 1826967) (lf 1826967)) (node (lf 140754267570412) (lf 1071964470836232252) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 95119098552453) (lf 139646432870416) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953444511) (lf 13825065012) (lf 12953444511) (lf 12953444511)) (node (lf 843877) (lf 6272631656766815633428) (lf 843877) (lf 843877)) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 7527109335172172431384) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 950356287525617672) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 8781713118765142343716) (lf 16846266603) (lf 16846266603))) (node (node (lf 43433863553039) (lf 1144021517937393688) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416605713) (lf 113260301500446) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 1044957720908464176) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783987) (lf 1044931877552980016) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825410069) (lf 1008889885857349648) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 819750793317351470) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 1044909887320424456) (lf 16711885013) (lf 16711885013)) (node (lf 17114783983) (lf 1153055653616320572) (lf 17114783983) (lf 17114783983))) (node (node (lf 100616656707719) (lf 1008916274136809488) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019870952046750) (lf 8265060179407863906358) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1876069) (lf 7674647256766074994708) (lf 1876069) (lf 1876069)) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 8265096191712208519192) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 950352989795991572) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1153012772662345766) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574514024582) (lf 13087637548) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466419) (lf 1008898681950601256) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 129749620514876) (lf 1744981) (lf 1744981)) (node (lf 113643491687329514818043960) (lf 8707800048277673082928) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671579283) (lf 92362466721808) (lf 10671579283) (lf 10671579283)) (node (lf 94300641405253634983526424) (lf 113261375242286) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1007643) (lf 8781587002582412951560) (lf 1007643) (lf 1007643)) (lf 141303956119745)) (node (node (lf 57727649128487) (lf 6346391613663047041048) (lf 57727649128487) (lf 57727649128487)) (node (lf 17181450416) (lf 8265069188806141919290) (lf 17181450416) (lf 17181450416)) (node (lf 15906676933) (lf 747687701855387684) (lf 15906676933) (lf 15906676933)) (lf 3211577)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 9371702677753190219800) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 113263120072776) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 9445525689442251440164) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702699) (lf 7822194193255813709854) (lf 11879702699) (lf 11879702699)) (node (lf 100949364644900102929465414) (lf 950356289538883622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 93462515351594) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 918841539252813888) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286613) (lf 139649252048936) (lf 33538930286613) (lf 33538930286613)) (node (lf 974871) (lf 6493992579054663139336) (lf 974871) (lf 974871)) (node (lf 2056435) (lf 114354578489400) (lf 2056435) (lf 2056435))) (node (node (lf 6510092305) (lf 1008901980485435408) (lf 6510092305) (lf 6510092305)) (node (lf 35738221977645) (lf 927847081589604404) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827023) (lf 936826793187803150) (lf 1827023) (lf 1827023)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 9150368770466037219352) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874249) (lf 9150593980134220103758) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 1062939679261163556) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624270987) (lf 123158389325840) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 8264979101420431556638) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125265038) (lf 1098994318964588586) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114389) (lf 8707908131370195288106) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1144037463741677664) (lf 10671562903) (lf 10671562903)) (node (lf 12282388647) (lf 9150485875051465343020) (lf 12282388647) (lf 12282388647)) (node (lf 9076798002143725928598) (lf 7674611221371986198536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17181868268) (lf 1062963868517138492) (lf 17181868268) (lf 17181868268))) (node (node (lf 1026915284316102788) (lf 12214255632) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12550856863) (lf 1117009263874179124) (lf 12550856863) (lf 12550856863)) (node (lf 106994141370981130044981282) (lf 738671706776043540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898341) (lf 7379562404179991855128) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 950373879711924232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 6494019617145101828134) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 878301993499017246) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215841098488869093392) (lf 9150593953745941037086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 1098994319367241776) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 1153018270220484656) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 774706000279355408) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 11677368366) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272217) (lf 882780298319200264) (lf 15101272217) (lf 15101272217)) (node (lf 70927023808577) (lf 8707908152260916215888) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 819750800968704134) (lf 1008918473160097808) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 35738222010417) (lf 123157516910646) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 936830091722686484) (lf 7047258149) (lf 7047258149)) (lf 3326251))) (node (node (node (lf 40133315338247) (lf 3342703) (lf 40133315338247) (lf 40133315338247)) (node (lf 15906250925) (lf 9150593950447406153752) (lf 15906250925) (lf 15906250925)) (node (lf 12249052440094493458500) (lf 122605479100436) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1957999) (lf 1062940778772791334) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 107214597963828) (lf 3288473615) (lf 3288473615)) (node (lf 102266796662930) (lf 8264961092519480180776) (lf 102266796662930) (lf 102266796662930)) (node (lf 102762974726248130400632900) (lf 130856044576828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775554793) (lf 9445795912016963928112) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269909) (lf 11274616848) (lf 1269909) (lf 1269909)) (node (lf 32439015923739) (lf 9371954891426951331886) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826971) (lf 666610814203101198) (lf 1826971) (lf 1826971)) (lf 3195139)) (node (node (lf 31339370061861) (lf 7526983234382605828120) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 136351925076026) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 9445480653445977653284) (lf 15369543845) (lf 15369543845)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 128104984289417) (lf 7084324427007554584600) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 136352864600136) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 8781451909986754379812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900812293645844612) (lf 3473791) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524477583) (lf 7084333437505344225310) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 950356289807319082) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 936842186350624810) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876947) (lf 1144021520621748288) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864341) (lf 900814488306352172) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777863) (lf 8560027915313891016712) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 134148203708472) (lf 17114816747) (lf 17114816747))) (node (node (lf 417827) (lf 102258474123280) (lf 417827) (lf 417827)) (node (lf 1423172670715232300) (lf 1116998268757737524) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 8657838161) (lf 1044913185855340558) (lf 8657838161) (lf 8657838161)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 10200973336) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485861384) (lf 136353669906516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117020816129196200) (lf 7674728330355460833316) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1679499) (lf 139651063988240) (lf 1679499) (lf 1679499)) (node (lf 1450033) (lf 7527136360068471586846) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 122607358115888) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523817079) (lf 9445795908718429044778) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282159251) (lf 711652306021711888) (lf 12282159251) (lf 12282159251)) (node (lf 12282290327) (lf 113261241024556) (lf 12282290327) (lf 12282290327)) (node (lf 8120901717) (lf 7674638242969750470664) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577404510) (lf 1062977062656868412) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 30239724216359) (lf 12482723856) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114292383) (lf 16643981364) (lf 17114292383) (lf 17114292383)) (node (lf 1876163) (lf 6494019607249497178132) (lf 1876163) (lf 1876163)) (lf 3326245))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 9150449835259330035736) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 950356287928270862) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 6567833615037838524454) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 1008913529518686238) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751783085) (lf 783718697629237288) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329751244) (lf 1153037515030003762) (lf 123159329751244) (lf 123159329751244)) (node (lf 66528440295481) (lf 1062946276330930224) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 972861642219094152) (lf 900806791724777488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279119913) (lf 102266258800686) (lf 66524279119913) (lf 66524279119913)) (node (lf 778333) (lf 1071931485487333384) (lf 778333) (lf 778333)) (lf 17249067257)) (node (node (lf 1035927981531652230) (lf 1008922871206674448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 70922862567473) (lf 7379562422871689527354) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852564549) (lf 1044916484390223892) (lf 7852564549) (lf 7852564549)) (lf 3211569))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189349415) (lf 756691602306826270) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323595) (lf 1004399484933111844) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485263) (lf 9445669805729839185958) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957257) (lf 112163272884276) (lf 5435957257) (lf 5435957257)) (node (lf 1089973376620322962) (lf 7600923341861002149928) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134704738771141) (lf 140751649374268) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238745) (lf 1098976173398360114) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671579279) (lf 94561490010128) (lf 10671579279) (lf 10671579279)) (node (lf 11585104750433446215706) (lf 837769590141796404) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 2056395) (lf 8707601871202370748430) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 57728185999397) (lf 9150296712871999160344) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 8265060184905422045248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 7674611236765148987428) (lf 7986815079) (lf 7986815079)) (lf 3277117)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 94568200896536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 116561923440716) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 936838887815708708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 107212584452112) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 10603626526) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 116009885728810) (lf 114912858267791) (lf 114912858267791)) (node (lf 64329148440629) (lf 1098971775351881770) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117108257235077) (lf 13691805772) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 1144008871808237612) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 747672308692598792) (lf 2023635) (lf 2023635)) (node (lf 17249034485) (lf 1099008059235991608) (lf 17249034485) (lf 17249034485))) (node (node (lf 88255274414894044227608610) (lf 113254932578320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341563) (lf 13422362676) (lf 17114341563) (lf 17114341563)) (node (lf 123709958062288) (lf 1152999578522845198) (lf 123709958062288) (lf 123709958062288)) (lf 3424537))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 1053944579064430763) (lf 100065759117336) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128107132035269) (lf 139653010145376) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 9002947946860493013028) (lf 7315742763) (lf 7315742763))) (node (node (lf 112161729888388) (lf 1008913529116033048) (lf 112161729888388) (lf 112161729888388)) (node (lf 26941189333009) (lf 105563719991326) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412305) (lf 1004410480854859824) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130803) (lf 8707664940288851722288) (lf 16712130803) (lf 16712130803))) (node (node (lf 6715326495144419672198) (lf 83566373568528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813353) (lf 123156845821996) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973286937) (lf 7674647250169005228040) (lf 5973286937) (lf 5973286937)) (node (lf 17249067255) (lf 1071986461069115452) (lf 17249067255) (lf 17249067255))) (node (node (lf 88859811120682653817520134) (lf 1008911876090232848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114194079) (lf 8265006136212335362102) (lf 17114194079) (lf 17114194079)) (node (lf 1990891) (lf 792714902304587796) (lf 1990891) (lf 1990891)) (lf 3260711))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292645) (lf 9371846792941266337816) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996939) (lf 122605076447246) (lf 5167996939) (lf 5167996939)) (node (lf 13429720636300764741676) (lf 8707655927592038826022) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 927828394254614662) (lf 900827139132686376) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318457409704) (lf 95668786282536) (lf 97318457409704) (lf 97318457409704)) (node (lf 1745107) (lf 140752454680632) (lf 1745107) (lf 1745107)) (node (lf 70926621024313) (lf 7674728336952530599984) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1302683) (lf 10603446288) (lf 1302683) (lf 1302683)) (node (lf 66524816023577) (lf 9150449847353957941294) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 8560172030501967134728) (lf 680011) (lf 680011)) (lf 141304358772929)) (node (node (lf 22542605918217) (lf 1144037459110920208) (lf 22542605918217) (lf 22542605918217)) (node (lf 8657575993) (lf 105565599039546) (lf 8657575993) (lf 8657575993)) (node (lf 16443580645) (lf 1153002877057728532) (lf 16443580645) (lf 16443580645)) (lf 3408183))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026184060967) (lf 8264898036627138740254) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 122606552842276) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143362735) (lf 7231916403891613597738) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1204243) (lf 136352529055796) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 109962437656616) (lf 64325255864371) (lf 64325255864371)) (node (lf 972894631594852500) (lf 639585917635510280) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153058410315284696) (lf 1062947375842558002) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 4362330137) (lf 918828887084204048) (lf 4362330137) (lf 4362330137)) (node (lf 12550758555) (lf 1008906378532012084) (lf 12550758555) (lf 12550758555)) (node (lf 6510321749) (lf 765690006005432334) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 57727649128457) (lf 7084306412609045069848) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 8265096213702441074752) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 9445498667844487168036) (lf 6912794663) (lf 6912794663)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 8264898033328603856920) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 136352327729216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 8560081973902582349860) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049777679) (lf 7379472335485979164702) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 1153037514090479652) (lf 1695823) (lf 1695823)) (node (lf 1144045712696787118) (lf 9002803834970951778346) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12013756563) (lf 878307492936286266) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 116559507521576) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 7674512142180183867400) (lf 974937) (lf 974937)) (node (lf 8523833459) (lf 9445669812326908952626) (lf 8523833459) (lf 8523833459))) (node (node (lf 4362280977) (lf 864786790262095888) (lf 4362280977) (lf 4362280977)) (node (lf 35738222026805) (lf 1008908577555300404) (lf 35738222026805) (lf 35738222026805)) (node (lf 1040479) (lf 801718803024461838) (lf 1040479) (lf 1040479)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1409359877) (lf 1409359877)) (node (lf 32438613270539) (lf 7527055291976643887128) (lf 32438613270539) (lf 32438613270539)) (node (lf 44535120437257) (lf 9372062994310682837068) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 882795691481989156) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1663115) (lf 107214597963792) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 7379535385880762466334) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 1044951123436044330) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114419) (lf 8707800044979138199594) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691192343) (lf 1144030866671910996) (lf 3691192343) (lf 3691192343)) (node (lf 11437233557518980268054) (lf 102266124582956) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 2023623) (lf 6494019600652427411464) (lf 2023623) (lf 2023623)) (node (lf 17181917428) (lf 1098986069003108412) (lf 17181917428) (lf 17181917428))) (node (node (lf 125905692598437) (lf 837769590141796368) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341551) (lf 1117005965339246644) (lf 17114341551) (lf 17114341551)) (node (lf 876645) (lf 6493992585651732906004) (lf 876645) (lf 876645)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 7822257240352062128152) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668971721) (lf 1004399483054063624) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 9003074047650059616292) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 878294296917508126) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416572945) (lf 8265096195010743402526) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858317001) (lf 1062965522348212272) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 1062946276330897456) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 10200743952) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 837765192095268910) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 1062924286098341896) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 8707800059272789360708) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875314855) (lf 13422362640) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019870683611294) (lf 112162400469046) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 7315726437) (lf 9002812830075578630164) (lf 7315726437) (lf 7315726437)) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (node (lf 15906218155) (lf 116558433779736) (lf 15906218155) (lf 15906218155)) (node (lf 8634004080183119200394) (lf 950356288330924052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676909) (lf 882796790993616934) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973577) (lf 1144021519279570988) (lf 1140973577) (lf 1140973577)) (node (lf 32439284441139) (lf 11274715176) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 129756532932668) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445145505848) (lf 8707908134668730171440) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10671579275) (lf 819747494782369808) (lf 10671579275) (lf 10671579275)) (node (lf 94300641436780481642561560) (lf 116559910174766) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 104576584825608356753915930) (lf 9002947931467330224136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1157564758855778496)) (node (node (lf 31338833174537) (lf 6862900447727854010392) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 116560715481146) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 747687702123823140) (lf 15906676901) (lf 15906676901)) (lf 3277113)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 774702702281457688) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 8265096218100487585864) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 801730897383931940) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524510351) (lf 94568603549726) (lf 97318524510351) (lf 97318524510351)) (node (lf 100948774286038799349235726) (lf 116009617293350) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 1062942977796014122) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836929063844724740) (lf 1008913531800387648) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524332597) (lf 9372062974519473537064) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038938879508502) (lf 738665109706276872) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056427) (lf 127550328635448) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 11677319184) (lf 303139) (lf 303139)) (node (lf 11658630518499585720364) (lf 954868679756480564) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2089183) (lf 1071934784022183950) (lf 2089183) (lf 2089183)) (lf 3375377))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 819738698689445912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877828) (lf 136353267253326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425608) (lf 1071946878650122276) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476885643) (lf 548880) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 102265185058846) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 1153037514493132842) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547861) (lf 9445777894319919530026) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893319) (lf 16644595832) (lf 10268893319) (lf 10268893319)) (node (lf 12282388631) (lf 9371846803936382615596) (lf 12282388631) (lf 12282388631)) (node (lf 1777753) (lf 8707628889501600137224) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 1071971067906097212) (lf 2089087) (lf 2089087))) (node (node (lf 125355601207428) (lf 1144014369366392848) (lf 125355601207428) (lf 125355601207428)) (node (lf 17114292407) (lf 1144030862041055284) (lf 17114292407) (lf 17114292407)) (node (lf 1892581) (lf 7674584206371291693076) (lf 1892581) (lf 1892581)) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 7527136356769936703512) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 1004417075240370184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 765703200144965670) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 878304192522305566) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908654132681310224) (lf 136350046027806) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322191048) (lf 1153037514895786032) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9372063017957968363702) (lf 882802288551755824) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84122707067016) (lf 86864908501008) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953542169) (lf 1116988373152989230) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711885001) (lf 936823494652952584) (lf 16711885001) (lf 16711885001)) (node (lf 70927023611969) (lf 9445777915210640457808) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1035927981531660455) (lf 13690830864) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4362575929) (lf 9150593966940080570422) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 1098959680723943444) (lf 7852630117) (lf 7852630117)) (lf 3391789))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 40133315338245) (lf 40133315338245)) (node (lf 15906218149) (lf 136349643374616) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802504266) (lf 950352990869733412) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826438094895) (lf 1071947978161750054) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5435957263) (lf 107214866432052) (lf 5435957263) (lf 5435957263)) (node (lf 133053390700723) (lf 8264979106917989695528) (lf 133053390700723) (lf 133053390700723)) (node (lf 102762089264516544363790356) (lf 130856849883196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303956300009) (lf 97860561862706) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1261716) (lf 1116985074618007568) (lf 1261716) (lf 1261716)) (node (lf 11584825526706189451290) (lf 136351119769646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1728715) (lf 6272631653468280750094) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 26940786647049) (lf 7822131139562495524888) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 139650460008506) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 6494019616045590200356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473723)))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 1138823) (lf 1138823)) (node (lf 792726454291169416) (lf 7379472332187444281368) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503777927) (lf 139651399532616) (lf 15503777927) (lf 15503777927)) (node (lf 13282196222757368004680) (lf 9002812838871671652388) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7379454317793297612932) (lf 3506559) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221927) (lf 95668115193886) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 1004399485335765034) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 1044928579018129450) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 13423370312) (lf 14295408787) (lf 14295408787)) (node (lf 33538661720085) (lf 918828887084269612) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023641) (lf 8707601867903835865096) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 140746078781496) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 105557411659792) (lf 1351717) (lf 1351717)) (node (lf 12953542839) (lf 1144019866924613684) (lf 12953542839) (lf 12953542839)) (node (lf 106390194929471084095537232) (lf 1062927584633257998) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293461))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 1116976278525083672) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 139652204838996) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020815994978472) (lf 8560172045895129923620) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1417349) (lf 878288798956634136) (lf 1417349) (lf 1417349)) (node (lf 35737416622125) (lf 7600923336363444011038) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523155985) (lf 116010288382000) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147447) (lf 9445804915917683802154) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546503) (lf 756688302966505488) (lf 10671546503) (lf 10671546503)) (node (lf 16577388711) (lf 9150512896649229615148) (lf 16577388711) (lf 16577388711)) (node (lf 6510288969) (lf 8560081958509419560968) (lf 6510288969) (lf 6510288969)) (node (lf 14093889002893308969054) (lf 1071984262045827132) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 88858040197222780681601030) (lf 900825483422728208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12282355871) (lf 17046683700) (lf 12282355871) (lf 12282355871)) (node (lf 1925351) (lf 765693304540315668) (lf 1925351) (lf 1925351)) (lf 3162407))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 59927477755949) (lf 8265042148516679974936) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443753096) (lf 1004399483456716814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639370194860933196) (lf 792724797909237798) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 113811198697607) (lf 13087522846) (lf 113811198697607) (lf 113811198697607)) (node (lf 106114751783081) (lf 7084333443002902364200) (lf 106114751783081) (lf 106114751783081)) (node (lf 123159329751240) (lf 1153044112099770418) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926621122665) (lf 1071953475719888944) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 118757524684936) (lf 918821190502694928) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279119897) (lf 7600923345159537033262) (lf 66524279119897) (lf 66524279119897)) (node (lf 761931) (lf 1098953083654209544) (lf 761931) (lf 761931)) (lf 17249067233)) (node (node (lf 1384489) (lf 14227767312) (lf 1384489) (lf 1384489)) (node (lf 8657575997) (lf 7527136375461634375738) (lf 8657575997) (lf 8657575997)) (node (lf 7852564517) (lf 1062930883168141332) (lf 7852564517) (lf 7852564517)) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189349391) (lf 7084306415907579953182) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432139) (lf 116009483042852) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485231) (lf 6567833617236861780010) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44533509398537) (lf 116561319460916) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538930286643) (lf 7822284270745919422504) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704738771093) (lf 140746079068220) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303956185305) (lf 1153019369732112434) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10671546511) (lf 819749693805658128) (lf 10671546511) (lf 10671546511)) (node (lf 12550824107) (lf 864791188308672564) (lf 12550824107) (lf 12550824107)) (node (lf 1663131) (lf 747675607495917582) (lf 1663131) (lf 1663131)) (lf 3318163)) (node (node (lf 57727112224777) (lf 6420223625954293252120) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 112163071557696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 8560054952304818077732) (lf 7047274535) (lf 7047274535)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3440975) (lf 1597579) (lf 1597579)) (node (lf 1044931881915957384) (lf 9150359763266782461976) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 1062939679261130788) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 2885804043) (lf 107212987154448) (lf 2885804043) (lf 2885804043)) (node (lf 11745452199) (lf 1116979577059967006) (lf 11745452199) (lf 11745452199)) (node (lf 131405666967695) (lf 122606955495466) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528305913909) (lf 1153014971685634090) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 7379517379178834346028) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 747672308961034248) (lf 1728663) (lf 1728663)) (node (lf 17249034477) (lf 936856480001851452) (lf 17249034477) (lf 17249034477))) (node (node (lf 88255274378863047984037892) (lf 123151745187856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953510063) (lf 1117002666804314164) (lf 12953510063) (lf 12953510063)) (node (lf 140752589668568) (lf 7674728318260832927758) (lf 140752589668568) (lf 140752589668568)) (lf 3490073))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438154) (lf 9150404799263056248856) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455598217) (lf 9372063005305799114848) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 9445669804630327558180) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 10200834072) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 9150449838557864919070) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 950373882396278832) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114800375) (lf 9002812845468741419056) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253401) (lf 837753097467133968) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 136350985551916) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901657) (lf 74770817679368) (lf 8120901657) (lf 8120901657)) (node (lf 17249067247) (lf 1099008059235991612) (lf 17249067247) (lf 17249067247))) (node (node (lf 100617059377319) (lf 12885426192) (lf 100617059377319) (lf 100617059377319)) (node (lf 864793395251757214) (lf 105565330604086) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1925315) (lf 8707655917696434176020) (lf 1925315) (lf 1925315)) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 11879686315) (lf 8265060162915189489688) (lf 11879686315) (lf 11879686315)) (node (lf 13893214411) (lf 950373880114577422) (lf 13893214411) (lf 13893214411)) (node (lf 1639370194458083372) (lf 801731996895559718) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 927837190347636870) (lf 13087604776) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105564995961004) (lf 837761893560385576) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728707) (lf 116011630624828) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950943320) (lf 8560172052492199690288) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269907) (lf 1116979577059786768) (lf 1269907) (lf 1269907)) (node (lf 66524279021593) (lf 9371810776238875213870) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007699) (lf 9445615746041636225032) (lf 1007699) (lf 1007699)) (lf 17249018081)) (node (node (lf 57727112241189) (lf 16643981328) (lf 57727112241189) (lf 57727112241189)) (node (lf 8657575985) (lf 109963645616186) (lf 8657575985) (lf 8657575985)) (node (lf 15638241477) (lf 9002947938064399990804) (lf 15638241477) (lf 15638241477)) (lf 3424567))) (node (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61026184060943) (lf 92369580261406) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432133) (lf 950373881590972452) (lf 14027432133) (lf 14027432133)) (node (lf 140203773255855) (lf 7674638261661448142890) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3422724115) (lf 139651063988276) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834789) (lf 9150485872852442087464) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098997070630109332) (lf 639585917903945736) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1121531563521933528) (lf 1071954575231516722) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6509813785) (lf 11543085072) (lf 6509813785) (lf 6509813785)) (node (lf 16845856939) (lf 12214255668) (lf 16845856939) (lf 16845856939)) (node (lf 6510321741) (lf 8707628892800135020558) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 57728185999369) (lf 7379454317788934766616) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 6567833613938326896676) (lf 16040927463) (lf 16040927463)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 92369177608216) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 139650862661696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 8707655926492527198244) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 11142328842871013457934) (lf 7527046288075924013086) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 61028331806735) (lf 1153044111160246308) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712428351662) (lf 9445525692740786323498) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7748434236364146507923) (lf 1008913531397734458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 123156577386536) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 6125057697579801018376) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 9445831941913494585394) (lf 8523833403) (lf 8523833403))) (node (node (lf 6509764625) (lf 900815587817930768) (lf 6509764625) (lf 6509764625)) (node (lf 35738222026797) (lf 12482723892) (lf 35738222026797) (lf 35738222026797)) (node (lf 778271) (lf 8781451897892126474254) (lf 778271) (lf 778271)) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3473749) (lf 2483101701) (lf 2483101701)) (node (lf 58827831861259) (lf 8264925054926368129048) (lf 58827831861259) (lf 58827831861259)) (node (lf 57730333745221) (lf 116562057658446) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899561) (lf 936838887815741476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 107215269134352) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971407) (lf 7527109338470707314718) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 1062965521945559082) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662549) (lf 8781587021274110623786) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691241495) (lf 15033983072) (lf 3691241495) (lf 3691241495)) (node (lf 11437512781245968695334) (lf 105564659515436) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1630359) (lf 765686707202113544) (lf 1630359) (lf 1630359)) (node (lf 17181917420) (lf 1153029265336860732) (lf 17181917420) (lf 17181917420))) (node (node (lf 94569275629700) (lf 864791188308672528) (lf 94569275629700) (lf 94569275629700)) (node (lf 17114341535) (lf 1144027563506122804) (lf 17114341535) (lf 17114341535)) (node (lf 876647) (lf 6567779561946705330196) (lf 876647) (lf 876647)) (lf 3490079))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350187) (lf 8264979098121896673304) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035209) (lf 116007604027400) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 9445795905419894161444) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723237347941498886) (lf 878296495940796446) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91880723694654925561987088) (lf 116558836432926) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573325) (lf 1062972119417978928) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783975) (lf 1071953475719856176) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410057) (lf 1116976278524854288) (lf 3825410057) (lf 3825410057)) (node (lf 31339772715033) (lf 864786790262145070) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 1071931485487300616) (lf 15101272265) (lf 15101272265)) (node (lf 2105473) (lf 9445669822222513602628) (lf 2105473) (lf 2105473))) (node (node (lf 100617059360903) (lf 1117002666804314128) (lf 100617059360903) (lf 100617059360903)) (node (lf 1144016572148727966) (lf 113261912113206) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 7852597349) (lf 9445534687845413175316) (lf 7852597349) (lf 7852597349)) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3244399) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686309) (lf 9150539907251877609496) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 122605479067668) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 936839987327369254) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175854089) (lf 107214061076526) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284424723) (lf 1116985074618105896) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995510293) (lf 129749620613180) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955257345633878072) (lf 8781713125362212110384) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550660251) (lf 864783491727163408) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 123156980039726) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 9445669789237164769288) (lf 1827019) (lf 1827019)) (lf 3162371)) (node (node (lf 57728185999399) (lf 7084261376612771282968) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 123157785346106) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 7674593222366639472676) (lf 16443547845) (lf 16443547845)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 128104984289445) (lf 6715389545532692463640) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 116561655005256) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 801730897652367396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756688309476966532) (lf 3408255) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403519221931) (lf 9150359766565317345310) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929465358) (lf 122606687060006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 1153014971685601322) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645083369476) (lf 13087801408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777875) (lf 7231862342004387381256) (lf 1777875) (lf 1777875)) (node (lf 2056379) (lf 129749620326456) (lf 2056379) (lf 2056379))) (node (node (lf 319523) (lf 1116988373152940048) (lf 319523) (lf 319523)) (node (lf 11658630518499585720364) (lf 1008911876090232884) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1826975) (lf 882783596854083598) (lf 1826975) (lf 1826975)) (lf 3408145))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 864774695634239512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 139651802185806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117020816129425576) (lf 1098968476816998436) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624500363) (lf 1597456) (lf 13624500363) (lf 13624500363)) (node (lf 16040452239) (lf 9150422816960100646942) (lf 16040452239) (lf 16040452239)) (node (lf 1712209) (lf 1153044111562899498) (lf 1712209) (lf 1712209)) (node (lf 1117027414004498644) (lf 8781713122063677227050) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282175639) (lf 17047249022) (lf 12282175639) (lf 12282175639)) (node (lf 16577388723) (lf 112161729380396) (lf 16577388723) (lf 16577388723)) (node (lf 6510288981) (lf 792708305234821128) (lf 6510288981) (lf 6510288981)) (node (lf 115457138711704186634747998) (lf 1098992666072973372) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 125355869642884) (lf 864793387331960848) (lf 125355869642884) (lf 125355869642884)) (node (lf 12550791327) (lf 15033172020) (lf 12550791327) (lf 12550791327)) (node (lf 1925349) (lf 9002749779680795328532) (lf 1925349) (lf 1925349)) (lf 3260709))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723179) (lf 8265006119719660945432) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560226109437932765320) (lf 1062965519663857672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 7674611237864660615206) (lf 16846250155) (lf 16846250155))) (node (node (lf 113811198697611) (lf 878307491057238046) (lf 113811198697611) (lf 113811198697611)) (node (lf 11215908654132547092496) (lf 139648580960286) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229322191048) (lf 1153044111965552688) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 936845484885508144) (lf 2039929) (lf 2039929))) (node (node (lf 972861642219094152) (lf 837756396002066448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023605) (lf 1144009971319865390) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564270233) (lf 1044909887320457224) (lf 14564270233) (lf 14564270233)) (lf 70926620958785)) (node (node (lf 1035923583082487942) (lf 13825064976) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 70922862567481) (lf 136351656640566) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315693637) (lf 882786895388966932) (lf 7315693637) (lf 7315693637)) (lf 3457327))) (node (node (node (lf 22541666230281) (lf 3195253) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062946280693907620) (lf 139648178307096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285802504260) (lf 1004396186398179364) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13503584176538450182190) (lf 1153012772662378534) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 44533509398543) (lf 107215269134388) (lf 44533509398543) (lf 44533509398543)) (node (lf 133053122240658) (lf 102265856147496) (lf 133053122240658) (lf 133053122240658)) (node (lf 102762974726248130400632852) (lf 134154579509308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283625) (lf 936846584397103154) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302559) (lf 1144006672784883728) (lf 1302559) (lf 1302559)) (node (lf 11585104750433446281258) (lf 139649654702126) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 2056403) (lf 738668408241160206) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 57727649128485) (lf 8264852997332330070040) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 765702100364902436) (lf 1892455) (lf 1892455)) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 7527046284777389129752) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8486430125394151096454) (lf 9372062992111659581512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 9445534696641506197540) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 900812294652502150) (lf 3539327) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702671) (lf 864777994169122846) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967755) (lf 950357389318963242) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 1062942977796046890) (lf 2007157) (lf 2007157))) (node (node (lf 10268876933) (lf 1144024269602144328) (lf 10268876933) (lf 10268876933)) (node (lf 64325524299813) (lf 11543150636) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777815) (lf 9445471630853560107016) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 1044949469739221048) (lf 16846315707) (lf 16846315707))) (node (node (lf 29140078370853) (lf 109955995041808) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953542831) (lf 918844280247222324) (lf 12953542831) (lf 12953542831)) (node (lf 141302345441489) (lf 1071934784022216718) (lf 141302345441489) (lf 141302345441489)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 7084369463003828371480) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 9372062998708729348180) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 8560226089090658467876) (lf 1925227) (lf 1925227))) (node (node (lf 1679493) (lf 878294296514854936) (lf 1679493) (lf 1679493)) (node (lf 26941189365777) (lf 7822284265248361283614) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412361) (lf 122607358148656) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896951) (lf 801737494453698608) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282224791) (lf 774702701744422928) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 9371873825534146887724) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120967257) (lf 8707655911099364409352) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902529118) (lf 1099005860212703292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120685952419553314) (lf 918839882200645648) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114259631) (lf 1144050653250650164) (lf 17114259631) (lf 17114259631)) (node (lf 1990887) (lf 6567833605142233874452) (lf 1990887) (lf 1990887)) (lf 3211559))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 109961363914776) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 116008006647822) (lf 1663051) (lf 1663051)) (node (lf 1639370194860933164) (lf 7674638259462424887334) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113811198828687) (lf 1116999920575774750) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751766697) (lf 7379481348182792060968) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329734856) (lf 14965768248) (lf 123159329734856) (lf 123159329734856)) (node (lf 70926621122617) (lf 1098975073886765104) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 118757524668552) (lf 954849988058529808) (lf 118757524668552) (lf 118757524668552)) (node (lf 35737953443865) (lf 8265006131814288850990) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 1152996279987961864) (lf 1007709) (lf 1007709)) (lf 17249067201)) (node (node (lf 26940786663461) (lf 15033171984) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362543153) (lf 7822284280641524072506) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 1071938082557100052) (lf 6778560549) (lf 6778560549)) (lf 3326257))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026184060971) (lf 7379454321087469649950) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980293) (lf 122606552809508) (lf 13758980293) (lf 13758980293)) (node (lf 140203773452495) (lf 792726996664057898) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436219409) (lf 123158389325876) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 8265006128515753967656) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 140752454680636) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812360920) (lf 936846584397135922) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999886538786652302) (lf 837764092583575568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12550824091) (lf 900819985864507444) (lf 12550824091) (lf 12550824091)) (node (lf 2056347) (lf 8781397854696597929998) (lf 2056347) (lf 2056347)) (lf 3350935)) (node (node (lf 31339370061833) (lf 756688303771942936) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747322053) (lf 113262583201856) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 8707628904894762926116) (lf 7449927719) (lf 7449927719)) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 9371720692151699734552) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874311) (lf 9150593979034708475980) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757233557544) (lf 1071946878650089508) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1171595) (lf 107213658325008) (lf 1171595) (lf 1171595)) (node (lf 96218744414351) (lf 7084369466302363254814) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 950367284923760682) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087124272316468) (lf 7674728333653995716650) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 954846693886673028) (lf 13826023502) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796967) (lf 100067101294636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 7674593206973476683784) (lf 1827015) (lf 1827015)) (node (lf 16846332141) (lf 1044942872669356092) (lf 16846332141) (lf 16846332141))) (node (node (lf 88255274414891845003001860) (lf 426000) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953510047) (lf 13690830900) (lf 12953510047) (lf 12953510047)) (node (lf 140752589668560) (lf 8560226076996030562318) (lf 140752589668560) (lf 140752589668560)) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204810) (lf 7084387477402337886232) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128107668906181) (lf 139654620758136) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 8707908128071660404772) (lf 7181262891) (lf 7181262891))) (node (node (lf 25840603766799) (lf 10201096216) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416605737) (lf 109961766567966) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535388905489) (lf 1004417077924724784) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130791) (lf 9445534703238575964208) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 864774695634010128) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136309) (lf 139649520484396) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272277) (lf 882780298319167496) (lf 15101272277) (lf 15101272277)) (node (lf 17114816759) (lf 1153051255569743932) (lf 17114816759) (lf 17114816759))) (node (node (lf 96218610196615) (lf 1116998268757737488) (lf 96218610196615) (lf 96218610196615)) (node (lf 1144019870952112302) (lf 9150449851752004452406) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 1990851) (lf 801722101290909716) (lf 1990851) (lf 1990851)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577771) (lf 112160387203096) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 1004417075643023374) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 91263492096038) (lf 15906726093) (lf 15906726093))) (node (node (lf 927837191354310794) (lf 900827139401121836) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105564995961000) (lf 864783491727261736) (lf 105564995961000) (lf 105564995961000)) (node (lf 1990867) (lf 116012436029500) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445950943288) (lf 8707746005082144538672) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269899) (lf 1144001175226662928) (lf 1269899) (lf 1269899)) (node (lf 94298575369917379513745432) (lf 109962840309806) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 679963) (lf 8560226073697495678984) (lf 679963) (lf 679963)) (lf 17249018049)) (node (node (lf 31339370061863) (lf 17046683664) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806492703664571351088) (lf 112162668904506) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638241445) (lf 6272640672762163413028) (lf 15638241445) (lf 15638241445)) (lf 3506487))) (node (node (node (lf 79791760605869320014209028) (lf 3473785) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 25841409253391) (lf 774706000816341022) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906513101) (lf 1004417077119418404) (lf 15906513101) (lf 15906513101)) (node (lf 1144045712696983758) (lf 8560081977201117233194) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10134659219) (lf 878307492667850806) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 9371846801737359360040) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 7231763262812585050120) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315186392) (lf 1098976173398392882) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 4362330129) (lf 1116987273641295888) (lf 4362330129) (lf 4362330129)) (node (lf 102816351084699) (lf 1116992771199516724) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 792711603769704462) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 89464347826477860678565896) (lf 7527028270378879615000) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8412670172896167502018) (lf 123158187999296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 792723698129174564) (lf 16577798375) (lf 16577798375)) (lf 3178821))))) (node (node (node (node (node (lf 155659) (lf 3375433) (lf 155659) (lf 155659)) (node (lf 128104984289447) (lf 9150341748868272947224) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 112163608428616) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 9002803831672416895012) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524510375) (lf 7600833264370896437278) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197556239) (lf 950352991003951142) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372022478413690945710) (lf 801734196187250730) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 136350717116456) (lf 33538930286629) (lf 33538930286629)) (node (lf 581655) (lf 6272631650169745866760) (lf 581655) (lf 581655)) (node (lf 2089211) (lf 107756703416376) (lf 2089211) (lf 2089211))) (node (node (lf 6510092313) (lf 918829986595848208) (lf 6510092313) (lf 6510092313)) (node (lf 33539064504365) (lf 900825483422728244) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 78069352562702) (lf 1843423) (lf 1843423)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 95667712540696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 123159127523406) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 1044925280483246116) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 112163272884240) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 7822257243650597011486) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092566125297806) (lf 1071972721200316458) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114405) (lf 9445669807928862441514) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1117015865977405536) (lf 10268893331) (lf 10268893331)) (node (lf 11437512781245968695318) (lf 109962706092076) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2023575) (lf 765686707470549000) (lf 2023575) (lf 2023575)) (node (lf 16779215084) (lf 1044949469739221052) (lf 16779215084) (lf 16779215084))) (node (node (lf 125355869667493) (lf 1008906378532012048) (lf 125355869667493) (lf 125355869667493)) (node (lf 12550856879) (lf 14227767348) (lf 12550856879) (lf 12550856879)) (node (lf 942187) (lf 738671706507608084) (lf 942187) (lf 942187)) (lf 3178789))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416811) (lf 102264782405656) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 122604673794056) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 9445831934216913190948) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723245044522893318) (lf 107212987334686) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11215908654132681343016) (lf 123155906297886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085573321) (lf 1071972721602969648) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783927) (lf 1098975073886732336) (lf 17114783927) (lf 17114783927))) (node (node (lf 84628054252196339615170568) (lf 756691601501437968) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136281) (lf 954858784151732270) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 1152996279987929096) (lf 16711950553) (lf 16711950553)) (node (lf 70927023808609) (lf 9445777908613570691140) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 127005875298439) (lf 1144024264971190288) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 116560447045686) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 81367887446036) (lf 7047258181) (lf 7047258181)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 123155503644696) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 116008409333780) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 1044926379994873894) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361898505) (lf 13087653934) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 7084369471799921393704) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 129757338239036) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956300021) (lf 9003074054247129382960) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12550627475) (lf 1008898681950502928) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 9150593962542034059310) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056415) (lf 9445777875628221857800) (lf 2056415) (lf 2056415)) (lf 3187075)) (node (node (lf 57727112241161) (lf 7379409281792660979736) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 9150593969139103825978) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 8560036937906308562980) (lf 16443547813) (lf 16443547813)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 6862963498122637312024) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503843527) (lf 123158724870216) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 7674647265562168016932) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 3441023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 9371720695450234617886) (lf 11879702695) (lf 11879702695)) (node (lf 100949364644900102929432590) (lf 1153044111294464038) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 882798990016872490) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645284720644) (lf 1116999922857476160) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64325255864357) (lf 864785690750517292) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827033) (lf 7674584199774221926408) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 130849266171960) (lf 17114816755) (lf 17114816755))) (node (node (lf 352291) (lf 100059182432272) (lf 352291) (lf 352291)) (node (lf 1423172670715281452) (lf 12885426228) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1843297) (lf 936826793187835918) (lf 1843297) (lf 1843297)) (lf 3457297))) (node (node (node (lf 1122437) (lf 3473751) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 1008889885857579032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877768) (lf 123159530176596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 1153011673150750756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1417355) (lf 136352529055760) (lf 1417355) (lf 1417355)) (node (lf 8781442908838841073806) (lf 7379562407478526738462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523156041) (lf 116010288349232) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 9003074050948594499626) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 1144050657881211000) (lf 10671546515) (lf 10671546515)) (node (lf 100617327796375) (lf 9150503889449974857772) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 7231916385199915925512) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893577470046) (lf 1153035862406725692) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1368103) (lf 1008908577555300368) (lf 1368103) (lf 1368103)) (node (lf 17114292399) (lf 1117015860944044084) (lf 17114292399) (lf 17114292399)) (node (lf 1990885) (lf 9445471637450629873684) (lf 1990885) (lf 1990885)) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 33538393350181) (lf 105563317338136) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262138234951729288) (lf 950352989393338382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 8707628905994274553894) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 954870333990141982) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526761) (lf 94569274638376) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912791199944) (lf 116010422566962) (lf 114912791199944) (lf 114912791199944)) (node (lf 70926621139049) (lf 1044931877553012784) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 118757524684948) (lf 864777994168942608) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339638497305) (lf 100067235512366) (lf 31339638497305) (lf 31339638497305)) (node (lf 16711884953) (lf 1062924286098374664) (lf 16711884953) (lf 16711884953)) (lf 1729453183866961984)) (node (node (lf 1035927981128999046) (lf 1144027563506122768) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362575921) (lf 139650191573046) (lf 4362575921) (lf 4362575921)) (node (lf 7315693605) (lf 936830091722719252) (lf 7315693605) (lf 7315693605)) (lf 3178801))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 9372062965723380514840) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 950356289404665892) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 8560226090190170095654) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 109964249595956) (lf 3288473609) (lf 3288473609)) (node (lf 133053390676114) (lf 7379562412976084877352) (lf 133053390676114) (lf 133053390676114)) (node (lf 102762974708232082422267924) (lf 140746078969916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956283609) (lf 1071954575231483954) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10551960965571011592206) (lf 783720896249823248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11585104750433446281242) (lf 9372062977818008420398) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1728667) (lf 7674584203072756809742) (lf 1728667) (lf 1728667)) (lf 3252619)) (node (node (lf 31338833158153) (lf 86871619387416) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 765702100633337892) (lf 7449944167) (lf 7449944167)) (lf 3244349)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 7600833261072361553944) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 113263388508236) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 90163980468260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900812294652502148) (lf 3277185) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040468655) (lf 1008893184392462366) (lf 16040468655) (lf 16040468655)) (node (lf 114912858300559) (lf 116009885696042) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528306159701) (lf 1071950177185005610) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295441557) (lf 1008918479804039244) (lf 14295441557) (lf 14295441557)) (node (lf 64325524299797) (lf 1116987273641361452) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728711) (lf 6494001586253917896712) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 1098992666072973368) (lf 16846250171) (lf 16846250171))) (node (node (lf 88253503491431971867082756) (lf 112155286732816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953542815) (lf 954873077803057204) (lf 12953542815) (lf 12953542815)) (node (lf 1153045214564909264) (lf 1098956382189092878) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408153))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 837765199746654346) (lf 8264961083723387158552) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147913) (lf 136354475212896) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 8707800041680603316260) (lf 7449976939) (lf 7449976939))) (node (node (lf 1679533) (lf 878307490654584856) (lf 1679533) (lf 1679533)) (node (lf 35737416622121) (lf 8265006123018195828766) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523123217) (lf 950367285326413872) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523800631) (lf 801737494722134064) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 783709901133381648) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 116559775957036) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901705) (lf 801715504489578504) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953199) (lf 1153049056546455612) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811084653856798556166) (lf 927847081589604368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114259615) (lf 102266795671606) (lf 17114259615) (lf 17114259615)) (node (lf 1892547) (lf 792714902036152340) (lf 1892547) (lf 1892547)) (lf 3227943))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865974057410602) (lf 9150485864056349065240) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5302231115) (lf 116008006680590) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 8560081975002093977638) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 1144021518340046878) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 8264925063722461151272) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 696403) (lf 116012436029496) (lf 696403) (lf 696403)) (node (lf 66528306077753) (lf 1153018270220517424) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959676955) (lf 1008893184392282128) (lf 3959676955) (lf 3959676955)) (node (lf 66524816023593) (lf 105564793733166) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 7674728314962298044424) (lf 761883) (lf 761883)) (lf 141304358969537)) (node (node (lf 31338833174565) (lf 1117015860944044048) (lf 31338833174565) (lf 31338833174565)) (node (lf 70922862534705) (lf 8265006138411358617658) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 1098959680723976212) (lf 15906709733) (lf 15906709733)) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189316623) (lf 7822176178857304195102) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480331) (lf 116009483075620) (lf 15906480331) (lf 15906480331)) (node (lf 140203773452463) (lf 792726996932493354) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10035389090457605750792) (lf 1597492) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638579221) (lf 105564391079976) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098997070630109380) (lf 1071979320820219984) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410315284712) (lf 1044932977064640562) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2080579601) (lf 900814488306286608) (lf 2080579601) (lf 2080579601)) (node (lf 16845856947) (lf 927841584031383604) (lf 16845856947) (lf 16845856947)) (node (lf 1126021966727823514) (lf 6494019603950962294798) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3547567)) (node (node (lf 57728186064937) (lf 6715371531134182948888) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377215173) (lf 9150512907644345892928) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 8781415881189735350308) (lf 7986798631) (lf 7986798631)) (lf 3440961)))) (node (node (node (node (lf 873778601320824964) (lf 3375445) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1400875) (lf 7084333434206809341976) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 136353133035596) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1098968476816965668) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 107213926793232) (lf 1269899) (lf 1269899)) (node (lf 131403384971431) (lf 8264961087021922041886) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 950373881993625642) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724904574675183108148) (lf 9445615764733333897258) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 9371765739143089799212) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023647) (lf 8560036922513145774088) (lf 2023647) (lf 2023647)) (node (lf 17248985325) (lf 1062957271447273532) (lf 17248985325) (lf 17248985325))) (node (node (lf 88255274414894044026257412) (lf 136347495333904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341559) (lf 954876376337989684) (lf 17114341559) (lf 17114341559)) (node (lf 1153045214564909264) (lf 9445669792535699652622) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422538) (lf 7379535382582227583000) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119310502109321) (lf 950352988990685192) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 9445777891021384646692) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789811215) (lf 13087473688) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055115281) (lf 112160789856286) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395921) (lf 1044951123838697520) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130743) (lf 96761050234928) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893641) (lf 918817891967762448) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558569) (lf 9372062976718496792620) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 936823494652919816) (lf 14564368585) (lf 14564368585)) (node (lf 17114816751) (lf 1153052355081388092) (lf 17114816751) (lf 17114816751))) (node (node (lf 127005338443943) (lf 918844280247222288) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019870952112286) (lf 109963377180726) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1089999768121016514) (lf 801722101559345172) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457321))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 11611234469) (lf 113259898847256) (lf 11611234469) (lf 11611234469)) (node (lf 15772278987) (lf 1004392886789505044) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 936839987327336486) (lf 15906726061) (lf 15906726061))) (node (node (lf 927837191354310790) (lf 918841537910636588) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105564995944616) (lf 900812289283096616) (lf 105564995944616) (lf 105564995944616)) (node (lf 1728659) (lf 122609505796156) (lf 1728659) (lf 1728659)) (node (lf 113643749955258445950812216) (lf 8560226095687728234544) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1532059) (lf 783718697226534928) (lf 1532059) (lf 1532059)) (node (lf 94300641436780481776877608) (lf 112161863598126) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007691) (lf 8707800026287440527368) (lf 1007691) (lf 1007691)) (lf 17248821441)) (node (node (lf 26940786663433) (lf 6198817661073102192664) (lf 26940786663433) (lf 26940786663433)) (node (lf 17248559281) (lf 7822347331036307374138) (lf 17248559281) (lf 17248559281)) (node (lf 16443613413) (lf 6494001601647080685604) (lf 16443613413) (lf 16443613413)) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3506553) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049810471) (lf 6715389548831227346974) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906480325) (lf 1062965521542905892) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712696983726) (lf 8707655929791062081578) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299827) (lf 112161460944936) (lf 64325524299827) (lf 64325524299827)) (node (lf 778329) (lf 7674485120582419595272) (lf 778329) (lf 778329)) (node (lf 1153058410180968664) (lf 1153019369732145202) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 6509813777) (lf 1144008871808172048) (lf 6509813777) (lf 6509813777)) (node (lf 138001260109995) (lf 864793387331960884) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 8707655914397899292686) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 97318121824421) (lf 7600815246673852039192) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 9150593972437638709312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 792723698397610020) (lf 15638257863) (lf 15638257863)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p35473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x357c31c809d045633fc82ac7c50ede3ed27eec77303a641143508fa11a52063c7e480990b4a08ac3e087670f9e34c46a58d3f07923f7416250538e1a0e02828c63b1ac1413e1cf867ea09b0e64176904b8b7219fa3b2c7650011412614e805d047616cc0e850478bba3f92817c5fb205d40fe137804d207e06da3b4c769001141167e4819104be2c52821cfc903222c52808c64b014e0a94808417382e6035a820c18d04de06dc02682a119fd40fe2fa82a31ac140f63268576a07721cc42d503984823f9281bcff705953f7604e887181d233fa3cec3e5080b11fc202477787c6174427383f28ee700e47ee469f8eee1e72086c69f021a1dcc43850198bba06aa7eed01b035617742f18d5d089a40640c88b9915c618445d88fdd1a9606443508d31079e2e3a81ac5e3035540ce1f28404a063018c294502f8e7619fa816c5fb0c5940ae433886ea05319541639027a0422162812c05d0399408644287d0a02b029c3424ffb8392072c00985b3047d3f1e3008d5c871f179c0d3419183220e3c1b28ffb1a7e405469c8fc71ac60c448105023814208f2810cd03007a03fc0d685af05dd407e681901d9ac6405e07f8fd49ff7405c69c8ffb1a95405e0c8825f071e34a442fc3671a95196e32d87758eea217a7fdcffb01fe340c1848d3e9ff706441c783651faa3fea7e1c8830f6506460c781911a5234e469f8d4b06120c2c6818d6301fe0dcc7ea438f9f860e3c2e5c2411fd90e3e7e186a11a62172c2f181a703560984007803d1a9634a4681831705fa358c69c868d05da40041c78fea8b973f0c80b8fc32032358c7f6825f1a52357c2e586a10b5e352c17f83171a72340c7b48f4f10ae40043b387c11fd5406e02085e9035540662f39017807206aa7e1cfc32027404c69c47b78f661d9c42b86548edf1dbc3db48498b521dd44244fc984821a846988039035a178c7e48d5ea02b0bdc17c8d03201a358a809d00f1a7d404612f823aa01f0bcc6a5500d807a402e2f381aca013127c2bb4fff87ce017c250860508293f261298d4a9f8b18e41144fc39f92340c01e8fc51a7e3f246818fff1e9e1a347e150078c82401632185769fff3ffc69486a120023fac3e087670f9e352c12081d30d4234c4801c3c9058d3fae1208feaa0030ca47d04fff9f92340c07f826106e63f541778ffd8d221c9a7fdcd63061634fa7fcc2c71fef1ecc44187ce8fdb0fa42bb43d18bce1a340d6800f05d90e3e3e087670fda1c7c1c783d11ac93fae1148b0f8c7209ac6af46a184ca34fc5878d030d420c447f54ff5910a1f0a350c6a11fe707fc7f74fdb83fe0a1c7f981a90b5616b47ed4ff3801600340e685b304753fc614382389fdf09947f6c03903493fae6b18fe98bce3f927f3cf5702151a863508d630bce09947f2c03903591a8668e82650d4235747f1c20d1f8128461e58a108d4334fc36b85c503ca17cc35086149fc30f9402085e908013e1e1f280410bd2100a350c2651a7e1b5c2e28b0f1a0621343b5886d0d42139c7c34fdf8c8a08f27c3cd570f2701047c347738ee61e4a7e0c5dd034d3d4e44187c0961f099401e8b0f1abe2c5e2f181ac961f00f41328d3f035a17742f38d5d1ac63d4c6948fc11ac61b5c3288b0f1a96093458b8fdd8eba1ca2587cd4b079609345874f5384ca3d4c050828904753f6e0e6801304753f662a684509faf21cc4004fd58d1a0bba7e9c289046d3f4602085e903510de61bc85769f9f216c7e6c8730f553f2e32780ad04793f2669f83091a953f1e2f3868d05de003c0d64fc5835a179c69f8fc39ac63f061858d4a9f7f03fc1774fbd8c9608ea7ddc6571f731f0444188569f6f14f42cc4fb5831e013413e81b68f3f222c3cf40df8a161e8443d882c81bb037400980de9f5f3ed47d789cb095e27327dac9c3180e12cc6044fb39a9635941e68d3e9f63056c0af82ee9f5f12f425b8c169f5b01242f981b69f5702b42bb4fa98c7e0fa423b85bf0cea118a7d3c0a70c8a08fa7d2c87910f61fda319c63315793e8e43e880d90d620327d0cd1d1a6209c4694463394f6184456546318c6616ac3184f9f8576289a7cec2b516493e6e0f081d51a213e662c384c508b612927cbc15902e93dce2c48f729bbb06340c5818f1bb93e5621e84330a513e4e1b982f10b7208fa7c8c7410d053e3e326823a9f1b3e1433e4f8b8702114e38b87150b7d1136229851108993e261f284f50bca10127c3c5e903593e1632486470aed3e0e22f85770c8e12aa7c0c54d02a13dfe0ad815d003d3df62a681529ef720f430ec8871041186e30e85a10c353de622b84689eef1184255473d8b1614a439e85769eeb1624204845b098612927b9c40909513dc62048587098e12922cbc5870992165a7b7c70d0e4d1a16325823e8d071a142d986829edb153c0a94f6b846e08ec0aac15f0c9a193c2bb414b82aa14540a54f698c7219527b3c5ef1ecb18ec3374f638ce219cc06d4f61855607427afc5d90c553d7632e86610b7d3d6e32f86630b7d3d661718326977b022c2274abb8a760d1c36f45518aa22aec564817d13ad2aee0c0818912b5154655d8bff02fe26f227fc4d709fe15442764a3b94763d645de833b172128ee5288a3b066e28ca7acc34b06822df27abcd03028234fa7aac09f014615da7a9c5ad1ea300f40d64f4f81fe0bb27a6c18b0335) (ReplayFast.packedGroup 6 0x173c0cc87a90f56221443987e10fde0e341b2838a833f34fc0b38d0f03ae09040c5863b04fe17d43b381b511061ed43d388850f8608ac001819f20130c1c6a54feb852a422a50fc2951fd606bc19781672012287c6b0908ba05e08648404a1f9a7e096c694827f2116287c1e58d4aa11734fc19d83411689422606b805b0a5140266b282951fd60c6c80e8d3f02ce343c0eb832f04b634a412083d920120cec7ab908706ca352c84481c11ac542264388fc88fe3219c3f8508781fe0ba2804cd3f07b20a540b38d0f03ae06bc6248c4b143e27e413f82191ac217ec33f86810e7e402280ec37502e20eea7f5cd3f02ce343c0eb83df05aa352c18389f51a7e059c6878d4b060e075c625859d12c234fc0b38d0f03ae06145704f638bf619fa1c5cd3f06be0d7436a901d1ead0cbe1208d3f02ce343c1348d5f1a960cbc68e81d71ec60c6c0b38d0f0316173c69f830703321eac43987ef1fd60d941c54feb8b723faa841c09b04fa08aa7f5c1671a1e062c2e78d3f060e06643d488850fc20f2c1ae8fbf1ead3d8e120825b1a5218d41978d1d1a7e059c68781d7031609a46af85cf1a960c1c0cc87a711061d9c6b087ab10e61fbc2dc8c4b21060b54167838b06ca0bc41dd83bd0032040c0808f6302e90e2e69f83cb02ce343c183838a9ec716e41d88feb1ec542161e1867101b91d9e13f8766a107059c687818b1a7e352c2e7830703ae06643d688670f2216e4841836505e23f9e07c80ff1a051d9e2fa87669a07059c6878d03005234fc1838fe6a107059c687818b1a7e352c2e7830703ae06643d388830f821eac43987ef20a242047d9838ca1030f7c16e432f9a7e059c6878d4b060e09a46af85cf0b66096c694824103160cbc0cc81d320ff0a3c19481ca865f18d412081671a1e062c3d388830f8241fc1168365065d41fe2d9809b19fe0174148907d86520742197c63502ce343c0c5822b04de0ca4800419f848234fc0b38d0f0316067c0cb85c903ae35741978d1ca0f71afc2a586290df541e603181cca0ef096c694506d814e41b283ac5df0e4541ce05080b8a0e33d4c3d3506f8d1a0bb2401c839100541b6145823aa0d73f0c3d3505182ce343c0c5826f052e414411450698b720bb2833c5af0b72199a832c4770aed418e23a8576a0c3029c11f505f82ce343c82f8d290492352a82fcd4b02ce343c12a8d5f20bb0284322904ca0b718e432c504d84b608f2822c40d003d410e1f184e707e140a6340816d0906031a801c72b077940062d985b903a23fae00a82f09fbb1ea481082c690bf09bc42f8d57802600640e885b505e1217e1378d5703a2005402e82f119fe16e4139885e9aaf09bc2d98607047e358413a8d28880b192c1b9823e8043177c0b38d0f004200b40148d571a060f9427a84049f93062c2e9831503313e2e31b86549f13059c6878f61849e352a438c7ab10e61fbc1c5485f847e34a23b9c53f0a511bfe2ec862e865f18040b38d0f03163124625819f032e17042e985d503a6358c6ab862d0c5e1ba47ca832f00c2073a350c063039d089601f8f8883831a347a741678d4234c43b982251a7e352c1e481672086080c6ae90451a523f240e9826b1abe18e42e1902883231a341754167a08a34a43508871200234e442f86ff208a34a43508d310ee6089443881c104e633fc137819102ce2dfc0d1c39d0343027406b41678dfe1dcc11288710382070c3509045200234a4698827319fe410c0d081a303220e4c476809d02ce3e2a37fc6a11a620f5469f46f78dee144c37f4b0f8fa6213e439884e90e308948228d290d4221c4698416782ce007a438c27504e6358467f876b8c0e01747b04225a08a1a847d08d1d1a52063c3b981d31a7e086c2ee8871044a34e418e81b50f6a1dac3e18fe5208a34a40c7885f1fd50896112905a8ecf063c3d987c1036e0014115422590e234fc82286a11f423474694818f1f921dcc0e98d31044a358431d8b0f036e001411587c10ece1f3c1ea90450ee61a847d08fc903a60b1c6984b0f9f921dcc0e986a1200634c2112c77310e21a8410d8d3f208a3e8468e8d29031e3f240e985fb044a0c6c0da87b50ed61f0c7f583651fba33fc04d8b0e9fbb0c6c82286a11f42064469882ad20ba0f545a28015073e412c17742258ee61a8410d90451f4234a40c7904d1fd6417c1128fdca0bf41143508fa11a52063c8268fc9161f2c3c115504d8d4234fc8228fa10f821d9c3e787731f92074c3508d3107aa0b1a438c7730d42086c69f90451f42347469885a50bea358482d905f06360c7469c8fdd0f821d9c3e788710792352a7eed0451a52063c7e48feb04560d9404d82eb19fe16e4346826b055a40bc39448719a7e347482f831d1a720c6c3b985f51ac217b47ee90450d423e847e481d3032234c41628871055a2d14826801501ae0e941cb867f0b720baa826d04d05d1417e3b98d1d0d4234fc8228fa11a52063c7e481d31a62417c00281b320071ecc3b38d4b0f9e400a82fc7731a3a17d46b085a51a7e41143508fa11a52063c7e481d304561f0c3b587b50366010c0268cff20bb3f7482286a11f42064469882ad16820f545a2839d01ad416e01c905a9fbb3f74006905b8d421dcc10d85dd035941666b082ad19fd415e44588749fbb026482286a11f423474694818f1f921dcc0e98fdd04d6)) (q (ReplayFast.packedGroup 6 0x221c3cb4d638a8e358a7d0c129029d3e262fd87429ec304b40a74f578d461a9c2df47a590861e926b1c75b0b35358644587f49a63161c7db419b805a066a681c53f09f131260508ad1853e3ef23d9c7b311061de250fc60b0c1214a2437c64b0cfd217e2e286d30c291a8630586a08fdf14a43059078820716e408182ee8f8316cc3d5c05703991e6e421879a8d0b001c80945a78bae18b21c5c5d90c59067e2eb8666818f1eac439885b0ca9008601081671a1e031c1478d1d03ae34fa063c02102ce343c69881e91a7d00860038d3902ce343c0c580c71a3a0a3c14d82a9054e34c46948d6119fe090c19787c510e61eac01040c79a96031c69480071a72059c68782fb0492031c69481671a1e3f9c0d787a719fe220c156819f1ac1031e0b38d0f05120a8c6988d610bea41043d988830f4e3d840038d3902ce343c010cfe705f6352a003c1671a1e062c69f80071a6207a4010838b1a061fbc3d388830f66031c68e85a70d0a34a4150903f19fd1a162d380c71a3a00841c58d030fde1e9c4418d3f02ce343c0038d3103d2067c0d790588b4f34fc0b38d0f000e34c40f480c70426169c7d0802107162b422d3c5a719fe031c68e80210716340c3f787a7110621843d98d3f02ce343c0038d3103d2062c053823f0d0a18d46b082790bea31240da866d078e0c6c80145a7818e3474010838b1a061fbc3d388830f6634fc0b38d0f000e34c40f4818b04ee06bc0268d29036e17d46b080a10d09031e010838b1a061fbc3d6886710de1e9c44187c1000e34c469f81671a1e062c194885f143e40046ab8f57047e33fc694809b065e08ac6b085a30b4e181c0e881cb002a0874178902f0d1a35940638d62943f00841c58d030fde1e9c44187c102ce343c0c5829b05520a9c50f8d289eaf0174438821d0391340e0038f891a61312e32280a104c608f2624c021071634fc0b38d0f000e34c40f480a7046e09047ee87ee942340843d448718c02340a3f7cd3f02ce343c0038d3103d23f9a010c36506e634fc0b38d0f1a960c1c0038d311a52090c1e481e910e200823e1c6070cfd0e460558576845b191411c4007800e417c1168d4a86eb02847e9422d8f86001c1c580210f5621cc3f78d3f07960e42003c7c3000e34fc0b38d0f03160d941b98d291a960c1c12480210f4e1eac44188730f82216c82883751abe173c31c822d0132026c67f8a1108ca19621bac3731a52059c6878d4b04920d9469f83070f8600843d388830f8241441ba8377000e062c6248c4b20ca3d5c11380990136284467f47c39a7e059c68781d70f853d5e6258c4906ee0dd483283731a52001c1378f570026027467f828104fa358468e860720f93d5e13781671a1e352c1248a1119fe0a0480e863f1ac1284669f80b9001600dc06b83971eae052c508501d84de0a0413e8d611a3a181c33f86670e7641d2804c0a104753fc609d83629fd7152c2944fe78042352a7e4c6451fe13ece32582389a0701740e847e18bae1804103862c8ecf028411b438b9a7e059c687830d061e407a003c00720ed031e36a869c800f001c0b382411a3a34fc68781d71a960c1c01087a71106067c6b080c71f661eac43987ef1a7e059c687830704820e420cfc63b0ecd031e0cf82d50482352c69f81671a1e0c1c0038d1d03ae00843d488850fc206bc67f8295018e04ec6248c4b1fd60f2c1ae831b203a3e120cfc2411a9634fc0b38d0f060e001c68e81d700421ea444287e1035e33fc14a80c70276067c13f8d61071642046b2438b82ce343c18383cd06c61b3436a86d91ac635742ec902c833f09046a58d3f02ce343c18381d7035e33fc14a8ad8800f34fc0b38d0f1a96001c1c58d3f02ce343c183824100421e9c44187c106520a3c0b38d0f03163f240e5801500ba16d430382f119fe35841b2809b0c760a0411740079a7e059c6878d4b060e09040c581d3059e00843d388830f82067c3038007143f358467f832f8c760a0404d822a833f352c0e982411a7e059c687830700420ca43d388830f061f0416782d50316074400a804300ba33fc04d819f050235841748365045a18d433f873b143d067e04d81671a1e062c113822b06ca18d431d83bb20523582063c19f1a3a031c02e829104b634a41208d4b20fa001e02e8fc9065e34fc0b38d0f060e00843d688670f221e9c44187c10b6a16dc0e186071ac218ec7f381671a1e062c1788365045a0264003801f006e340a7e4c32903913f1e1488601040e4092197cd3f02ce343c0e981f11f8e0732063c19f1a3a0cbc12d8d2919fe031c13782811ac2181c83f81d30cfe1cec6a58a1f9aca090469f81671a1e0c1c01087ab10e61fbc1e68390818f096c694809b033e347419782411a7e059c687818b1a960c1c50f828f065200843d388830f821e0c11582270c760d946b086070d0241fc0e8848305aa010c063816d077500860b38d0f0316008250fcd3f02ce343c0cf87c39a3a074c1c5c1f11aba180483f419f84b634a41208d3f02ce343c0eb819f19fe40240d7c04d04fa062c0d781b70b4216940cc9071210506be0c587b30f6a220c44287a70f8606642d19082804306647e481970b9e358c0108d5e833f34fc0b38d0f03ae06bc197825b1a52287c0cf8d611fd60e2a279c4f30d590e2e6b282411a7e059c687818b1a963ecc18382691abe) (ReplayFast.packedGroup 6 0x454601d8400a25f44bc448514f81a23dda8a6c09d0171452e446861d09d945262a28598a28f00d4047514582be1c3489f514380a6023a88ac15f0e26445204bc05b012d45068728576a27f1c9439185770bbe190c333513d889e44ee29186fca273157c39651379eaa02e2285c50b101a10ba89ac53d0b3d44ce31b85c30c2e195c898c847109944be40e848c86ff0dfc2bb512d8062023a218c431104213a2895c02f0172004c04751298cd61cca893cf85093e118a892c4090949448e3838762a2434394391511f880e122a88ec6151066213288dc55f091504de22e8576826304dc0984f7b9ef613a288cd0a50911445e40a8824a10715e434d9082a22b1d0c24a8576a227123c8528730a22313ac887c61d107a164a418c705106221fa886c12f003d442e28a8f76a213152c3148f9b9f36113a883c5e50801403e8078006a1e3116c25150cd8a8e1662508cf4d14220b32842c15f02d5420e2c98f7b09d9420609781049f8b1c143974fad8bb610027d4c7070e853e7622b84889f37148c37d4f838c52113244bc031006a13e2445c137110f016429441318262007a1fbc4d907ed221615690849107028c7d4487b8b123e0a43cc31721e121ce15e90cc833717540cd486d8b863e2a1bac25b06e921ae0c6908290d30a5c840486783be3e6a430c2bb1f3921660f38fac9087063c7e241b3831a06ca0dbc18d036d06d60c681b48457063c1154227831e089a114c18f045108be0c7822e87df0f8c1f743f187c60fc21f9c3e307e513be26b84ee8333062c0cc448b8b02122a276c4d709d913a626b84e88b2715fc2c9472f8b061cba0b7c58502dd1cc62c187308e5b160c39647358b061cd2248c5810921123e2c0848e89131604244448d8b0212320cec18b0339065e0c581969063210c418400990e600223bec8730ef920ce44288328ed322143b44855910a21b23ffc8850ffd1ea644287a8908f221442c481590d620523c7c86b0f1d1efe43587be905721ec415484590f621e2416c8871059204644388108f97221c3e5482f911620ba3f2c88b0fc91fce3f9886890731fcc42a48058fe620123c4c8390f111dfe41c877e906f219c44b47e390ce1f8a3c8c8670f2116a644185a88ecb220c3b24835910621823c1c8830f0516a642285a89067211c2d44563906a158a418c8370ac520be4188562905b20cc2b1450b905e142a415c82d0a151db6415850a80131db400451058be606e60c681b8a1470dcc11c85b9046e006417747338b061cca55dc6b315753e262c58f88a0ff153c83f4d0389b2340a850c58b21413e5e2c390a28eef00ac3bb432f831e0cba7bbc58d1f2d34e62c48f7687fb0f941fe440387ca100a349c4dd0d25041626f81048b3b161c2ce45998b0e166227ec4d909f913e626c84f888c70fa423143ff87ca0ffa200c3e5080112962c484a48b3f161c2cf441587ce1052253c589094d128e2c484a28953162425444ab8b1212aa3a1c58b0e85343e0b38d0e800f001c69c5103825a3db20bac58d02e940ee2a2903a9fb709647ed45978a8a165a880c01f1fce049c0a6459b8b0e15142cd50ff8e8a425a87ec40b0a5143ee00a811ca1f300bc04650f78b6a18b2863c4d90d56431a7c4c6c51f1143d6293814ea1e716242048528a1e30c4418c8e16a1db10dc2944cc989ce332281dc58721d9200681d88009013101c7bc842d10122042877c1b11cd943b62648598a1d7131424050e9896a436a7d2cfa507b9439e38883dca1cb1c2c38485bea1c715d4393480b90f6202a870c5bf1eae1ae437a48899116160c444872ea19f1c14809507f8d7e1bf2275c4d709d513de2c690ce87ef13dc83f83f70ccd437e2c3859aa1bb184459350db880e10ba27dc54109f5436637e85ff0a51435e3a890d58d761be23b8c00910721dc2869c4d7020e13b2868c587219f15242cd48179116205a866c2c312f513ee26c84faa0ff136483f50cb8c2214dc0388407096e10ba864c5150a4e1be2863c3f709ed13ee35484fa8f9b21ac3e650c5a1761b7a861c6950e45430622d8576a17f045c0968543029d42f624d80dca177187443b50b9869a42de34d86dea167055c85950b58a9a053a859c32706de1f643f3c8870fcd42c626b83ed09d142be01780b88faf222c3eb502982b2163409485491f2e40a40b550ad8dbe415e82b87d6a157407443a50a9880e20a644588290a15429e36086c50b7d1fee2ef86668ff31fec3fc50a591222076435881c9eb31acc19e8f58a1471d7c2cd50a18ea6166a84fc4dd0aed4276300862ea1373d5400f50998e121c8a84bc5870a8e166a84ac6bf0df1424e2ba8722a1230c5470a47db90f61f6a3ccc87b0f31423e35e86b90b7d358638687228e233584444470f8e221c3c2df508d85023b4a845c4d909f541fe1fa84f6a0fb136427b48419086210283cc63f033d358e2c58d62812f10342944095812a002c04b50778bf641c62eb862ea0bf0b8c77f50598ce619dc2df505180de10b2820c54f029d40fe19d8326a05f16342a781291f2e40a60a9809d00a63f9a810c54f1ec11f7e3fd87de8ec3161c2a38760a03f191411d501d91162222809c5830d6e1cba801c11702d53f9e08a8111003d3f762c38d629fa7102422847618ec2166a7dec43110432084404c88710113ede2a78fa0904721ec41147979042))) (q (q (ReplayFast.packedGroup 6 0xf2c658529f8bf616242c5863f0cf94a760a28074a53717d40db529981364a1a94bc77d0fa54a560db92938c2e29e641c87bc9407014c06c4933926629e44ef8185128d24ce501817b02fe24ca501ca0302ee259a948c607204903862c4858d014e017407045098a9e1bf2192c309061a38b2191c3250a120c8a947c0a7053a08ea946c0251e994a2e031805d09494a26322825d20d94a1e31d8275059246cc1155283809a4a0a942c2a504754a0e2f9928184ee0b247fb81b6a4ff16842d28656a4fb01dc93dc8050f0136f693d8dbd0626382a93dc2fd05f6369a93cc66b0e6149de20384b5091549d629387430c0e0aa419881d09ddb49d46e48e1906023bb2938d271180e12d460b5275a4ea37041868e0ea4eb0bd417b8daaa4e7040419582eca4e312c425d8c08812701540a48092a4df1504354907c9f37152c7cd526d8a4a10dc0a6446d8a5e11b2935c5d70bbe1bd2280c533096a164a244c8911126207442084890a02164a934c0a1047d189631286faa4cf00d42ed8441080128ce51983390676281a519ca33068a2b92932c351067a0d4c4fb5263851a08ea930c11709f1377e20b862a9a2f17842f287289a0b345c0f681e103f2341268bcddf03e6076c68b4ddf9bbe342292fd25f1d26389c1218ecea4bf497c122824f1be5497e70182491cf949763259008a4b7198439250dd959e437459d40938062024a92cc0ff05e1495e09f80789d57076c0cc4e3f9d56092471f525583b607846ff52538e0e1c92928c17b117d493e23e84d0a49b005c8534a45898a167a49dca45127606140bd894ca49746ac3164fb3851a3eca924c08500fe007a6efc1e71bbd491e10581a48fb3055c3ec91fea48b178c0d347d98fb21f9c1b552438a7a437a920c943097e297291fc6b11f8948f62bd8592a4770344065801e8f4700f402084f88ab31e8c40e87a10b0a02fc203882b0ab2122a91cc53d1f2d48de7ad8724a46b06fc306523388c2007a918c64308c548be29f8450a45b16cc315522b806e00ec27c51198cd6101c22b91190e6948a68728724a44f41bc8dd52259a4604fc6d85223a3a6175c10b51d38072474a910c09d01b5487e30b921d90721ec290dc705111148668da8722a42f15c424049e38a2a1494227493b93c605fc49d52158e8e29b2909c5b90d5948461c38efea3b71ac48ed520f824a483686787df1eb1478e01c91e2a41746541f7508182c242023eec12523fe055c3ee87a502dd48263328724a40f185c03b92058efe214a901c49b09a1480622b848ca21b04cc88650a98b0242a2285c581080e142a8ffc1251eb147f60ad84630aed47de0bb8a62a3431d7c2ce50fb82b605aa530c15902d511b62be83ed08d922060bb8a30904f090c128824f1d291e56124824b1da11a7e8d591550c5513fe00590fa89df003400c811c883f14d4530441b89ae106c40f88270c3a20a434f8877028e107c370441b89ae13fc277841b028e1e5434f88291102468220dc41b084e47da8fdcabd23f305dc4e151f7905221d437051f58d6647ce3588bcea3e31f6c44790ce94c314c429d8a60a3df15f427651ed888610d429451eb8bfe17f429451e7a3ce12928f4c57909d9479e15684a2a3cb28c40bb899ca3c7474c39287290e12179c35651e1a3aa4784535817b159547863a38a6d02f62b328efd1d1176146ae2ec91aaa3bb0b8c4d351db8e8e472a848c18f0486066a7b2c2751ec93c16124824f1d09391e7238f0521223bfa782c2ff060638ba723ce471e0a3d028ecc6b7111322242c951d38bc6474a8ebca37153e05dc4d34a45955229140bb89aea3ab299c563817713a9474e13581aca3a32eb43a38bb2a39f473c4cd8a9702ee28ba8e7ca9902f628c28e6c58d0b160f124d5c6b10d6626aa8e5c57922a547260918f58a37b05fc4f749f182f6250a4adc9f112b52a6e51991bd1535471e29891c58d3615f48a951c38afa1a6c3599152a3830fb427551bf85aa0b4c7c749f1a37e27c40bf8a68a37f06140bb8ac892b725144ad817b13ad46ee38691baa37b05dc4cf4227813609cc11351bb87021c948dcc263203d3c1617d8f04a36f00dc08e47df8fbe22528dac57502d546ce7fa87d09a07022c0968f7c87f30fe408d8d02a3631dd432b4889911220ea8d7c60103a146b6006808ea093029c82451ab8bae1ca28d4c45b01aa12aa8d3c2f706dd46963eb8794a347015c87c51a188321b828cfc5110945467635886de8c4f188c31385bea3371d543838722a33318fc2df50d58eae43528cbc6290df9465640287b08ce319d433885bea3271784200519182c6032c0ba518f882a14a288fc02f2299445e05f911e88db13a488b846ca31b13a436dd0bb0db5462e415888ea31317941fe5187825602428c2c33d0dbd460e2918450a3031024251517f80fe04ac0a6517d8a26149c0a6517b80760ffa8bcc03b22ef17942014f9d880e3e72888c5790a5a12ec1f69110a2eb0324067801ea2e73dfc0b5517180ce03da8b7c7510e0e45b635d874285cf0b9c349516b8c4a16fa8b4c6951ac1459e2f49032a2cb04a47bb51638a4e054a8b0c12902a5457e04e8fe6a20304ac880515d88121342339c6770ce63d5a8adc63f0ccd456602b821488eb13642bb84f9007611d489b51578ae21c9a8aac5b50d593ef61f6857d1f7a13aa8a9d0c509d9) (ReplayFast.packedGroup 6 0x42b455591c7247a483e25f8958a38f1acc41d883f203a2114867938f0dbd42b60af90852006041c8e38ac48fbb42b45e48bad0d66049419e939517ca48343ee8c3907462d9405e89d4a15b14d40bf939f241e466c34a899d135226c419e90aca41f4e7c90751c3979e30cc8e18bb2a41f26744d489b1241e27729cfc15f073242148018107273b26744d489d313564e6e19e91c6a73312ec4e15397970a4e4c5f1538781424e1a9a6c54326994e560af90852006041c8e38c2ea7271a6c27653918cd62b029c7c69523362b321fbc53f07ed4e2e9c589ef158e06144ac506f9e9e41bc2d785b90cce1c9a9c6d38d068e0d4c5bd538d94620cf451c538ba3aa05ec9c4c17f12854e1e12d80b8a70b045c9b29383912e05329c0d10102a54dfe005800d01ad4df643982c1159d4ae60af870d25714dee089811b003d1b8e29d83590dc54de6862833d17754dde8db816aa6eb38143ca8e7e9ae3364c6b882491af54dce74586d71d5d4dc611e85ad03594dbe1f384db0a5147f600c84df23f94db6527936b957205dc4dd53698b1613643838f54a6cf169c2eb92e0a6cb49842a191072699440628a9100a6c7049c08250f58a2643d29b0c12b00c93d1e1f686111e8d4d7e28c84dd26bb0bbc19a535b9d963b542738db8a6b34d641e583d51dad4d6676483cf1e2542de228844b0bb640ca781c543269d2b0e029802f012127467538f0306ce3cba4aac95502fa0624561495592aa06044e8494b8a6242da372c6e502fa062454b46e593361b760c0894a86df153493081170876053203ec88d0fce0dba03dc07b000201f2281c6dd0a061b929abc875203a4cf29aac733214a4802856c6b3215a47fa9a9c0cd1a712326464801ea6a304ac040814ca69f49849a686ab22a1431629b857d07da1a6c862534d822e422a909c5ad24254d2e2a284c70b314d2629d810923894d1e2888598a68b24d40be89e0a6870b041c283dca68315f48e04133826603f400f4931926205f40c08940926327b40c48930a54f07b4953528383c24a0a8edc53523b51f6617187d8a10714d48414fbd8a5e3ef299fc12f02e93aae2e48eaa864b0c44192526d8a2249b23cac2430f294cf63a4923ea663162c99852ef8af24bba27ac5e509e9468e10291a2a67717ec2d3527580c249d2931c64b24c5491e01992468337062c0cd4fc984ba3f2299cc53d09f14cde2a48f96a18f14fc86353358d621cba919c4a9094e1044919477389b21dca862d0c509d1449e2bb80a9224d4cce0b28174a663136c1f3854f0d7614a2997c7471259390e721932f06160c5470d532f9e1a3cec1878e289e333c3417c8f3a9c873c6472183071e754cb62db85b10c5943ae1f283e921d54cae29e907ca64f1aec3ab8508a1ab153c86a530f8b124c62928c6b12435347e68f875f2649486633f84aa9a3f347c86893249bcf082c0d44d1fa64e00442de801d0b62347c92186ad023a486268fd251115205dc45c4d058aea1c92433cd05261e219c6f381eb1a3d4ca61f283e70a9a113a993cfdd264b22b40bf8924a64709a41f05321a63e3a2c1288e74a63f090c1258ec2a63b49a4136531b8e1a1c9277dc6c71df54c661f484db262f057c3868576a62b3b2c6c682731d1d49862a19260a6271c1c2c5931187d2136c0ac8576a61f34146998e0303b2395a986c54f09b60f9c35f8efb825a14a2777c1690aed31a60bf88a498cb46e41c04c5f98be31a41838c64827304e42944e1d825214a2708ce111dde387417d8f0e9ddf0bd41798e2a9c23384477783071df54c2e0d682d503554136050904ca613118425252ef8a5a164a27ac4f508050db63548d6086d70db42b0836aa2d718848b552ed8bf6191c2df52858a92428264dc0a70c964a12649c17b02fe24d2638c403090131b66388c931936093c6364c93848a4bba638ccb518e2092464951b9814246e41ca8c4a998b002c00980b899034bb4640824f04aa3312640cc7104a632023cec03b0bc21e725f6c4bd17d94c1e0bf893c999b321467a824f19994bd697a8c7ca60b0f040dd8334a60731f4980cca10492337a656ccad049233d297fc18513dd493e2c48587249d4bf65b68b650e8e2daa5adcb5516b61d1c5ac4bf78cd62fda97dc0a123714a06026928090b3063442c52f9a0d6067297bc05701194bd665e824f19bd4bce90e8614a5e308f42dd801ea5df090c63c52ed99ce32d41288c78a5d3147c2c585870a1e1c7c97452eb8c02072a973c5dd25cd4ba637d8762a5cf083c972c03303514b5e10492d6a5c71dfc3d752e18b66199a96fc21105bd4b7630085a6a5b711140484cd58c02073a658ccd5079e32c266accb507aa335296cc05700a60aba557cab507da2aba96bc60100ae073a96ac63904554b4e30381caa5a301740e452cf96ca05fc5494b538b1216344c58a93017e2d824c1cb53017e260a966c6370cad4b2e2428f66991b31e465a81d519194b260188090a58f180495b52c580ae0722961c057258318040e652bfa0d64a8a95ec5d30d161a7295dc5690ace162c2c683bf07864ae61188380a56f073400b85be838f071c19a40e1853a038295ac04925354ace30381cca5631f4416452af809206e2956c47d24054aae2c4858d013a280a954c63b04554a9e2e485ef243e0662952c5ef0c2d4a8e026828325354a8613f929a9963)) (q (ReplayFast.packedGroup 6 0x11942a491c1269e454a8e0d36d23f215248e09261022e0fe41f293d902d54706418915382fa274a418d1531ab647049bc8d5b22a647049cf8830a3834db48fc812d0a9247140a9814f22a6356ca0993f9282201fc270846526da04541ff91f90a9216642678d5b020e454c2be85310b0e24345f793e11fce3dfc1f691c1103e4074a0a923f17b150564dd83a70e1a2d5c057857710c20b6c65b5413a6da47148a98d5b1a0650465c7835115ed47169fc86b126da04b48a991f90a92356c8e28107029d471629891c49063356c8fc915327f24d2ca0886b10afa135c2c28b8f17ea2f644a5845702ae20c2a08cd5b22a64fe43588531210a041c8e2d1c5171d4fe69fc8d5b22a63012a07c17d1351454e8a9834d281b05f44ce5153a7f215f4298817d13ba2674358869b22a61b7c0838875210a407499e89b0934b264c19e89a4a6f34de45dd53f9a3f24a149b6539fa73e2eea8fcc9d502fa4fe2657c81f104a407440a91f90e5d315666b8caf01da3152a05c2c31609502612f9072a80f090489b53f99ab62ff29b6cd5b26da4fe2a02cf890b7d4db60be936ca31b14c48c653f99ab64fe2a01c1bb042d4fe69fc8942a8031514263859ea7ff193c23153fd88a615da822c3e720892dce1a9834716e54fee0839084a7f305e49b653e7a1ca4f9a9fbc353171d4db60b6936ca7eb02bc09853f38d8e1d0a9f8c2431c5d3eae7d58f6aa7df1acc1a186dea7db175c31553eb96ca0acc59c47718ee21eea9f4c6ab0cc61c9a9f3c7250e461a947ad4563903a158a9f2cf110626387a6decdbd1c2e3bac1808dc69ab7356c99b93baa7c7287c0e746cb8b6e16f4365936ea7c30fa42308fe6a7bf47ac31553dd842621c410e488b82ba15bc096936f11163f9a90cc5b707ce16ec1f49218a7b749842a1811720064d3c1f283f927b34d447bf53d78a62454a9eac00b01714f2604e8e9ea3f3157c23451678a9a02427a3c265248d3a7e02980d69ab74f246ad93ba808301048b34d5b8b0e119436693d31ab63e5c3af850d0a8a0ff45318a5507da3d1c16a82d31432451451383751d3e291a6add3d30b0e11947cb875f0a1a15141fe91f9012a05dc4e989c31ab625a28fcc46507fa0b54169914506ea47e40bb89d31362262c4bd83ed1d3f088474f4a4387da290a7a3ca050c623d1a6adc3ed00e6356a1fecd1707f94f4e3af83e0a7a33e2492553cf888a18c29e6c03d162d4f2e385823ca79348e49dd51078392072c0308a1e80cb034c03248978a7a422c8839338880310ec44b8400a78f02b411f53c5881a1dca9e1c24f1c894f063aa9252a77f3afc17e8eb4a77b144c28a8334a7770f1c3cd4fada1564cd221cc4391f594ee62f48f50a76f0e4c7a753b5892e15da9d9c2d507c14ec601e811c891702fc24553ad80a602320d3c5e704ca069a9d5c5e5007640ca195c32d065614a29cec50f0aed4e6e2ef85e109f9302e298853718154e5e22b84b10cd6122439953958bce06aa742ce9b1d0a093c6fc538d882212aa9b9d2471c5d4d261a99348a47b194423651ef81a6007a8e1c2211d0920fe41f821ca2b314d42bd869b1ef542b625d84bf13293c0e09890f29577042434d91ee907f456404747dda6e63aa23cdc7dd0f3642b45fe883f020e045c5c78bfb272a26ea41fc5350af604a423293a30b2620fc4228abb17761acc5c790b5067a252c7818bfa95770ea455d50ad873a0e5c1d290ad0d662984083811723862eb49cd8c2ea387045c08386b30af614d48e1923d097e4e7291ec5350b26222441e87050c3a4e5a8e1cbb3067a470a8f9c4bf111142b61d28397073a2f245db8bcf0af614d43588705111212fc4d44abb95762f623cdc7dd0f362ff4527818513752aee29a83b724a230123cdc39d0f362aec8f986b30a6a15ec1d28397247a29b452a90ad148d48f61d28123030a4ec28f9c5350af60e745df84bb271a164c41f8845247a1a5436f83a523e51e6e1ce879b1577299c5e48123175a2aec34a919b187248341cb8be495772eb41ce8bc902462aec43a87d7072e3d645f2479b8f361a549d6853527564ecc0918942a767466c9d8c397133a27749d7d20d13614eae2bd84bf0b2620ec80e818523364eaa9d6c69524794eae1cb8a47219e29b291ec5350af60e748cd8bcf0d620e5c5db8705111212fc9d6479b8a6a0e7423293af271a29849d586b30dbe21fc420879b247a12fc25884ad020e0e749c6853513a649044ce89cd0a7e048c0a3840900ce112c112919b13ba48341cb89b0a7570e749d553af8a6a15ec1ce8a61020e13b430e8877271a1b7c8ed86b3074a2f3a9d6c39d13514eae51c93a9830a26a29d3c901003d1f763ee8bfd274b4e8455c515d889e4574226537997de1acc9bc8b8ea74712fc4dd53a182fe26ea9cfc33d171d4e5625f9082a30b1acc8c2538f840a483e02b80909ef712ec1f68f7b0b25471e25384ab081213528a5c96900de2be23eed38b0fba0e7c8a58ac7159a15ec1c98aab0e0a483c35885351111452e85f839f229630e461786b10a620e4c5d68be50d36055c382872f111a223c3f3861d108a47bc4a58309234d452e85f839f0af614d40bf8393238e041c4ce89b113ba274c35887050d36452c39751c78a6a15ec096814f0a9a26c44ee89c30d6242b638284bb11111f763ee8ac7154214d43598a99067a) (q (ReplayFast.packedGroup 6 0x3f9c530548d80a648828c3c14f230e052a82dc24b20b5522e38391270e854d169a29307830605e44a44a9581f6042a372c6e5152a264c0bf8b8c927328bc49c818914594776a41915da2ba13526e2c9af23ba266a4f2c93113ca4c1c5264dafa91637146d782fd1c29371618982fb1b89522e7178dd906023bfaa44cd55084e3c92a43c01b002202e2a42c5e522a1520e2a5854709a9520622f84aaa8ff262c1618b56a8fb005400c80daa8f7300c61b874b187951b6a368c050e8e2ff2a36c7490e9a30e294bd29700f54b8e971819a8357406c0d585dd089d51ae10e821500ae0742474c8e922ea2d02a33c033203151960538236a3a30e948e8543595c618445cc53838a8604649c153c782ae04940b74b95897e13045ca53b78b8617cc2148616a4e7171c42c913f87de3c463ff87b49de317543d487ff278e06720b0c09d011a007c74f816126c5387e70f8e131dfa0c1c7784e1f9c3e38b417a8f109c3f0bcc17d8e1e91b7236c3a283e10a9e44fc8cd8d610e461be437b86bd2356519c314826905b20e84a3290e4a27f153c351913f24e6053c9db9016a27f236c38e874528f251b42d985bb0cbe197431f8643227e0f842a79435248e4344045946aa86b052c0a981150a3614840959434a8e705fc4d4513f8e3a45b41f086a728ce142428c851f21ea05a489f546f82fe25eaa33c54f0c5e0b4c108916128cd51b63a288db0e3a51e41f090d128de1af4284862104d2474ca35c2d907360e84a39946b28d951cea398b38a8db2aaca368a8aa8d705fc4d8946b12f5302625c8c08a8f3057c6325477915a2494a25c17f11a54c2ea25930aa8df236c38e8f5728ca4c462c69310a8cb347c46948db8e8a0f842a787290e4a4c6c2b685670aea1c1c385816b022a044480b946505a20b54057909528ce441c0948f7702a6014c561922121e61af49d3946f1eae236c473890728eb0ce40d882e31cb551be47b8f56a8cb1d141f087290d4e1c942ba816b022a4c2c98d8375202e044438587070a9e4344a32946f073a04a41d08f7702a6027402982d90422142435e93a728ea241c7ab54759eae239c743c8f704420e1c1718e86a8df1d141f0946707360b4ca37947397ca2c145d69471179151bea37946d02fe26744d4896928e30e1c17181951c1951b6a368a7aa8df2aac0bf89b0a8d751ac53d817f12d151aea36817f133a51ac4d4546d95322a84a35c195070e0ce470b54658e8a1c942ba816b21a2519459c946992f605fc5455467a12a0f12a32c54f02523ddc0a98053013a23847f34cd1a8863342246c817203a123236fc53b06b21b7a3acc7592485518e0ac914d02e951862a3859ea8bf128c253841101ad463e2a786f8a273013413b81b69063287c8c747a58e0e1d4c3914561878e20c451d455d8c9a08e22adc6b70e962222246c48f091a141489c40df81be1cbc447889310561e942ae816e81bf15842ad80df02dd4f1e08483f0a587109c1f7426184c22c5a6e5d42d17f9369e6e38dcb062a369a84ac54f025a440c81086bf20fe425480b821125860cd28f4c64f04751b0e29691e889d314b427442e78d860b9a605c53518154d062979340a6a315349a8533f82c24cfa800c64f278d355e194829b06e6355c800823e883714e420d51158b1244522acc4b70ab144662579118a39714c48e544318a5e10c2404c4af101130262608c08a8bb025401046f58c3e1bd2a2dc5410eba1aa484a513b8a2244eaa2cc9bb0e962772a2ac15f0e1a146428f86bd0d7215dc98c8f5d08ba5152a2bd443237551567ab8726a8a7045c27d5451840e0b72a27c6bd0df9513600e801102394ec607f93b0a89700442df5449a2d608727a8c5dd1ea1511e0df821aa88b187c37e4afba01a4f34393496b92d601bc57d544389be137417654419f0a19faa1fcf750532508a9c6c45b271950de2969436a87b32dc2bb543b802e006c1f380d709494d8629a936096e72dcc516833d146950e601c94088fdb136c3f654378d2a47a2a1acf7f0aed50b6a168beea86733741248c9ea8633cec74c82471da94c160969304a85f16c42de86aca85b13044dd542b89ba1ab2a14c45b094d4e4e34d9184977b15345de53618af24e4a274c57909d106f60de9360a183162486043fb87f613e2a13c1bf042947be23e84770945033606691eea4fb49f41f754258ffe2132a11c45b0986460284fc5bf08a6427aa10c221050935766ae8e3503b239ba36dc6db09d9426e28d812b2135507e2078528a72f15ec9cb541d822e052a8b1c51322c5506e7d580ab04753d7e01285cf03391c867c493ed1ebe1c8227ac03f09e941be07f906e9f5b15547d6894aa8331fcc3de403d807a0692521cf5d0e4d29065218a40a82f077c95a49ff93e6030c4ff5415807a4e528c6c6b12319504e02e81ce8a070d44281541180a6007a9fcc281045d4f66012819ca6fb11ec8bd487390e64df44b453799eaa118a9b6c05d01ad3e762578f9c9f3f3e7c4a1534f82be400a281c6110a050fd61fa9260a25b13fc8965347980e184457f51f9898a4d1c87851c5898a16628e0c5490b31454e3f987b09ab71a6c2814a2b94aa297c25b894290630d0c1a6835914551006232936d23f215242cc883124c2045c84583e50bca10040a6816b269e05741fc91009063356c8a9883117f5454e418936d23f2) (ReplayFast.packedGroup 6 0x23ba5dfcba1169f43443a28fdd17622efc448881d238212b40948f770176056447b8b99080e123c3358b4f16912efe35893350e661c143358b85075a2d225ddd1c102523ddc2678bb7a29e52420b0c053005e05825bdc1291eee032c8a792850b1a4cdc53081150222007c98c88fb11da4cf44754aa182b24d04083816a94730d64789437f82ca15da1bec37d06fd26a6314950a8ce71af435c8f5a8c9319cc8b7456382be401498d43698c922f241b48563177519261b48bbb0c922dea3c7c369177619263c7864914711e3e1b4890121a24a147ee8745179e2f343c78aa102b204a47bb89a9077a2d3e06780c91fce05aa4d4c1291eee05641b48bbb069a0eb48429003169e041c08a8111013a2f1c9d394d929f6453c43a8555178a407493c478f86d2503c5dd4649830626a22bfc64908c5158e0c489a886d326a407b8aa106d205dc51c44578a961bf207bc369147203dc9d48bc88267152c87940f786d228e44808761074a2f345e791f5072e2edc3828457178602dc81d8b1d177e298405a80b113520e84099806f169e3ddc15a8221017603dc448950d0ac61cd207bd03b177e1e3c3e680f7050a12dc2b1c66923f22f1222bc3a5179e0e5c5db87050ec22f348fa83a1169e158c2cd934b13521d145e2845709661cb22b1c9a914c22efc2b185151f2d158e0838369147201bc25e83a5179e160c3b08bcd0a7647d448083971eee2edc1d08705169e44645e280cb01a24dec5e383ed26823ef440f8825203a203499a842d0da61b64283841a86d32404a898bc306d22f24a88902915410da6a8b8bc72a262f0c4d48369177e05fc55083a514c22f3c083951522210da6a8b951328e62a841cb83a5074229845a78bb7179e1c140948f7701762f0c4d484bf0b1e15fc5e3857d09ae240484390450196029c5e284d10d06115c3358ea524023c041b48562a08b044408a854d1fce41148a7808109a242daa8bd513178626a408b8a61154205fca8855139352544c550933702fe2f22a89c901074a40a45e78bc92a2654563a388db1799544e05b8b1d072e2edc5bd838707422d3c11089a9056a04a47bb94651cee0f7c74d5511979243443b0874508022f32a87c74521a1543633587050e69542e2a58450aa13126c34155078a5210dc0a955058e8e2c12961c5c72585525e2fa863b04fe525a435cfc31ea63ed42d2886a8a4b147428885250a2e47ac10884370c5d540e7498e6704fa3642a80d5011bca079c6ae5501832607cc6ae4d9d836e29e430a4d9b9b3a33fc2138d9a9d3b3a742138d28a9ff109c71854fd9e7e3a6c13f8e6ca9f70d3435887490d364f5a8a7c12b229d0e467e58645072208f2a7cc4dd05dd53de2be93d6a9eb23342008908a19718c4108814a9f473e8c86554f3825205d2a78c55902dd53be16088aca9db100460154eb90e62c9457b82bf137553a623987070aed539e20089b4815302a406d4efb8b163beaa72c159119a3dfaa71c12b110d4d1e9a38c1ea6f34de42bb40a5814a53860ac80d8a9bf131c06c54dd8ba64f62a6dc12d02520eea84dc12721354e469c88acca9b31ac44a554d78cd62cc2a6ac1712769534e0af837b1f553fae317862d0d7e3faa3cad4d3104e1e5473b54d39bfe38a41238deea9a31504a5a4c6598ca4212a67c34500da051aa66cf131c5e075c73653e5828e4f460838a6082c7058c0ba46d5a7a21b6436a8f34a7a33d0436b8f3683c707bc0f18de29c1739940eb8e249b4f1c1c9e848799b4e21e49f24315862a382aa65c2ff1c3d3bae77582f9061e3832775ce1706063baaa64c0ff1e9e0e4c177443187da10c2a63c5090bb24352a62c0230b8a109c27383f1284a1862a61c025255e41ac7a654c1a98238dc2e68e30a98317542e78f42a97f09e4337512f82524cca396c66b018244bc3964c6582be1d74386931b1ac21a8c7a78c64a97b08ec1c0548b85a20f8203ec2e300fa433a249c88d111e22543f387db0ff20daca458322892314142484415825a4c14681807f05de16d426e86910a5215dc2498414a97712b42ce548b84e20f7209bc1370b7d42860ac858721421d4c28685130a2a522c7bb50d7a2064084096854f0d761c1c3a890d722da41fc1da86a30d4e405c2fd85bf066a08243e054b9891a20eaa58c70d02be52c2a5bc15920c952d639186f70df217f487254b38eba3bfc71782f51e253df609580811ef9436e0a290daa963419498d47118e22433aa57cf3d1c5e52b61258e9a8fb30e1c3ec539b8bae1bda845c2c70fa61dbc951423b84760e5411e47378532480c24d859524421a0c2678737012d415682a886a89fb4e6c27e908b08fe14fc8a854ab853a180481254a988ce108c1f754a78a92167aa52c2410ccd528e2428c2ca8f747b43184c2d97ea309c3a58c2ca8db16cc31752bfa8da51ea77ed2bf0339384e2fa81d525012fb65f689b89b87004c00680908603384c1808efd062a0bec6e14e13a946384c71683051c19384e17e83171c25528e6d28da905fe36b277ec3011b7e0c0c6eb430186320c4c1808efca943004c006808c9b9b5284014802d1b9952866d4802b1c45527e2e9831900520672971c02725c601da3e3c09b065e03143c487c6a93b17240ce549b83ae0672a4cc7bd0f92525e0db8005045552562a69045003e020422554938a8a3e5aa48c0cb291f))))) (q (q (q (ReplayFast.packedGroup 6 0x51a5d4d0d126892e9e35b812507061c1417190b2974b2cec3a48b3c97472cec59c874716791dc63b8929a9743517c06e4b9f96ae2d943a6874b16d645bc5b6443988f610e25cbc5770e0e3e325cac5db22a12e4e36b842903f6186a5c8c29325650d8618d83609717050c0118078970717cc5c14b898bde185c4258fc304fe21625c3c5f303ce2e0e30b8a791f691d9601d9063226d063e0c7809b008a1d925c0c8350cdd2dde1b282f096e3079c5b84b759f86214c3c092af0c320d1c03c4b718be6109c2e6929310b1184e4298612805700ac8214b4f83b617cc0269294969b10ec4c8808e9697081c84e4b478b0e162c3b14b45852e3ea25a1d0d109a92d0642688531de21dfc03c49a18be636724cfc0331bcd265e01a9192932b18649028078860b509430d410d8cce1c2c7aa40fb89ce00ac07d868b060a04324c8d36507fd2606148936c91f7152c89e48f98a961afc8cb43f18baa0fc4479d195033523be354937691db00bc04748eb8306124451748e9a21a14a237fc6bf0a9e41fc37f86f89033049435b94f08e67101c25b848e8ab719ac889449191f212364ce8491091a0e945d9449183122e3a246c48d09222e3a280d4b925dd124640c8491097214045308117073a0e5c1d088e90ab61ccc5cb8b750a5a15e48ec48e98e8e236c5d8473387422394398c1291eee3df4910455b8abe1c145a18b710d6e1222275c70523b1122625c866b0e5a1ccc2aa8488892314044ca848d132612443a388db133d124624684eb11d615e4296881913260e741cb898f13221adc3829397111212b424844eb94c2044408a81291eee22848ba8980891b2064280874b091a12b425884b9170e23ac2968579092322844758a610222045408381291eee02ec8ba8981132e19ac2ad83eb09d6207c40b901d0e621ccc2af8490891b1d2c40c8a61022204540948f770176062447592ef1076123433588e9130123ae530811713a523a63a592ef107640741d983ad11d245d486788ea903323945d0455b8222045405894948a03239428089990ab62e941d28b4e8ab723942808a611332130408b8b9f0af214cc0c48b89073a0e5c5bb8b810d6e1c14444874711b62e8a280ca61022204540948f7701761404477874b1706156c40c88ed22ea2d1240cc3a111b62d2a2adc50111de156c3a284b5080e298408381291eee02ec33588f3091e1c0440c861d21861b0a477c50117262684477836f11b647445da48f38ab6140425a840714c2041c0948f7701761d2c5c1866b091e206440e861d11221b0c39a86950d5e1adc4798b91073a2df2479c745231d156e2808b9314c2045c0948f7701762eac3a58b831716236c5d44501972612d45308117022204540948f770176156c28092ef0aaa154c5d588f324ee45d440e8b47112249e22adcb9314c2044408a81291eee02ec41d8817203a49dc2af8b410ab649e45d3455b82523ddc530811502222e4c5a080bb1076205c93b85530abe12d42998b49076645d4474855b11f52d0605d883b102e49dc2af84b5203a14cc5ca8b41074223b48ba4b418aa6157c5a28b4d073a222435b8b40972b49e45d94b93874a2a865508b8e970f12e44ca4b838e8e14d425a8b7f24ee205c40e883b1122164c2aa933496ff14d4358855f0aa622225a7c189171123e61b78bac91cb0dbc0948f77229e032c47288f5291d23965c981291eee032c8a788e50e961d1c53088f911b623b47f348f991f23f9a472c12911ca41048a781291eee032c47b8fe691cb04a47bb80cb229e2dec5bf8b83169e2e4c39581291eee03545bd88e5210a0ef25bfcb4f17261cac0948f770196453c06a88e5077a23b47f3908491cb04a47bb80cb229e239447c948e91cb23945c98b7f266a224c42081291eee032c8a792ef11e6523a5bfc397172604a47bb80cb229e1c145ca48e582523ddc065914f11ca2284a4748e582523ddc065914f01aa03d45bf88e5291d2dfe2608bc3169e2e1c5ba854d16fd2f0e1cb81291eee032c8a78b9591d6523a5c3c4c1095a2e4c0948f770176433c44887cd16fe14442a68b95016e43c45c38b1096ff2e4c5a7872b02523ddc065914f0b1a1b2ca474b4f969e04a47bb80cb229e0dbc5bf88f5177d2dfe5a78b7f02523ddc065914f1f422e0e5e18fe6969f2dfc5c9836f0a9e2e0c5a74bc3831222825c1c74b0e922eba5a7c54f16fe0dbc5c18b4f175d2e0e5bf83a917260dbc5e18705132206245c14bc3972615342a1851116fe0ea40948f7701aa0dbc05d93351122224c3e688411786266c4c889d313024bbc25690ad132e02dc87889710cd20acca104bc396fe0dbc0c48bac970f19a4a104b7f87520e745c981291eee032c8a7836f11da2e344c98b7f1fce1c148108b910e8e4cd444988411786150c2a68b8b170e13049774bc3873a04a47bb80cb229e23b45dfcfe71f412e9e0c489a097272e4c1b788fb11ea22841d2818911d92e4e0948bb71eed2d3e0c4899e954306244ce48ef83122e4a1b7c36f250a2eca1b7d1c111de0dbc5508b7b098a2d3c5cf4b7b82b2400a550c36f11de1524094938511e62eea1b7c8ef238204a41b78ba691df04a47bb85491fba23bc7be9285269623c491081291eee03240678fe7216923c67bb858d002e006c36583b301b523be7ee8bb123822efc2628b7b111a18745dd88f11542) (ReplayFast.packedGroup 6 0x15b42b385288a6714cc8744b318c6e173c32a8fcf25192c76322928e963736246b781ef19fd2c561489024961b1afc363876293c30c3ca6e498d81e210a403d402b8b8a109c01548e584b2267a3ccc47b1321142e2858397073a0e841d288e5131a2d941b48b5116da27843cc498d91ca142c1d08b1316ce26340c28b0c96271d74354926f07ca345ca6848e58a160e5c1ce83a1074a2d941b4898b16a22d8c4728b6b11ce06145898a2691cb15e42968b6d0e0a1adc4f090cf1112061444784b9144e21145b0939311c92c4e8178a609513099c7f14a0b820e50da285d4930a151e665bd8a0b144d142e28583a116b9142e1d083a516da2c4c29784d7073a0e842c187990e8a0da44c586b70ec22dac99b8a270b3a048c0378347095a2a245af84c516c2142c36993d108352a2603793d1028d1e661ce8369162614bc54483a1219e223c3cc898b1fba4cdc5b58a27024601bc1a393e4962748e41d08b62961b2dec5144a89872e0e845a841478a5e051c9a04a219a5a286e0748cfa941f02749ea922093e7283c4f9806f15a9283e03680711441283670a83071de510ae369842a94171d645a449e18e8e2db2424c18d0bea21224bccd0b03be378a439c8731b8e05146804873828204fc69d480b81763dda3efc213235e08723acc6b70fbe433a2acc48d14151056448881d1f390dbe20a85590eb2202c7ee87530b0e21cc2a481290d962cf459d875f164a124419b81291eee02ec5bd85490b3212b41b78417091e2cdc5dd94d9098a21d45988817203a101c88d901290e71d7c40d480b8ab2202c5928f970a2a2ed42ce84c51f2e145492184f714c23ddc1d084ff2441202e4bd84f7030628623acc4151639160635487228ab3156499b8b2512f605f45454559882a4d14592897b0ebe437c295850d0b3a3f741b785870b02286c4f08a0d17861acc3ac84c52962285c50780bf0ab11c863838720882b105459e9285076e0e7c78044159016105450c8fdd10e605dc0bc8b250ebe0e4c589897c901315f4404487387662a2a20ac3b315163f7499b841506de105c86e8631159e2c940968549029e054c4bc811500ae069416f88731cae380c0eb8ec092f30dbc20b812d0a92053c9648152882b0e9c2a4812d02a601fc0a78111022a06ec1d991c1266e1cac2c3935f082a1b244bc88e11efd25e603f8111022a47047ee90d1266e2c942c3858f11161c6c38c8a8902fa25e2544c587111615c4262847b016203645cb92f1055e4b7c10585eb11c24502445c57708e644da20ac12d029e04440a9888b0829202e4058b1b15122c9499b8a18951328641e382db0d622c342478549025a47041b78417162a25ec1a682bb151213145969385218a2cda544c72b29ae1a0c762480b9512202c9834a8990162c943af8fdd07262cec9218b130d62123c53e8a8915020d4ca6c90ab1f892c4e358859d24863f741b785830b1e123c090817708022c4c08389711746274a589c48f02d6478c2ba815b0e461c947ea847d1b5e2c4a5d1c69b06a6106a405c80b073a2c923efc7df1657048c171903e964f1a6c359833d23952c861f690508f1f022c7b646cf85320b6a1b7cb270d9e0dbc81d9337164a25ec0be934b238212b4942848f15162cf45968b1516620ea489783ad0f1e02ec58686b729ae4d524bcc48f12f210044be436f8d9e4cdc3678b1b250a0dba58dcfdd16750dbe5928b2720761b3c58d858f091e2cb45918b37167a100499e8a8b111e21141b7834d29b12c6e593903b0d9e163c2478b2d08022dec5454977a0d64a32367c6cf10372c9450c880b830625ea367d4930d9d1d662c7848f142a1d842008a1a8d9f284c4bb87611652123c0bb8a83074a0e741cb8b2b16362c84091920d1621123e5d1848f0e8a166c593448f891e2e8c3a290d10b3a286486f851512f62cc42628bb50b0305dc545448f8b02123c5d4458197461d14a5d448f92f605dc5d18745248601bc2038581199e14dc3668759091e206c405842f0d9e2a2c59b8ba509ae2c94415839d02460da2247c40715161d145d190df0a2a333c36687591eee02ec24790ad161a0e846ce50ad8906535c59e4d9d974a2c925d4cba91431333e6678b3a903302fc40c45598ab24f1a5d4d50f17451e8e3d1900a8eb32e8c5d48b2507461c1c667874521be1d648cd85130b3a1c947d4863f0bbe456c26291550d012ea65d187450e0e161c5d490df21420564286857708e616725d4cba30e8a2ea2667d0ff174520c6818883087b30f6475f4bcf851651925d1cba3179e2ce466788db1b3a2c92831c44509a9411680b83349bc306c419c8de11cb60bec72e50438256054a814c39b0f552f3e5e78b3897472e8c667cb39199e2c941d294689927324c5454ccf9672162c3a2874d16761aec8b7902915160edc1d88ccf231e061c50c4ccf96462c74470874d16761d140c88b1505c60cdc66781591f0a3d5c0c385fb0a122862814c181167140167e7819a9a8b009c9614cf99a8a34941408cf89f7b078c68d4f01a68a2c92778ce531afa09f473b480987da2022728ce491ca60d9c7284ea589be13642b793769bcf0aa49694d9d8e962cf25e7ca19030a25ea5e6d44d14c12f1e8428a6107892f160e592d30d8a3ea25e1ca0d024a27825dac15928c62ece01b816a97570fb46ac4797a48a0e3c39441478f2e)) (q (ReplayFast.packedGroup 6 0x43a43d687e303ae136426f83cb02820d74630813b236d05061e58140a1d3075c26c90e909b217542e78c9d0f3a3292874d49b033200b464e879d2162326286ec4df05d9430e01784db09be0274a0850b3a16231fc1268c6aa16309541248ca4a15b14349ce50ab83b2416e2fa92a320a350643374789a5461eec3c480c4a07f17bc01281f30852487c7a650318b5616b433f4eeb8982301a70fc4d90aed375e00b801b01ad36b629790b090f315340458fd2893b162428b849d0aed0c9643c8dad064a36a41878dd6862b0c547758e1e862b532c18a502f8bb21ab26d6c879064a0c1c1858daca05317d4a6142298c7608a280ac30d1b6508a613f8228a02712f460d4ff78d7e1aec1e1437986f60de25bfc20516fd3f3e3b186ed0e4d3f164ea82bb16c93e7621088f09ef719c48b74d5f8ea616725bbc4271abd0e3648688e7057622b21afc35f071a0c6c5bb48fd813a126c02e88fc9e03170c2f7886d2262185a3e3c2810f8d2e8e013927291e300b45d145d1855a23c207dc5d101f52e9e19b8ba6837b01fc0de43f1805a0fc277dc5cd29513b1618192bc9d831aeca634eb38b9e416a451c57b1145333e2ea8cce923b091c48e49e183de2782202c2a3080936161f48d849cf748640464e5784ca3f8a70ac26b248902b605693fe9bcb02b48f44dc7a1d6023236dc5310db5362e29893929b0b50ec0464ccf805a0fca647c99d02fe061454c8491146131a6852873296930e8c5a44061a39a0744030903098bb1804104902925ad1c5635e86010a110b9e38a82e6974b050c03c4ba38baa482c0cd4b7f80ae2e425a8c03b0f3a11fc917919285570aac94849d18b9e3d3248ec27301364b52478c73b2a11236646c88f11c02078471a48f183b6075476f48d99cde39540f68de4896312c44e648d3a482299a460c5cf2519053620f8b06810f1534043814c916b0a9480a414182820d72458c2c71fee06d2454c5af21ed22862a79160829331a4485408d82924c940464149974a05223f6c5131f51023604689070fda234a44ec8b5113922260c188be8d97512c4564149920e02360a4892b11b2347c04646878b7a16c4356919a89133a4473d824f1be1023646c8017011a234c7cb85151745023646988a12626023220fd5051611023646c839d11e20d9400e85bd05e20f94988808d07c21c6483e841e811b0d9446c85bb209a0f941ce81490b1a23c436585b10b6e12243168017002202344f184d3003a16f4178891d0d0e0f7c9978dc713a1122646c839d11e216ec2db867d06ca00742de82f1123a0f9400d8bcd20fa4c4438c848907c246fc16a850b0d0e238444482210cd63aca244d32f1249107e9888701083e0e7448e850b0d0e371c444874709111a1e47f89290d0e22a2444c8b1030a2302244c6b111122dfc2bc848913a523c646c801b002e14545a848a1914223660a4890d191e23c462e88ad0306236446888b9199e15346c248f1991e24340a48d8b11e215346c28d9c9b8f12e44564d8b921a333c6ce4d858036005c2c681291eee1b2c1dc80da9aeb437c38c9310991f323c1f29261121a2364478892499ef24ac3a68924991f248448988d9121a323c605891d19ee1d342bc84b50b2620ec80e933d1aea4c4c4964d75921a367467bc8d91249323e0a4892a91e3061c45f48d9921a23c46478149115a060c45f854911b1323e48688d318bb05f445648f1921a4c4c94288bf02f2234a46cc12911e122d646c88b497873a6c76b82471e792d4e99c900d26552cf60c2890a91b301bc03688d8941b152c8cb48fd8556036a07bc39d01ed228e2968f7a8d0f24742dd801b0b6e005c28583a1018219ac34380db03a2228a459c39d0eb223fa0a4c01d1fba052400888b31786138408e8fdd1b8e242c5308d1f11a122ce456814907ca004400e926f023a230c0bf8a611165230e0c288ac914736146c5831d1ae9228609488fc829323247ee88a31186283459e8365003a16f418d82f116a605245b188fd11420b8c18a4b539fba153c8b09476862b387c5a983151dd52d4e70f830b1dd5283659e8365003a16f418d82f10a9e16ec2db85b10dda1ba41f088db26162d4c8b088a105c62834a594b5386364b5c0a4936f19b2334c18e8c8e967b0d9400e85bd06360bc42a78fa102962d8c59e86ed11b636bc4504b3d86ca00742de831b05e20c04450c8f5114205fc46348c39192230c293875d0a11230e464932711460d9418d88fd078a232447e854f02a6228c2d8875d07c20b44169899f11c2347c1b2801d0b7a0c6c17888c328e2231a47ec01b002e2d42464cdc71219228e2a78fdd1b8e228c48588a511fa2cf40bf88cc9147153c7ee8365123a16ec26d83e7003616dc00b88a306d23bec9868b3d0736036411f868716a6134c4648925096a12e44e14b53811618a499448c999ee3174650828116a5228e7ee83651146385447f48a386ca004400e801b002e3854451817f119204a45a84e158b7a00742db8017025a1afc1cd81cd26b9380e0be88a89b8f35bc7ee89249b3b06044694d6f831222b267fc1292661333e09a801b002e0ecc06d8f7697870f94937891e97770f941f484808fdb1c343f64ba982be0efa27cc54309f11fb62c681650fd92e962c3931897473ddc1d0922096c7083ca334b519eee0e8406d4b3d8d7e163409a936e9677) (q (ReplayFast.packedGroup 6 0x2174429927f0c2d0506a128616804732642b7856d09ba137c0a8838105da0c6c1948393190e008c6488c97079207740a08c6b23a63294129814316c6430c6518c4f0be609dc4584143828231ac01c80231922325c1e484d909be30fc1ae811d18c2050c1848a2c86bb146c286815282a3137426f82ef02a2325464c814118d6146428d8039132a325c19a82f306ba080c80c415189ba137c1778c95193221c426e84df05de325464b8995187e05046358039004632440fa8151203221420a8cc99004632444ca8c3f028231ac1ae8203190e0c74077815086bb30fc0a08c6b19460d745cc84d90a2e1434227845108f601024cac023192232640a08c6b23a63294129803916c6430c6518c4f10e2325c1e481f7132a080464385f304ee0c7445849958046324465181f7028231ac9ca8ae490e30bcc64b48519946019c0a08c6b0a2e143480d8c9d089e109c56f415185e6263a011c14118d609940a08c6b02a20e3c4288c3f028231ac0a8900d18c2008c0e981ff041a321c64b8ca3009217cc4388c9d084e2e943bc8fc303720c6c18e83d1192921c60a0879318d50546428814118d614642868ca902a221c40e981ff041a321c64b8ca30df6171436b93b9194617cc61f80490a2e143464e844f004e109c30c884b10a63f0c3bf81b900f20cec5cd4871828200f46354151992e214461f8c610046050463584d90a3614340a1815110e2074c0ff820d190e328c02485f30b8a1b5ca628c9d1f0e105c4ca487190a230fc0a1814118d613647e88c9d09ce298a428c14118d6491c0a0826518d505060a08c968fbf17cc89c43cd8b92076c1e642cd859a061c03d43cd8be6185a1b1c279282d0d7e2fd887086bb136487f42c5884e2e8a0a0c1930282321c86e8c9906be32441e4824f03d20f3430083630f5a1ea43f187d110a20b14137835d189e09ec653887104da2c945678c5d187e05143ef487189ba136c2eb919886bb180464c8c91079221c4812831b04120d740a28c3e90a332444288c4f01de430c61f485181ca03b461f8c9f0fe300bc02b820925b50d8e1af8c9103d2326412790dd032e06641b185cf19490f361af8c9103d2326412783c921ba064c65185c903321ea43e883cd04da2b3c166821d01d243a21e6c35f192207a486e8c99049e328c2e481990f521f441e483cd187e430c62780e905990d8e26c802d06c50f36651835f19223264127819309b2019c10e90f7084e0d8e3ce8c9c86bf43740a08c8709ba136c1e68ca70c0e2dfc61f802503de2d641e3835f0c7e16fc2e085d70bbe06746518ca90f5a1b5c3f1814506c50d7e5ac83c70282321c1e68ca716fe30fc0f780251bbe326486e90b1032e1eb43f1835f040e2144975435f8282321c1e68ca716fe30fc01281ef16b2326485890dd032e1eb481587f10fc60f1c4ff84dd09be328c6558c9d1fe232a436b8ec506be32527f8c4d90a1a4eac01d847b1fa645da655c141190e0f346538b7f187e009486e81ef193242c40cb87af100632942138efb193e23f46278c3d808a038c9714bff81c601da585c5a50ca927fe0a08c87079a329c3038ddf0ada27fc578c72515a718fc34049ff879a329c6ef873b0d05214618d8bfe879b377c1e6911305b90f361ef8af10cd2377c0a08c870ad6145c28d850d19562c2c56983cd040e3f1c62e8c4f095630fc0a981ef028a27fa1e6c50d1956437c64c83cd15e205b486e8ca30b9207c42f786d90c2a21443f18ff0961730f40a08c87040e2c2a61ec6690ada14643a18cab0a1a328c37e86d918792fde13482da95e32fdc8899119187e07bc5849119187e07bc8898ddf0282321c5788ca325d60edc53d4af1a23230fc0f78af0a2332fdc8898b0b1bbe32640a08c870f564b143008ca303e22c241db83df079629ca585c6691bbe0504643856d0a321434655874322321eac3008ca30dfa07c436c8b0aa23319a42b685190e8630fc0f78b08a227050464382071946074c1028af18bde2bc25ffc14506b92fde8898b599bbe32640a08c870a36143416e83cb040a30fc0a98145149d2bc62e490dd09b230fc012949d0f6220e430a86170dae105c2138ca922f23272569cddf1932050464383cd17fe2d6430082070f5630fc0f78ad30cd62bc25acc7450a32143465186fd0db22fdc5ac4bff99320f343a2866921ba0504643856b0a2e146428684ab1f8e328c37e90df0b9207c436c85ef0c2a26f45ff8851030a1f8c1b151138cd243740a08c870ad6145c28c850d07be32ac88984ab1f8e328c37e85c903e21b642f78615160e213410287a927b230fa889c3df19560504643856f0a32146c286911302ea142c7e3866b19461bf436c8c2aa2271cac6ef93911525377e0a0828f190d1f7e61f8025192207a486e8193043a377c6528f5f04a21ebc3ef877f008601d26efc141190e180401290dd09b21e742eb8c9d0baa06743d687af0fc61dfc1b1807b0d9a377a3efc1e90326065c3d687a90fc61f441ae82c5063609bc3ef50ff882e109c2148c9d26fa327a87bc02521ba07a40cb87af0efe050464392a721d6329c1558c4ea1d70114072807695cb328c28c850d19521bec36b8ae48ab3061c0c0855914f905060a090dd860e32627f8ccab0a32143465186fd0db23fc44ad414182820c7464a84dd063643720a0c141193143a68618c4e8283) (ReplayFast.packedGroup 6 0xc8e36b8ece85870c8c43a42bb8586262415d82b712cd4ace20389cca55f0aec56c523d8d2a48f2954c3431f4a4fba953c753159941f629e83e5011a371c83e871f14892826037807114111e6601d8798934b17d4a5f407d8e0a01f24c7c98f134948ce4139232a52b170c966529383ce4eda3f6c7530fd9327e0128c9e8d271ae43494efb804e3bea760c7571d8104662a18118887300ec21c50bd853242f2086c0af02194a462a69506a1371aa4a6840df8b06037a5a0c02916812e260f38b888a43148484d528f8b125352845c277211549e63869478969f17245a7527785024b2a38bc0672a01158e38b8562a26717bc8995273890a49a6141905a931f0d0c1a6898ea4cb01bc6a547338cd61cca364c5890d92507a89ec3e707d244f25bccf0f1d120a046c343fb86962de208cc11907f5492604a8d54826f114c09b44158cd6105493c5241a4d22e9290cc36916ca06c45824233894a02320e3c235046616fc00f86c9038d2b5e094858d2322473490c801e85870b0c15d8ad6a45f186c902807a9b0319ac6c0521f815214a23f7c7ef06692a8e55183ed154948668ec94e2a41b1314878520b81aa50a23f2c5db0c5d0c8e3eb87e50645481e5e28e6ca3f3178422651f59f52197c853508d9afa423473b4a3788e615da517ca2f066e28da82cc67b011a41628f4c17f15311c3e387916c86470c8c138836aa3b315bc0ba51d187da2af28e6d19101a2007a8dfc50d21811cce0608732a36f03547ba51b383aa38928d7c2d10789467e35b9396a33b471c26851998ae21c8a634d50d0cd6030463451978bf61bf28bbcf0d04a2385a62ec12d0a9e440c35f90210eba142437c901718b945561109154a2cf1afc8c751559bfa3a6a491c923003d452ea648334999f17742f386fa9867333c619431786120c5c8ce513d8956023286bc0951a8d333e3a58bfa93fb09a416c49fb8756435a479c9fd13f520c61539024893b02b41bc433386620ccc41840a980be145c2bb849d01511a464798cce86ff163417682e928861a441bf513185da0c02702c033206937d601c901896df355471781f31e6d2da67ab872895cf3a2413e8d8693ef2b9c1a5833713ed2b9e573833b13f12d9e5b3874d0e962dba5b3cb690e922d9a236c4bb08d936c66d88ed504863a62244c4891c0a09246fa4e059c0a3892897c03922372c5c8058728a2330094889c0490be6481a87fcd2d0492348a87bcd6d1bfe09cc6f74db39b72090c6d94db18492093c1898db09e0b3a5c13d8d789d0b2c3c16545a18b42168c3374e05891209147004df59d22090c7664deb9d0a37ac9f88ed69bd73c141228e08904f0f9c1f484a301191e563ca88271bd609141298df49bd738141268dea904f1e54413825526e943a605090dd98964f2c3924dad8d4a16fa11dc0a1047529062be8dac947f290451f4dfd845a15743924db79b6e385c74482431d7d36de6db8e75049e37b26dbc249048a37f2352c7090d4a1c8a6dad0dd1b6a36da86ed3bf1b6b36d418482f71d6d36d66dc82f31b692d6613b8e4a95c32d645704c5d98ba0cd2858c033162d40ae05092f095c32b846fe47a38a861e8a11bd0ad1f2d02ae11b9465015605d23d1c7930f453d8e019820103491e8e3d1907c9d8f18fc7b14b59a64237b41238e1a9607080c7e04ae380660692570d31f1ce929d620f8ace88af1aec22b47ed8fda437a538c06f14e9281650f87aa93eb166c26744eb960a05fc53d441f85aa25a416a83df083e13ac4fa8a0502fe2c12502c2d5083e29ea4fac9f521a2277c3b0859b160e18cc3188a75012a0d4c5ac49f582ee434450244eb92c229c40bb817f13ea4344570441f87be107c86883df083e490c571839d05aa02dc0ac859b0ec205ac583810724ca03dc5028aff1606452c57c8123028d107e16a841f205625a220fc2d512d20e9416a84eb083e236c58344eb96f602dc1d2839705aa2bb458280f715fe2c0c5848ec70af614b42754ae385aa2b8a825c5b5209540ae5828ff1830a28127cac53523093c664b48ec7897e2bfa500c2690e5127f64fe83ed14011cfe2b8873f0955156e060855a8d1f0bac0c8868f231d3aee38387510e4932ae924814a95d313142ce46599002196255bcae915c127964f28cab1d7606140bb8ab69d7727940c18caa84730e8c1cc82389c0f3b1c78c8ebb05ea381a78cc30f05f237ea763cec71bfa0c0c75a4ec58a323e148474ddfa2d61bda655c9e51956061c0bc8956995726e40bd894e99530a94029849b194f029c06d4ca58936133a651c0750f664ad264fc5c903e63d3264ec5ab25c1326660783ed185d325e0c08abc992b162c2c486828d271a8c3494b6b96d62d92648c35d1d49100e2ed8f950a5218ac2a08402990f150429441738a52016e02d817298d73d5c3914b6b96ae1d345b54c618a96112a627c24701ca09cc48e91b3059130fe8cf8598974b09b43ca848e97473c6477c4b9b864a3efc18a4adf95be346a5acc06f1a812bae00a800f029e459c0a54ae995d20b8c5754adf95be399a572c27d050239aa56fc1f31bc528b626f94f893ff4c3c0464995854251920dac279036922c613d82c888a309e422847df83c21f7a438c32910a121762f785c503ee1b5c30a48518c0e0aa40e8445183ba0c740dac5f503690f260fb82c682a309d495441439006)))) (q (q (ReplayFast.packedGroup 6 0x8a41fe45f9a8c23fdc88a43fd8b36437c2a3893e8453074c868815f21be16741d885150a7a15141d4816b22f60e5c99983ad013a00dc8a180b904823554792836519e233d4267950901a2125c79f83791d36261476b82651c5e17540cd87a70f623d4c41c82291cda51440e88f370bda522430b43fb87fa01841d4806107fa0e5c0af83ad0bf223cc1fd81292006153c7d0878f022a22121fdc3fb0f2d23ce3cb83fb09223c4c19b834d17951e5e1cb8bfc8bf30b745258ed687f73c4c517834107f501462fc8051036d0ff603083fd0f2e23cc4f28ed71496074c030898704623a6c13789e9090609045248d99055a0a9c79f8e6d0c7617d4a4c87f31349292676b8a4b14924d644dc4a4981da03945244a4b93aa502c5fe48f3872a0ff23cbc98707fa0b444f2898704623a6c4f484830482057c14a8297051e366479f91c71cda01343e389e9200605ac071811527c23554040888487fb0ff43cb8ed71f8a2ff23cbc3fd05ba27940af900311e636649bf88851a061e5a442c9911e4a326460d479791e636646eb83fd13ca27a41e18713158e1e5c2a88ff722da463c44286751ead23ce1fe82dd13ca292c4ab88f31fee14247898211220626e44d383370dc9292e07580e314933cbc6aa808b09a90ff68ea83e1130e4ecc20f83fd1b320e4c968826529990ff61fe84d51e5e03ac4ea43fd87262d947be83fc930f33c467a914487fb0b644c381c9083e0ff473681b1153d28e612080b893af00bc9d6473f8e7e1d0a4c3c9a712ce072487746c984820b7a326d4891e6d01860308cf102b21b2486f859d21a2145429e854502d605d48bd8037013a3c948a19345194a02e46aa80d5251e3cfc12090a10c9a3a6c4eb83bd0636261476b82dd04ca09a40e98e2f1e7a173c8148e6d065251447898eff1e6e0bd4a448b98930b03bc13a898713a60fb44c249d7873a142c9d992d129f9193632690608d9327a403089d714922ff460d89d514960ecc7e28ed705ba1b2479784bd181e23e46818a388d93275c5fe8a4913aa292c1d98fc51dae0b7426a86c911f228e65338a39186d292e5fe83bd01aa4594511c18314cd1b264eb8a49077a04d426a8cf122ca453c2a680cb2406340c36482dd204a288c9ac8b549493275c5fe83b706d23c4c19b8bac944b1c1c9474a23a2ca53f483085bb177d27a62688f2f183627542598c2693af0e944eb80f717ca30e45128a6693af275c1ce8fb71142421c2488f1307c23bfc17a82f91c5e3d04105941493cf1e6c61b49d798364eec61b49b7927a292403889f88187030c4f3807113bd260e4c2807312bd253e05e89f2818701b453840c18182260c05e80c3136d03064a78ab301822a424a8ca23155d24fe921917b1e4a434449f8951030627a24e0c073138125064a0807114a523ce4eb8721880227221fec0bd16c90186030872111e63f74030872111e60ff4511893f82f224fa511ca2302ee539c4de43fda486166c1fe8f25157e47445624a3f95462a9a4a8d35513a60fb44a84a29a9da2fca511ca4b0802294249fc17d128a100449f48f3958e299c0bc8bfc8e43296c7ee8a5b0e4201844798ab70736288c0bb859b21be14f48bd8a2927663c4c0a2912b1aa928a631880951e6e52249a384011389288e2cd90df0a7a45ec7928a3f144628a49d986311e6e4d1c2008a6507da295a514d15506dd288e511840114512ade2cd90df0a7a45ec7928f1313d205146aa8095276644aa479c3c511e6166c78993d3028a0b4c92448f38b36437c29e917b1e4a468428a851319e233d478993d3051e0b4ca3d8e6d11e6079479b4a5b80c24752512c759175923fe61d8be717961d645d7472191fe1e949e085df073e0e8c2cd87610e421fb479b915b2766481c9a3863308022c1c0f28f1291ff01848cd93c10bbe23fc52d916f22b6466c1cf81911dfe23fc1d193b3240e2adc6e291d702ee06c45124a5b873e4d7c52d8c1d15e22f0247fd19b073e27b454f8af115921a8c47f4af1868e3c4a030d0d100c10716081857680c32fc403083c119e233d4578854f077e04b498686bf22ce41fc29486a30d4e47ac7ab90e50e4a401c0ae8fb1260a0cd431781c5086e3f9c7c04bf1a50a01845f8854f22de1aec3838cf119ea1c94391926b0d46456c82c94db266214a43028f5a97e30184578cac70aa21e5e2008bf080c301845789337263231741f083c505a60a3c34787971dfe533455b4af1a6ca4d72554c02f226d23fe54b8aa9153e0bac82f4061a66e33c438383a3073e4d749b286bb1d8245bc86a86a30a9e4c9c0c88f891e263bfc0308e6d063a23fc7bd8af0a6cb4cdc60d935f880230da9aed337158d4c661f082d126320f128d7d1af07c12fc64e4817d17e127ae26a8f2e93d327a44f583ed13cd4d564a9818313d14d167d784cf1e5d40f6136931d2003400481e532f9e2638bca6681ef16fe3552994cd9924063cfa558c5c313412abe5578ab0a64b090498d8f3d21d252b2990c2411ede1c9c9e58794a63f00bc41f531987be425237fc7150dfd4c3e23e8d04a61738a417a8ef8a60f1c649954aef85722c124b2caef12ca01cc4d94aef80de01b457752e197ea19ac5ab52cb9e9e414a7d1cfa30a054b2633584b301824d52961c3df1d7d4af66968ecd08463b2a69cc6691a71262631d80490bea09fc0db94190cd9) (ReplayFast.packedGroup 6 0x1ec441c92a48107011c0308ed7010610d45b18f370b4707dc78944359e7a3b5c2c784351e5e00bca048e9b178618e42d1841710763cdc2e183fd1e320804736483b9e5e083c78c45a38b1e1e3c21aced7005e502474d8bc309aa105c22284351e6e366404d80e90b45020e76b8e2f01060a960f48f12844f00bc96d40839e7a3b5c7178251008e0184113883b1e5e020c59684bf12f5020e79e8e2f1dae094411384171e5e22c479292670b1e3c6404588d301063cdc13682a51b3203b494184b11cda3dcc303829f03a2192c43783ab26390a9676b82511e5e22c479292671e6e03d44df8f3f054a22d49e4839713d3061c4dd49bf84a23c02458c46711e120ee20b82510b9e10ec2228f251e6e066c3d8877510722c2c30b4227844e1e3e797865b8f1e17c625f8eea8357196c3d84047808e17c40d5479783a606922f8cd551e7a395c79b826500724e1c05c8e9b013a36647f98e6d04fa2dc42edc7931e4906ae02380391aaa018476b81ab03a607e480c8f36835706ac2d2c241059a2f0a29fc241208d0b3698d90e883573b5c6aa8f3d0b1e06ac2d28f2f01e60b3422680410a7e3f4c258c4b11395169679e8f370b863b5c6aa84d5082e10d46cc80e52506313c7368e9b0142097c5688f3f254a2c3c22744359e7a3cdc2e18ed70072027405c825f1d3618e41fe8e6d11fa3cfc95285ef04ea1344425848317010ff613885f30c2e20e4a4c41ab9dae355479e81ab1e5e03cc1668f2f0b1e3c644e58629133a276c789834d0f350b367f083fd1e4a119c4df41ab9dae00e46aa858f08723c9401384d5082e06ac6cc90eb0ef23d4c48e82cc8357163c6aa84d5088610d420b84391e4a009c01c92031e7e169473682030355169602483630f761dfc03c818500ed0b36a048e9a808f355479e80611c5e011c76b82cd004a09440f588c10f5e1dfc20b85cf0b4a3cbc07985db00f51696012825103d623043d7877f082e43ac6cc858f24062cc479f42cd9aaa018402380611c5e3b5c0f58f3d04a223043d7877f0f521f442d282cc8bb7061c50845a5844e0182227c0e511610b3676b8f2f07fa03cc16640479c5e355479e8cf119ea011c120824b1d36028422781d90bb5113e79e8e2f008e092c74d80a10482498c79f85cf1aaa163c22784170b4a3cbc9c380370076376479285f11e6e4a944268b410f5201147af8d991b5e0a2c85145f1a70e02849318f3f086a134424185f11bca1d9c16d84ab072e4dfa2f8c63704de0a2c1438d99215639b22d2c41704963a6c050824124c63cfc0128cf119ea12b42d28d99008a039c03b87791f864a8c2edce6d050e3daa2d2c0a124c641b4145864f2302283a227c58f13d6113c792803b270d113e1fe8f3d08ce301a023ce2f0b9e3554012858f0b4a3cbc02588c1008e1ebc3d884390efe20e479b844f082e4a9479f92031b3201145ff444f9e5e089e2c784d4809738bc2a38d54808f3c9479785cf1aaa163c0cd87af0f621dfc41c84d5082e011c0598037159e37640258f37254a3cfc9018c3d1b31012e1038e6d1e2601245c540479e4a3cbc2c78d550b9e066c3d8883909aa105c1f892ef107614b4268840919de33cc1138f37089e15342ed92e3008e012c41485f10c2d176e0718d99013a06240c280b9083e293a113c19b0f5e1dfc01285db25c6011402482268bb7176c7368fc701c636622edc049030a01e22d2ce2f1aaa16947928547007612b42e78d55004a23043d787b10efe1dd441c879713d2176c2f28f371e822e4c78949e9807635548a89033082e14fc03b8043008a01246cc8e6d1f8e0a447e992208f2f12fc9c387970cad16967178d550846119c2a388f08b474a1c79f899f05921f4c3e7884f1ea608ac2d185a50c2d267e13982711b3239b410082aa930f09043c949858bc6099c4cf49518482491a49fd20316fe366473688f383b6227643587a70335097612e91451f6608b49a98fde910b090458b484388420fba3cbc6391d351e3e9cc89ca8bf317848a843fd8852108c79b8b951e490fee33386451bd5089e6cc8fc71cd9030620b8211040a3cdc1e68e6c80c30fec03080c1044d08c66788cf504522f0a113ccf119ea45141fe878f0b364c6c76b90d1012a355411381eb03be07e47178e6d1e6e178c84e4227a1a202546aa934526363b5c1188e9b0482057c1b2889d0e1a358495c868d1c2a3d6c2fc85ed044e1e9a3c7c3fd046209bc1b282691d3609048688f3d10861f147e6859b048202546aa82651c5e23042a3c1ef1e250ff66788cf5228a43440af836519e233d412083fd1dae151c74d931b200e166c04a93451aaa1c344ff8d610cc6414c34685bf0bda089c3d38e151c5e07ac2fcce2f03365214792422799e233d42418f53106a089c6cc91271eca3cfa15bc3c7056e51fa2a3c26326350ff686882dd0ec2166c20f80950c6209945b7422981423daa060c3fb00c203041ca83fd0452166c44240c181820f841fd859b01823b5c03083fb0bf20ff49a2838d04521e3c2a386bf0df21bf431085d902be33c467a93fd08be3d5a2fcd34500c20fec1148cf10f2e0f0c2fc878f94522ae2060c06107f608a43c7879701821e5c03083fb0f1e08a4442d0d12486437c8bd854712a23c923cbc06107fa0fea326c20b041a19323c7ccf119ea0b548a240c1a80203740608d9887fb)) (q (ReplayFast.packedGroup 6 0x19fa0d5ced71e6e07b479782510b9e011c2328f3f259a44cc2f7885b082e10847e6884f1e4a274430a8f1300521b5427a8dd880973cf476b80511e5e011c71782510b9e11940d58e6d03aa0cec79f84051b32012c74d863904e2195c42b885b1ea63f3496a800313a1012e0258c9a880b03b413b92810592409c93f433b83aa09442e792cd04f2215c42d8fc31f9a4a6c00089d083570184300820903550c8631c8fbb123906ae79e8ed700a238bc128883102873cbc0238d9901da02dc4bd40519e7a3b5c71782510b9e0184023846508f63c9401680511e6e07b40d589d080a338bc0168f3d1dae09442e7860f0fe239b40ea89d111e21a443d387b10a5e3f0c3ba92cd1e7e014419d8e9a80a312b40338cef19e602846548d9904ee013489c8051036617dc217880710520c842028efe80c3050c8e9806088b311f402341439e7a01846aa8ed7028609045e1845f1e5e116492e8c4904de39b48238f3710b229e494944599e7e1e4c22c445f9aaa011c232847b1e4a116479f925d189209bc73682c5208e3cda22ccf250b9a35540238465208e3cdc0fc83fba9123514a1292a48287355476b81431e5e03cc025897a82873cf40308d551dae011c232847b1e4a173402590471e6e07e4a4481431a890cee31c85cd021b46c43d84099840637d2030cd55008e018476b8e2f03d60094232847d08fe3cbc79280f30baa108c47883ef048237ac402878121d601dc6cc8049163a39b2030c04708ca3b5c79e8e2f0b9e09446aa802503d627443d88775259a3cfc3d487d100c23cbc0798657059218e41378e9b016e4972030c04708ca3b5c79e8e2f0b9e09446aa802503d627443d88775259a3cfc3d38f53009601846cc891d1d36020e151925c80c338bc76b82511aaa07ac56788fd0425012e05b804780c2011c025809901062614717408399ea33c404c8269009600bc05c810d1e6e028c04e815d270e3a6c0418f2f0676196c64e9125172d0cee2e48f2f1b323cfc25384850c760a047b3886510c6213c7fa832f067606540758998867717bc82d86171cda105c1028dc2821b175c0864083813209a4025802f017202746cc80a3270e3a6c2c78cf119ea418c41d808309aa134479b85c1082e471c5bf8b831cd902668e9809884bb3b5c74d8deb2531026602580991e5e3b5c017825d20e602e46f5809d1b3203b44bd425d809602647978e2f1dae00bc1208263015e3a6c12e8f3703da172432d841706763c941f2879d08b20fec736445983da09c41f843fb80ae3dfc9bd816a87e317242f983cd109621347e187a9036e00047a6433b9dae00b447884bf26b2284212ec2631d360904152865b082e499c7928f19041209741388e6c84bb424447887a9097e4ac2115d0910f4e3f0c7a99497065e39b46cc8209158502667178ed7005e19442c784ad20c63cdc0f6833b20e602e474d8deb0132027412e8d991e7e09cc8ad84d51a2e105c115433b8b1e418c79b81ed095a194412082631d36097479f920309aa366420b843b04e6026c115cf2521220fc447887a70af24bbc7a9883d0456204431e846a84bb418c79b85c903da097420b843b254a3c9442687a92121097613a90631e6e07b4266899709063c947b391532121012e8e9804a810f121482d408384d2043405c404b810e012c797808304d233c467a94870cb6113401d85e116a244dc20590e4810f012c7978d55010609a46788cf50bae067c086900702d2376409f858f0cb602e4469803b0a9a49b4225404b9aaa38bc012808304d2163c6788cf5009613542688c9d082e102412e8e9b06763cdc2e48087240618fc8ad8d990bbe1c8c383867f05262e1c73640879aaa009420b840919ea33c412e833b1e6e09a404385df1a2e3d043918f250ae2471c04e80b9006e3764015d49f232a00aa043c40904d233c467a810d0cce02e48039481001600dc01d815901ae278c043893305a6279219dc26919e233d42eb915b033e3cfc803948102d23f1c6ec8e6d29fa04fc02492b50f6601e2041d1d30105030601385c721d6481495240839aaa33c467a808301821e3c22683e500761e742f08b51081610347bf90071b59030676b8e2f0bae1e3c06084170bae3cbc07981eb1e32188c19d915b01660fec79283e520661a947ad43fb99e233d49718043008a22b47bf8d9921ca449a19dcf2f03d603cc78c8629082e175c3078f3f104e12c44e5897b13b646042bd82630ae2117c74d8627250e47d439186a5000a277434a89d325c64632041cd551dae38bc0f5858f01063cdc26a84170676327c1208deb20e6191401b8dd9293e1fec7a0433b8b9207ac01287af0f621dfc41c90eb254a4ca2041ce2f1dae175c04180c184820fea041c4391e4a17542c784d5082e12b40f580250ca24a341f888f10f4e1ebc2bc92ef1f863d4c3bf883d21d620446cc846b2406116479f815106c63a6c736829d25f5011e030804701063d1c79e8e2f01820cec2c78e2f10763cbc01793871d36092c2e7863924ce3c9401684670cb6105c32c83ee9077418c19dcf3703e23c4a060cf3d0b1e20ec797886f1e6e1e3c78c883b1e5e00bc9c38e9b0496173c10280c101163c4c736884b109a17cc7e187a913a206644698001067606e2437c2111e3120ee01793871d36092c2e790631e6e135420b843b1e4a24fc0cd8f3f086b) (q (ReplayFast.packedGroup 6 0x2dc16c40618096011c79f8061010626146aa82291e6e098473681e70bde3554232847f1e4a52242e381411a8909860258061010607fc70a422980960184544808380c2011c71780831e6e08a4736847d08fe08c47978f251006108442983cc84631724232847d08fe3cbc792802d108508a679f80831e6e17bc71785c900c2012c023846504523a6c23e847f1e5e3c94016842107de1ff4401883510a649dc30b8d9903562dba114c23100c1020e717808300c23cfc025804708ca175c1308e6d045253f423e847f1e5e3c941908d550a4a084487882d9299a0a546cc848516010c862ea802d03b20124211913f25350a96386815f20c909862eb8f3f08ca33c467a8fc7040e18045a58d99082e508c04682611d360a0404d847d08fe3cbc7928485005a17541f787fd0f060a946aa852525ae468c0968fea854b011407380c484c31f8430082070bae19147e48287256e4bac7ab82e68463012c14392fa84530974030408380c209a4025406180963cf403082410106050c74d824b26e5050e12082cc810701841208f3f1e7a012c02384651aaa08a40a18e9b0072395c79b85c304621e5c04142319cae3cdc7e8847b03fe3cbc73684291711050e6aa8f3d0c6e012c02384651fb639b41188f370b86079c0418cf119ea050a118cfe3009508a61148e2e828711ec0a18f2f24e63662114d32500c1050e1458228810735541fd8f2480c33cfc79e86370096011c23280611e6e17bc94a885710b63d4c41a8fd70286020c6aa823104c23a6ca7e832f0cde36642418053052a4882130c20b11ca09642f385e91e823c943bb803d1bb108c6019820b19e233d47ed80571d360cbc6cc8b1505224eb404892c5025a153450f408382863cfc0238465252a216c7eb884f10ae3f0c0258cf119ea351479282311cda079c949885925463cbc13794fd1b3211bc12c80828463012c0ff82651fa1050e79f804708ca4a5442d8fcd10ae3d4c7e1804b1c5e327c6aa81431d360cbc6cc81ab1cda076ca4b41ab85220814029922128462b0a0a1c04708ca4a5442d8fcd1c5e327c6aa884f10ae3f0c0a18e6d03b60f344e892a30336105c0148d991e4a02846ec805307ca3f9c8a341439c5e327c6aa804b040a0a1c3e0808784b64022030c0611cae012a030cf3d1e7e012c02380611aaa084471785cf08ca021c74d81430b9e2b0c20b84411e4a4b34016880107dd050e6cc832f1f724b32043c21119e233d412d80a1159e3dac14394cc80c338bc2e78f3f0096011c0308e9b010e39b4a7e804903b217d44bb81b6810f11947e38d99065e1f243ba8eb280c3173c0258cf119ea096c0308e6d03b24a343d38fc3256a4a8c1378d991bca020e1bc946480c3012c12d82070a8e2b3a025c0831e5e06ac79b8143010e012c03080471dae119423f8e151e4a074c10085c7084239b421285f31d36185c4cf81b5909621347e187ff036e00041f741ab8356050e04380831e5e012c0238e2f036a3cdc0a182411bd6312464d847f25f639b46cc8f2504de10845a741439c5e3b5c0da8f3703da020c797804b008e11940a141b59c5e012c0238cf119ea08c402380610096021c1308e9b1dae06d473681d50bf611946788cf508fe00bc792819b11e21e9c20b886b27da36647ff9143055a0a7e2a78ec727921aec70e41b58bf608240da4261809609760238cf119ea08aa043c04b00c2011c0438241216233c467a82319bd608ae23b83791895021e0418f2f1dae3cfc0258061008e021c0d58f3704563a6c31d847f1c2a3c940e982010842171c1fe8e6c8457021c025806100660982043c0831e5e012c76b804708ca38bc0438f3703da050e23f8f9d1e49021e71780831e5e3b5c79f80871b3203b40a18e131cd9050e0418f2f1dae38bc0438d9901da3cfc030860125ae08243d58143054a09720a1c04b074e312a043ced71e7e012c030804708ca021c73681d508fe050c7928e9b11e2105c115414385424bea043c083104e012c0308cf119ea082496b86010bae00bc04e8ac3026210dc7f5408388b2012a027c2092955012e0278f2f1e7a0cec79b85c31dae012c030804708ca021c0a18e6d03c217cc041840508be36648088e9a82873cf476b82010556181c6cc87ab053e3a6c5e18320810f0cec0278f2f1dae3cf479b804b00c23cfc31b814304822f0c7b18e6d03c209e40438d99054208c20a1cf3d1e7e18dc027833b1e5e3b5c79b80610096011c2328143252a215c3ba88350faa106473681e104f2269489984b7059110660298f3f006611941008091082e10ba027c33b009601840238f3d1e6e119423d804f0832020e1208083178510662e18ed708ca106473681e10be6117c74d842584be020a20cc2010c0e06d615487aa809f3c9479e8f371dae33bc6798f3f099a39b42d2827903c206342f7863707c6170c8999295084a106442b885b1f8620d42d4884f036a06dc33686b50e061854027918b266913360198f3d1dae015c1008091082e10bc235c241034910be2d191328677012c0d5cb6300c101460298090809738bc76b804b1e6e07b40288f3d1e5e09442e7804708ca06ac73685f30676101479f8d99085e3a6c22fc63904e246c4a4c442f816e326a0d5ce2f1dae012c0288f3d1e5e01841288057035610bc13680f512f510be303864b18920a7c98e81d10756) (ReplayFast.packedGroup 6 0x363c02680c70336274478d802924ce1692163c04f174a0b1c7948d9304f616a2163c5cf085e499c163827b1b22355c6c185db13a2066401483031ad208946cb45db8f621dd443642c7858e16a614d8b5f131612cc25e8b611ee62d72163c5cf1e4e363c13d82c71e1110be2d4842f0bb609ec6c884591b19176e14d85cf018e262c0cd80ed1b1910be2e7842f1e3516a610482318c020a6c3d5404f809e08c22a3c5710e4914960178546884b119c45889cb082e13048a190d1183508c6795859d1e1e0f84292404f805e2e94027823124ce16a42128f311cd20fc420b85468b5309e4732859d0b2203d44ea44258b9e499c06389d1000200a42d282a1084a2d7a2d2cf271cca373c4d082250da63cb2118c2311e523c7c734819b04f21ea43e880f5059108c611884411cc63c6c13c82a1084b16742d1404f904e2e94027859d084a16942ea819b08821ec47948f31107210849524425974a0284212802f00a6007c6ab9081044a1ca22d2cf1b07c23c1c292c3d713762fcc25f8bfc8883173c217c6370881101606d80831a96353c6a8840519f609ec076848505921f4c3e78fcd0f062744000800301891016041804701b6353c6a8842f1a362e94202829d1a96167410e85248b47262c25f8b648a4b3c644b48aef15b1116621088b0885f173c31b82790b45036e023810d01b50f362ea802d07de50941e640db808e10dc06d4231885e215c42d8fc31f9a066c4e88e630002038613c929a81b7011c04180db1c5608c46a8802f01c2365422c8f330a4a39ac3ef85f30f6a1ea42d2452580ae2d34790819b0f6220e423784170c36117e36c8f0e88b310e43f88f211cd6066c13b84538f521f4407482c881c3011c04180db1aa22e940178231091e33a471580e11cd6149420b844508763ccc79084590799036e0238083174a036c2479073005e342c1288d4e81b7011c041824108a638a468580db1ada09ec22f8e270b860b1c70b445f8fe2378c84583d71c2d036e22980831a1631dc63c804701b62e92229c241008e020c229845f0bb618f432c8d930b5239a232cc63d0b9e031c2d2464d84f209ec6b945a5833619342d2843b22f6490c26a45a59b1a16949408e628c9b346c6a68cfb14364a0a31ec5ef0bea399a2edcba50482117c2ed8d931e6209ec2e482c71e1917de0748968858f17bc36c83d70c2a2c3c16345db81420a6c2e780b30482031c0cd89d10052176c13d8cfb1b1a35a402b843b07ca4dec8bd45db95b2262c2d28a1b0876264441f45a581d2363222fc43908be16942ed8d931e3e17a6951906b0335176e2fa84390b9e031c0cd8d8d0b5303a494045a59cc635cc0cd827b0f521f441ed82c688bf10e43f88d4919f6066c13d87a90fa20b1c1eb8d3a88a7011c0418ba508be114c6738d4f01b70a8402980a101b63a7a229c047174a020c15084528b47031c4e880010f6e4a6a22cd21d0335114e5d2845f01c202cc050845908a6168c13c8ad9042e3a7c955805301b5168e7318d1b0876151e4c8914288b3173c31b80b3048210e422084588a4b014c237cb43011d038605080e1053a109402e80db81b6125c23744cd8e8618240e8446f82b20de481e445fa1863112063c637018d11666a48e631d3e111402982792286239ca4744538b9e18dc1208441818e066a21bc0b7091d0436120810c885f173c9664083808e020c08640c1884e0302212c29d26d9020e1208083008e03bc1ed89bb276625a220cc0f301ca363a202c82704bb180403042319e72094471542298bea414495a41a988a64f2a086c2cd1749020e6ff8ed116623b4a030d1ab2451012e7688f8b1da5011e0258061010604344c282670bc635547f18f37008e074c0f381a91cda002c5c840478096020c0868047130a3554232847f1cae38547928f3703fe19342e380271a8a39b478987fd1006201402485f316e90436030804b265e020c030804b008e08a46aa810d04ba3a6c5bf8e6d1c5e11dc13484051b32106479b85f304623c447da44198c7e175c2fd821105be149416c83a3094a19f2202ce2f08fe3c942ea802d04d233c467a829927921b3c16c839d02b2084453090651e6e0e5c11883a51006412c3d79259033a1c7472342299c5e020c02382291cda04347978049004a119423f8f250baa108c1f788050f0203c403b425d84ba020a114ce2f004a0184041863f0096011c149860715a619fc22d810d251607340e8820707563cdc789823110061ebca4e89e1061a0bd47a08dd9202e3bfa086c4590107018402580471e7a020c79b810d1c5e099411492471aa908a60868e2f04ca11941148e6d08321014797441982823a6c232847b1e4a0b1413e83fb1b311016949884d0ffe35142ed43fb853242f4a8483a505b508a614981ff05b104360a08e9b0c721194125810d1aaa2dfc73681db16fe39b42f981411d36092c31c85c30cae215c42d8fc31f9a213c4e881990c2a0004882833d1e2504362e18465021a327a041c0610096020c7368f3d1cae4cbc72b8e2f02823a6c12585cf0bf608a46cc886b0f4e23040cd8d551e4a084422087e48453395c717829904523cbc789833b1aaa08441fd433b804a4a343d7877f06750fee53a82dc86770124130c0f1253908a614c85fb19e233d424d90bd0d0205c47c24141851a192c043408380c2012c0238293040e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45941df4985930602cc05786312636494c394872523561ba4378856d0ace18bc86c85b7221a04c41df498385be00024bcc05d194d25de22d928a8ca738a46f786390ca524de89d89a891a71edc41f88b104fa4052436c0eb107d117e42f87d111e2109c6a2880310a6185c30d85ef08bd200669388011aa119562c689e483b719540ed8f0b03ae389a0d3c047091e0b3439481a711a61f4242dce2b04963a5a42cc9f3130624da42bc82910da215c79c8f311c523a546c9842703e60a0456a48578b9a173a414c85710b63d4c7e6882910b237bc74981f30335216642c8c9f1c560cbc6b648599e660cbc6c84829905235423bac05d24410c0e3fe83030eea3c7c7908b311a911dd63fe819b0baa1ec43ba886d0b9e3cc421388588b9f173c7b48e9691a7217c3db88d310b2109c6a748d396e2234c68547d18fa23c7a49fc93f1e3a10a46a4493f8842108c6a648e995ce3972381c7b710be23c441f88e90e05247636689a091e3170c2e48e2890bf217c79848e98f6e20fca8188b104fa172469380e708524462233c775107218542f9846724fd23966858d4f11a7092c69342f79182383417b8da891830bd41868dbe916b0ef402d816b0d7e4112458cdef1bc609f46b641db83b61952437ccc5013a068405c803714c11f063e08f2890871f5404e884290db353c6a8886d1a990c0e7148e2b1c4e342c1818e2283f721bc7138d0b03f6385a437c86f03de07c46a6486f9e1607cc69d48659e663a4c1408d9090c7038c075802083b707940ed8e168ffb1ff456f47b78f6e39a242fce2704963a4a3fec7fd03b6079c68548599e723cc47148e951a9e39a42e48b88909f15cc421cbb3017120fe6c9883b9ada092c6bc48318b9207cc9798c9e9053349c1978cfa9023349c6a8828119f5025e04b9220900309fc68d47fd9c4e35340ec8e668ff7136464347e58a9a279232ace671bc607c472e45cf8c6e195443685cf1c4d1f862c88b648fab1f547358e4b050235ca3eac7d515ca09fc6ca47d59d2e0a0c6bc47d19c46092c74747c19d22092c71247b79bc6092c72547b38e1246ac9764797a01a05aa3c9c5a924511c0e02689a08d230764696466d81e234b20fac0e71af90006000804707c207d47ee87030e5207d408687930f2e0aa413786a90bce1c94323856724a634142d49229211e19e42d480391fd202dc9d584d103a61b3433685090436152c0478faf00861a423cbc10d0e4a1c24323925322d6425c2d447938e061ca40fa810d0e4a191c2b8856724a6341433f85b70bf6181c30186050d0600e47f480b70cda142410d854b2906450c25241f587c21c0c39492530e4a1c240fa478f848e3a223c1c3e1257d1c0e392864726362e9415192408dab1b540ea81e11c4d1b566f181ed1ccd1b4e04589e485732d9c5ad42b78da60adca3f82b913751b4e4b492af15ed119e73284671cc51b3e1dc89e48d6b3a441388e648cdb1bdc33686fc8d233c9c7328f1b0b8e2682336c5e71d8919662c688e88caf44347bb464d95ea05fc539460d8c1a35e41388d728c1b09cc5ac45e999f609cc69344198832352c0768cfa8bb70854303946a87af4c7c10e4001808e00041eb90970e524c6c9298725021a0f8438586a70b52439435186a722d610940e181bf077916a6486892d0e962492292c03325ed0f5e023800107ae14922d2c131066914961f0845889cf00e405b81a488df14642b6874288b3494c95f4441a9de243221bcda7257d10d628884aa885f43442cd8094884b3d5c84786fd0a2218320fac5e703ea1ab2202c091012a153ca7143f193aa276c3a389dc87af490c8f14303884e3c02163cced19b6139c63342318c4218a45b484d5104d08967a9949683eb490c95f41e981de286a086c039272a1ca2063cf0504ea09cc6ca404f82ee2ae2000c04f1bfe00040638e5303ae3afa063c04f021a37fc00080c703bb3b3c0f88ebe821b013c696804f1bfe00040f78ebe81b73f9c8b9404f8002013c06d810d1bc6077470b410d809e036c00080c71c4e07dc70b40db800207a40ea8e5d000207a40f68f0b018f011c00081d304622e92041c0831a1607e4713408383da07ac6a6404f8002013c68581f51c2d013e00081eb03d234ea025c97903d6075468d4001808e04340008047010634b4247804f1d9a02dc7688ed30c6e37fc0638d7d24e6394c0258ecf24ce0824765846715fd012e7688ed30b9e17bc22c8ecb0096213442f92a51daa105ca42404b9da2173c423804a818f00bc2128ecb24ce149476784171e01013e04180011a5a00bc7688ed30c6e37fc063804f1afa036c767822500ae394c141905b07e2120c20b84ce844b173c5a6846f1d96105c21a819a81b710e43f88ecb0bd2394a063c5cf08ca11ec32b90051d95013e04180011a5a014c0178ed11bfe173c5a68ecb03361ec43ba804a8003000408680468003011c21b8000805303d47944001808e2e940a180db008e00047128e1707c20f5c07a89ba8003011c06d8405009e000479c8f2b1b2a03b42e789cb08ce3c849338f331e1e1b641eb89db14221bdc01482251ba9000602380db080a013c16380011e5239a46c985f501da4a02000c64d0c6e173c181842f24ce18f406389d1000203d416487d30f9e1dbc41a929b0cde12146b9442f8c6e110473192731b190c0e2e7864d1cca) (ReplayFast.packedGroup 6 0x11c03080b7091e239409884650002097416c81d3040e117c23d81fa84bb04c41478000834f3ec40b541318262018405b8001034e0b6412e838b008e02dc24782cd0f6e217c2f988f104321c0c39486a911b61b340e987250e16494c05a84650c2a21343d488470ca6110c32386bd141a450c8bc808f0fa2010c27f802d1342234ca4d4443887e450ca11948c887f1a9c73d84248717018405b8001034e0b6412e87290d521c9438585710ace15b43849253016218a437486f122f212042698303093205ca181ce7b22d5097603080b7059a011c247825d10be00040d382d90e4a15c42b3856d1a0a1ca492980b1016a0fc497e83030c8e16dc301860507160fec48e848109e245e421f821887171edc41f827d017a3a2432b85fc860702dc247885f05b202c405a87d504321c0c0b5948d00a61b64a11892b1fce450a12ec1a704ba17ec323425d8002011c92981a725fa018405b848f05b2084416683f1088623948d587250ace15b43848d050e5202c402d816b01e2265c12e84c30c460234872425d89e64f7a0d3c131008e069c46d800105a60e8442181e31265069e098800105a6011c929814d03b6011c929806107e204c400080b7059a123c14a82d3107e21b431393cf0f8104c60308001008e116405b82db08ce1c9438587290d4e1c24929848f0f6e09bc16f81d30d9a16a48b5885f11e226840268425053220fa030c00100c2099401c9487198a3dfc3cb872880c30c0c03082310606000412e81a702620b54392886f0ae24672098c30300020974268858909aa069c03082d9015e02cc251919d227a15ac0989483220e1afc78143038002097426884d50812069c03082d105260a448ce9353109d0976000804700c2069c18182310002011c03081a70716097416a8207040a24dc24782cd0ff909761c58001008e01840d3830305b202bc059825b0946097446d91a284bb000416c8241104e1ca439286a90d4e09742b89033094e11347d788571e350e2e4138001008e01840d3830302620b5410281fb808e123c92982cd07160fc2098c00105b202bc05981fb2346015c96280910a9a3f9c098814e89474b441ce898083f7011c929825d03f60532181c2d105260a1c148848f0f8220fc07589d509623dcc32d41a780c2011c0008459034e520c18182dd28a2081437b86fd23ba18241f285e524510c0e14982910a8e46720d3c061034e08c400082db04b6011c16e82070606116489d8205126e173c3ba85470945173e2548faf1d223cac1408d8e86072e7c118c6070c8d069e023845900c2000414982870522209c39487250d521a9c2b893ab2452129c30081bf130a3ebc79487c129823c6c2e78829005e483a030c1a70462000403082d50606210c02345a38b462d7a4c1ce0b1e11210e3948d0511b61aa40b5879389fe43e2323d2530e4a191c33f41a7846200043c98061834e0c0c0238001091e01840179487198a0b649c380b91efe08443db809d0146260c421948309a2467437e85890a321af435d94409087217c478913b0f6e074c36687c1094a3ebc4d08a0d1f221f52030d4870002069c16c83030432188403047fd89aa1f041c587b38cb62752381ce891e1a092c70b41a7800208c41688cc5290e011c16983030e521c9438588db0d523d5c9d590f9034e135430f91dc834f1c9438587291eae0b34023848f04de1b343e081a70f660a643fe8702834f0b34023848f0fa2069c472861f0846078c57c462781c623922fec6d91595110e47280e3107d0e2e3e080f111c90c0e000931b0e4a1c2c82685710ace15b4384872924a608c4023830309aa0fc442192fd07160b54247948710de1edc313883f10be09f474482190db2022c61b818514d50e2e26884d508120b644d280af0166110c8d5838b265a40b42fe891d2339210e2b88295052e4672181c00126361c94385904d0ae234149298231008e0fc418192fd1332269416a886f10861a0c33f86050949269616c899f83b6107a4ccc5712356266416a94870f66210a4ccc2d90c6240b48c087d5291a1e4e0f1841e8607000498d87250e164134118804705a2123c3e0829510d908c6000830305ba08c416d80af04b613540238459290618a498d92530e521c94682870b0dfa1af433f87928e071c0c3e049979cca3a4413f8f2a8463000418182db04b602cc05780470462116416e931b24a61ca43928d050e1616a42b685670ae21e4c341867f081e180c252891d0a9622d248ec659211122d6284914304311e4e0238459173e22d43ea4231923a000418182dd0c42494c392870b0cfe08c2181c0010606134448e804724a61ca439286a70ae20a543c9919c83c7078c7de8e5c83c7265c0ec81e31c2d265e68581d71a75247622c804686070004023846704de0c0c0e982cf290e123c3db8983132e217c22c88f11239265e02392530e4a1c2c384916b257d260e024804d11ca447c41f43038002011c2338303130626169298729257e152c35493ab227611224c1c00108ce0c0c023800124a61c9438592bf0ae2187c4c18299224a19f24c1c04724a64afc30f882700c1119e12d82cc860726144c18241008e4c6c92987290e4a1c2c95f94850d4e0c0c0ed8047257e1b3413784670f2719e43c944678cfa3ebc2f68e651e5253047938e9108ce18e4a4c430386060254561907f1323)) (q (ReplayFast.packedGroup 6 0x3c6a0fdc1fb0a1200048e986910096014c3fe41fb8a120f840fd466b83d225a230fc2330dd107ee28480010d221f840008e150002040c31f85fb0cfa41dc7ba85d711de1a44284804b20c608cc0fd86d48a130004400866b0a12267c00087d5100219ac28481db0c3d200600081030c7e175c76385fb20ee19f4a1f826922b51f5600087d502051f8670a825c8fab053499d8e1503b51e5e04a90f90a96016422446cf82ea2792362c159175108ce1f383e9046508ae04686e882070004081822b0d9e0e6436283a31f4d1b3e115800102061b1405382a1203e3e9c389916d08bd1b161158001020644f47d487b70d821b147ae879684571b3c115479798960f6e3228796845700040818645045616a495f884707b51e5e33385df1ac11cf600991ac884b125c05643db884a1bda115c00123a61b3c000822b04c6040a1ecc3db07b107ee0fd84bf0f2d08ae95f80010bae040c39e86210d221f5464685d70c8a199ca758cb304551f5695f80010206175c39e862105bd1f466758cdf294631623b4c0a1215d1cf6322866711e216a47ae46cf800246e4081450984ce491222fc7b7087f33dc4864303a3a60002081c00123a60c0c8b783030206000423e88271f52197433090a682070c0c28483a300020e94081809d26fe375c3db80b882070c0c08185090746117c24c898b03d2085424c81d3087d1426181846f0b16040c0008831013a1c1c7d485230a121974330906523de4934a7045098206117c10a83031f521b1422f800127da1cf404586cf0a122e7a39ec00106063ea429185270a26040c418846f0ed2134424b8a250e7a05a48be89e48ed33ea436293ed0d82148c289882708963d6c43645a381ea19b221fd26720c6168c3b443038606040c1f04303887e0c0a284c1030fa2117c109821520c6265c166c3db059910fe95f810308be000423e865d11e2209c8b582148607000422f8103257e20c404e83030cc6197c1098215105200bc83186290c42209c047854f10ad0c0e05c802f0425040e284800104d20b6c0818303013a21bc23b847d074a2e82181c509000210fc23e847f08be074c181443f8a120004134810308be074c439886d06071f843b4410388be142448e82d50002040c181886f109e11f4000891d0606188416a886f104e23c47ae430385aa0c0c23e886e86074bf404e82d5104e265c2c889d501e22004017948d2792014c05c942314c23f9c476410388be142448e82d500021f5497e8847020611f4469410388be142448e87d525fa040c3ea92fd000223c432e8303087e1bda181c7d506064bf23f0c7d50fc11da63ea8ddd1cca38947488f2b1b1e3c6c78485f50c764a8c026809b07c600b42ea87b51dfa3fd4419876905ea08bc34480f91dea0d9417741038002117c423913d05aa3274333909b11b643943ce80010c86117c16a87d50a12074c7528b650b2239947128f2b1b1e337c78d8f09228a15dc01685d502d2040c4608efc923b2fdc0004509852a1422477d45913a921ce8ce88ef11a5142643981ab0a1123be2b890748a13117c167887305a623c447789e5123a41fc28489910a32147ca2a9144923b0b4c1089103029626440b492ca91df117c43982d311dd23c6351909891df0eb41d989911eee056409788ef219121ce22f82d3257e0ee443948d38cce190c8ce48879376276c3a689d490e70b4c95f80011f52149c289870708de162c169888720ca05a44394887859e0b4c89b803710e7053c4f2486d8f3a11fc01d93690171213e10c913b23de523241fcc771966090c011445f907e117c1f048478bbe4e6a30fc84705b1117e000826905b220fc30f845f108f09bc28588db1265187e41f861f07c1210e90a8a6a8c3f000413481db0bae0b6441f884303c60a5489e88470cba187c42748579eae52d2427c8db0129211e1348cc511b643e2421c26905b24d9c23e8295130616444ea80eb1ae635b40eb8d8681b702c406d483f907e1a448b786c6907f19ac025882904ba000421b916f0ff920c624c82af173d20a602992d909322e7a3fec25d0096089c36a838b149653aca2c84bf0cca07ea1c5ce53071637fa3e8ce531cee09fc76946d59d9a46cc732425d8daa394c92a8ece809709740258e528f6f198c8fa4797a57e07ec25e8c0f0c3f187c374cf5722411b1e57b8b050e9a2c1a348caf7160a1d2c584466b8002194e13482de8c8f180492540c7818e42322f4c6010c121c5450683d68107020c6ff8d2d03e63b3a20cc5e91a5907d620c81f51a59189e10184450066483a311c6c71789183622191668bfb41fc38a81d08bcb262c4e6866b13b9173e6c982471af115ae13c903706c507a60f48a2083eb07d476641e983d2038c6be4305884e0c146a245478e0e4822279c0f11e5113c602a8886894709dc7fc87de89331834778446780664e5222fc3a30299116636c883088871ba437890ed08090e2e0eb81d51d7d0b362c880f51371097602586911bfd08c660f8c1b0e8e30820fdcc2117e61d2c60d41ab852e45ba098c4d3271a1352030c87323aa46f44a1400180c202dc00087291a0a1e5a000c061016e0b34000813103560a4c11841ab8262018405880b5000207ec8d181ab00ae44f406d41fb8262018400081fb008e02dc24788e508ca1ca4354828f05b2074c103845f227611eca85917883f7) (ReplayFast.packedGroup 6 0x6fc02d800103a6474c42385a30dee44ec10e86a30d520b543ce80611f0608cc0e7916f0952085c23282cd127e0aa46048c0e859b3c6c6a583051e4d0aa649f89c2842f3ebc6a58d8f1e56085607185e4839f18fc3038ad30ce219fa081c6010bae4b04975862f0016005c031839f28b6152c1668ec70cba197c43990b680c3018422b88fb1cf611e4045887280c344ec26a84d30cba11c425586070cfe01841cf8102837f016c1478217000206fc70a81cf07c21b1c041805b00024afc1e685e325ca0aa422f41bf80b608540df81cf00020f8495f858b0e0e00bc154913d08de3ea43db86c105af3d7489b4215839e000410a92bf110e07d423e84d10cf644f43db8872842b073c1d187d4839f016c10b821505ae015c87c907f0e2a073a1c5d07f21f10b7e70a808285af000410a821705273854041866a842b085c02d829322761bdc0008847040206fc1f082a9227a085403090e50d463d6c7ae86452902123c43987d1107e2aa2149c3e100b606fc000838b22de23bc20c81f4842f194c00085d700b618042d382d7052644f410b82df0cbe1ba2198c4b113a90b5e000865300b618042d385d70c5e085c154913d0e1e23bc20c81f51ee6015c01792d721f21f44198916705ae110ca758cb2883344f423e8873233a197c20c42178002194c02d86010b4e175c317839b0d42335496b80170cca318487282168ccb016c00086530736335400b847d05ae3312329c5a300b608241038001071644f425092bf110e188e0fa87b70c0711f443944a1a27a016c10482070002175c30086290e1e128447745a380b6081c1f044a183ea10de23e84d488333d5c8cc43cd8b16016c1d1870724ea0e2c23783b522de3ea436384370a26020c02b93e287170aa402d42d78cbe198c30086e90c8d0b36300862f0a96215a15bc6231f510a7e3038de70552413a139c46508fe0c147908d8d05023a3a138cd270486342a115cd9104e63a4a10ac8470e1d07ee5b581d1018e004c80f4103802e2142021d0f70c0e074c42885db0086015c9f6841725c61062045c63f0c0e40c482585be80c33d5c37b405b811601840008e1500b610dc363865304b9016e000808b1c2a01840fd8103042a016c12e82710f064ab415b8969160a394c6ff8ecd1d9e12fc26083cd1e3211fc765405b800207ec030808b042a1aec081863f0bf641dc2a5822b0d020a7c04e805b06be43ca14fd2fb1c2a1e0c24c947f071508ae000810303f617ec2eb863f0cf608aa138c00103f61c1c081863f0cf619dc0468c6a842f16043ce421584d206ac16b408b8002040c030808b04d20a5c16d4173861a3c22045c0010206022c2fd8602811720dc0fd87070b1600048e982710cca123c04592fb107e41940b98217053e05649e4417384e207ec2c587070002199424781030c7e01848e9808b25f620fc7aa9065106e1a04391829f094205cc9f6874100b605c43f290f282e7162c35d86f102e5022e00091d3042a040c156827103f6000433281030c7e0184330867b011a0ee44f286e927da221c04586d484e3000408181fb0e0e474c41b858b0da64bec1388217053e4f240ac90c3224d0a7e0fd870700c20004081863f0466126442742718002040c31f86d30d024bec03081fb0e0e474c41b858b1162128414f8b6b110e0b349e48159224e322c659827100450b3600092fb0b461ad214fc1fb0b16040c0008629042600bc8a1829f19660b3466e48b18002175c36992fb020618fc0308837046612643748b6a8da700048e986d3042921b613187688da7040c0fd867b000201848e9883720f2090413182ad03a60ee44368629110e1b4c0fa486d972a3ebc7328f1b1c4a363c44e8e90909f31ac5b5483783f60004081847d106e19d42684837800211f403081fb020618fc268920309aa19ec97d849916d6239c35d94830c5249ac8704831a4e2303c60d84af184d1ad635a8ecc9003056c2bb474f887e3d6a030c3e1100200044fe83e1000207ec1cc905d074a200408182d506061d3c0308219005e4f244148d850fc220c447495030db2256c03f80da905311f43f0c82922b501863a783e105aa00040fd81030e820e94400858b042217ec83c8ad327da3dd404e81a100b63df49e284ff00c11d3e00083e105aa07ec436830303a60e6482e81030e820e7c40083c70e561b3450688f1108e49bc8ad847d05d6213c10c93270fc244b46e688b511d222c4a8188c1293a1eb441b874e916b2d942c88eed1691213e0fd83a51002000408183e105aa211c8ad847d1b0a23c431f916a90634b3c4c547838f062b62414c5df233520061d181fa82030404174450996da2d943a58b5683f714241f081fa8ffb11f483146d5a44607d423e915a83f7040c00081fb0daa1424301863f11e21ff2301d1d30429142608180010c7e142414c867f0c063b1c36a81fb141a1f868e98219005e22d2284c1fb1002000408187e10c7e19fc16a8c9d0d061814284480180021f845fb47fd8b5245aa3f0c29702051e0e97d84988dab1b543c147d583d20fc236ad2bf03f6040c16a82d320623f9408181fb257e0b4c00082d50d0618fc33f8605193a14242db904b20621b54029809d005e4f2400f8a6101fe4dec356831523bd1b5608181fb257e0b4c0008ec70431142622d847d094907ee0fd850907c119f67938d4b084e))) (q (q (ReplayFast.packedGroup 6 0x1dd63ba89da8be317c443948a98a921f947f348878276074c036945c90e7404c607487181664fd2432c79b183518ce0368d4102ee18ca41fc13b0b3620fc4144837906e270a430ce61258a351a42bc123299d2146482923b17c11b063609002909f074c1a280730362025468c8ffb1bce4b4467c483f83a60d1403690d6906f20a49d9834500e6435a414c41f07c107be7308d2103de37a2413ce5f1e2a079c69f416180a63f9c0b04811a00208fa404c315210e0c92400c621289d1f9603f90428fc3130490d45e98a9617a23eac6bd0a96511237cc54f08ce1bdc37c8b6322c51f4694886308f8715ec2bc8c188deb197c7ad908f0de91eae3cd8abe8f0729745318a5500e218445d5443193a6276c4a1899d0d3610c23bac79b13951dae4f889d48e431c844ab474f82fe187a396cb2713a51c3e871903506011ba65d691e913391b0608b83f90d811ad617186b70d691b560bb8aaa8da705dc53544319396270c308807308611b1e97f89588d834d447bf42e9a10e43ec17446b5a3e20c9a350c45f1dfd1a4e73881e71e951a06454902e8cfb070493c46779086299a339c40b081e133a335cc15186a444461146658f362972329cdd71cf5191ea1a8bb08c3f187c5664623a31e19cc394461f8e8e2b2a303c0d30c0d119ea0a8467029518369618f128c1316dc2dd867f104d181e20881bc8c0712e45fa45fda3a604322fcc58d25a2476488345e98d7a43f22b0d0e91bd510c62be8430894707842514035806a2d3216bc56105ad176e26f88008b530c1c46040c183f203022d3c29d12f1168e14887748a4b0804292452f88fe17e2284c7090d2513360f3911289771af486c40a98a3a02a2250c0d5011a45d2238cbeb0e8e2fa2000c0011dad117e3a2800085bf12ec4d942bd857a0b7a22bc17d13a9110e0c08958835706ac16d44198a5e2022201c34b06aa25821ecc6bf025a0cd21e6c17715950e2e3588c6886e301647cc435f8e0a0dc219fc29505b50ca605c9137013a146c7bb43058cf248d2181c303002e23b2181c8ed0e7a002c029865685bf0cfc1ee42cd859a24f215cc2b9149d0b5e5b98a3a859b264c1a989bc85734fdc60142b78b5a48b2155ca7302ee27e2154c9bd13a61a6c4c942938306270a139c183146107d60fa8a6a84d705e40c1894c8463060c4ce41fb845607ec4f7422b82f208760be8942842f15f4a7d42098a762aea0fdc179030625620fac9ef080229720e7c7f92685073608394fa8347154c396414da2161662082c18302fa277a045c08b00da01c452b408b938a01cc4a2406192d6281a02dca0915f9011e3bf82608087011c000c05b00c2022c021800105222fda045c0430002018402d829113fa010c030805b052201740d1806105aa016c0218001052201743b581d10c1632748f7877480c3016c03080430556022c15b810507c24afc4eb90c3005e4aac0a6812d0c1a41fa0a6c9d70e2a504a082c05b00c2010c045805d25820f841558001056e3854041869080c3016c021808b00c205341f0805d257e1c1c08293c8837f003c01b9130829b0184045805b008601740d0814d257e1c1c082c3b70209053602d808b0086017418181a1073a4f72082c76b0999040e345911c80c724fc33e406180b6010c045810304020f8402e82090bfa1bdc000806122de16a4955802f013a4f2486183d7221a018c2a58a1e8207022c021830327ba016c0008329020645bc38383b70c7e1a4c6eb94488207022c021830327ba23e400083e111de10dc88183d91b962fbc9328a4e818f18fc3e1408b80860a9c02d40638b521a8c38e8f5b05ad010e02d804300c608140df89fd0001018e02d8043037e0004031808b0f56181c15b83e1039e0ae2045c063037e016c000808b227a0f8495f87070f6e3ea49f9860903f5022e021805b040208240318057037e000431f86070bb61a0464a867f073e1c1c93a83ab076e221c5b5887125f6022c063848f10c236dc6be8e770db202f41108aac818f00bc21f874f09ba3d5400f8f7f100204149f089e480c7016c0218057037e018c96292c10715018e02d804300ae06fc10485fd040217a41eb88f903a1018602b82090bfa1bdc100863f0c0e176c7ab88f90022023a021c1bf0002010c4fe8001037e0184021805b0c8e018c16f92d3029a0e7c363404380c206fc02d800103a6010c103826905b6031c89e860302060e7c7d486090d8207447ae8cc482074bec97e881110ca2de436c8273193a30dc1f892fd198a08c40e8839d097e2b2c05e8d8e818f09a416d863f0c0e1a0433f839f10521f844bb885080870184031804303d2221a031c1bf00024bec030913d018e4bf4311898a808706fc00092fb00c2016c31f86070d0219fc1cf870724ea21440218063198a11f44bb406384d60872021c85100c6002c31f86070cfe1d0464a86810bae4fb4101835f1eea47b4201866703ea09044c580432629022e1158ece80c306fc02d800100c2040c16e81cd1cf6142404581cfa5f6031a0e6c2b7178a1c1c31f86070d020ca40e688470d26005c7bd410380c206fc0008bf7020608cc030805b000207d4477916f0e0e18fc3038c6a82070184081800108fa47741f285e121361e72081c05b000218042eb8629094210dc31f861e80c306fc000806113fa000402d81bf00c2040c14940618d9a) (ReplayFast.packedGroup 6 0x1be47ba88e115162edc50c46f9891e2a0c46e8a13229e04a458891911b163f9c7db8b288d8f123c46f8a85142a453c09484912322362c7f38fb7165d1a4e7238a0b1b5d1a3e649836e8d030dbc2968579091e19dc54580f70d6e0e5c4bd87e1164519e634a88c10eba199488d88088cef51bc1b7c36f1671188e33c920c8c171d644ba45f999a21c1c90f44ef816a036a246cd3108f64ce2218d1ff20ae3e5220fc253048e3a4c74c86d71d110ccea5783331c8a09346fc43338492095475842d58fde340c19942d1896e2fba14fc389070a2b6a11fc12d270508560e193bc839709346b541c98ece1e520d3c0a71bca3e3c2bb4161a2ee3afa07ec795076a1d9a02dc05b12d9031e463801e81871afc09686ff208a459a003c161000e3f742c681cb0e8a107c16882d511b60e7405b8a6104ce20a47528a01016609a435486a7023a1c9427f944d0f2603f487281c90faa12ec26a85f10de219aa003c1cb02c21d8422f88db0e8a17e4218839b28b60e7c32980c7133a069c27f84ef01ae107c16a82670f2619dc35186a703de16cc3ea823f016e188c26a8b8510522c6c0618d2906ce001a061c94f0185069e0e58745083e05ac1348d04818f0584218839b073e194ca2d85f90396236c3b08745083e0b5424682670d461a9c0d384ff09de1e4c80b80d703de16cc3ea823f016e135414f85f10d0a2164340860b018e12a4708821510511a060b086bf03961d1419a85151052187c58d8e1105060a0472645f18be21eca14fc1610ec2072c3a286a70d4607bc3ea80b709aa16cc35f839f07361c942b685670ae202cc43887ef0b4a20a4288829f094a38447d78685042b085458d41a782c2072c3a285f9083e123435182d504ce1d8422f81a70b5119de0b086bf0736072c3a286f70e52432439191ab0cbe1c246ef92c7229510c620f82690bf210c2335cd5d0e2e209c0f28d1c88634f04218426784ce043232dc621288d18ce0c8909905d516a66de82f38b520c241798da48c4717c432d899a8c3f1af48cb443183961d148d741b193ea46820b0c1cb0e8a02dc2fc8161266e167486f92390b364f4c41484ad0a2a4ecc8bd82d10c3e10c41ce850b1eee0ba496881b106b628cc1a78b7c83630e7407b81b1109e396c5ed82e3173110c604a86310862276c319834f153510c604a863106b618cc218461f812a18c44a1878314d505860e5874529160582246c7290e46099c233c7091735058645881cb02c219dc30f83f1030a30da0b0c1cb1162477c2fc874501660f8441480b7015e0b545008467091a04a41ce8a6122ca2dec174811125a250bc34091cd02c21cc42688faf0e2e403c413448d839622c430f83f1091a05fc61b461f839622c48ef83f10bf21d1430f86770a76188c1ce8a611052041c0c28be5179247248d288568c47072c45891e10c3f072c45891df0bf21d1405983e1105202dc05782d506a2187c094839d14c245945bd82e904ca044496883150d0250bc7f391cd02c23df42688faf104d187e0e5874507c202bc05b88b125fa0fc42fc848d078a02f485f82690ca63414394872502d615c438486ad20623f9c7be84d50be22e846c445f983961d14991931a891b187c563441f83961d141f043458ada159c8f590e483df439491b41cb8ed6107c7ee848d03960e7456341cb883e1d741f082d11fba12345b281cb05aa20a43b58345074a2f1c13482650e521aa427f8793039248640f7434592ae27b454f806d068a06c4430448d8396107c3ae83e105aa0b444148fdd091a16341d2839d016e2f1c0ac8ea504d21ca439286a90e16513427f879326ee072407e8b690faa12ec32d84d50de21a4c6b2448d8ed61b1c0e5c41f0eba0f8416a82d110523f743b58665091a2d940e585f9072e3edc45080310d1e45940888491291a120c428947506d117e67ee88d1153e188c0d884671cda39846f48307152d072e38a81ca891b107c332854f0eba0f8416a82d11052230417486f90cd6142c094848d0bf2378407b466b8eba0f84460866505a221cc1e246658726317220fc76b0eea19943358837107e161c9e98f9723421d7c2cd82d5083e1434289851528f602540458d471ace07c41328d14907f20dc5648a69073a0e941cb88fe906f02bc99b80b3124e2b2432b839d016e29841d2850b179630740888c3b0d6e4b2491d8c288cd719943ba866b0b0e4f4c7cb91a1266e1d7c91c859b05aa107c28685130a2a51ec05b809522f61e0c41f835b01ee18ca335c3c710c919960578775106e02dc5308397016619ac332850b01ee24ac60f8be90d6e195c2bd84bf233e486c615852d2476044c6184665816e163c1e388b5030a199245ac58f078e1e6c07b810716f630645938b9c8cd720dc5308107074a02dc0578775116a24bc0c28a6f16f63f9c7be866a916b0e9405b858f078e1e6c61048378ed62b2c2c783c7016e1eaa17fc2ff1d691dd63ba876b12b203dc4ea93370ebe166c41b89428ed705b445888b51fba1d741f082d10ed623041e2909502fe47523b5c16d116222d43ae83e105a23f7446083c5212a1daa460c39318c922d645a88c102fe30dc99b86d29183276c45ac8b51182234c20080b702ee2972469c3c7266e2192460c8b5080202dc4e548b582fe1dd62c7877490cb02dc4324775878e02dc3ba48b18eaa0f84439c2692781)) (q (ReplayFast.packedGroup 6 0x4400d8678842f08cc05b8233000e243410b838d21a222221c6c687042e023411983f50c1212b473d80bb000e0e340ac816b020e17e49888701079e162426d83e70b2a2f3409485290d5e458c218917087eb056400e83f526ed085e11980070b0205640b581070d0e035c22081890922249c48f8929042e245a2c0d3110e021a1c1e780d71222243c48589090d6214d43e191f28883060c30542338022006c05c9311011a08cc6e384c50e361672119c9250d0e023400b801d13fe006c00892f100fa0f3c06b85bb07ce16dc22083a10cfe16048f7859304664c4438c85bd003a27fc1ce82f1002216c424881ad07be381a2c9d1e3066511063438017003a27fc00d801125e20f3c06b87630312240c2c983f500fa110447386c785b6470a347c08d0b7616dca1191b70cfd17e6046801107d2007426385f91ee11a1e383808d0b12136c1f4857726261a3c3438011002e123c0a494e48d1f035ca1787a48d0f035c34343cf8e8a0f3c48c89ff016e241c03e868f08be0e1c47b468f95d2023233cc00701710f3e23283cf0e8a023449289212802244c1f685b10b6e035c315892b0e8a0f94008801721a222b404788bf00de356436c8d3c879f1d1406b85bb0b62163c21f892b000e1d1c333925312590f2e1e583cf07aa3c321e5ced107963b0a33bc1851149035e06b88c88c17062445c45f9894218222c9c8a5167a22da255c2551c1108ce45f88c31249035e00380d707ca004400e801b002e49bc4ff92f1046612ac003948708fa02341f483e7289a29848f38d8489571d7400384ef0e523fa43ca4233800e521c11982d3095611f46c293130c1112ae3ae83e524de035c00e84aa84670f940039487003a1d7493780d705b208cc255cd0526ed08ce04683e708fa47bc14c823285db226c25588cc81af02342c483e909b64c5c06b85bd0b620bb482c916e85db16c417680b7002206b400b801d2056023403e80d707ea162498683e907ce0efc3ae88db0666156623e91e6891f123c44d84ab83122342247cd9d1c050bb606b83f505da006c00880b9000e02342c4930d13fe45bc1df447587a6117a1fac011003a12848b242ed8b7a02342c4930d003a0bb406b801b002202e495c801b002202e406b808d0cf6001c2c4930d077d035e00b808d07d20f9c00d847507ea33fc06b873b09550fd61fa847507ce153c046858909b6194c09485290dce12442de808d0b124c3400e82ed002216c405b81ad062911d61fa808d0b1200442dd84db07ce006c2db85b1091e156433f91ef08e915662dd808707ce02341fa848f002216dc2d8867f23de02dc03e82db035a236c199448f8ab2123a2c0c8e7071a001c27782b5115915661fa8cff1b0a023400b801b01ae3dd42a78a45086e02dc9e082da891f0fd467f8d85011a005c00d80d71eea153c5228437011a162400884db003616c423ac0b71ed601f40d6879487eb004400d80b9000e0fd499889ff29b510c6008801d0036005c3c5878d203a1874397891b122a4d0449143f58036004405c8007011a162498683e909b64c5c1de436f97aa2f441f68bd285ab04a48109103022204547df8ad705aa0cd203ec48f06de01f41fa84310b1a05642778b25103606248b2812912fe0ec41db83b912ea25cc171847512fa153c35d87510bf111d61b784ef164a0624218807d12fe206c1dc896f076e25cc1d8897502b216341fa848f0a6a1c1c1618b37022e150c23a42c3866e0b8c1c1869b1b160b0c95444ef88620fd403e836f091e0e74277897f163e061450e8b7b166e156459f93d1164d15661b7843100fa13bc4bf8185143a2dec59b852d0af204a48b288e307ea123c7db8107022204548e68679166a1b0c25c910e89df0e94218c07d06de15640c0817f164a25fc218839912e910c6277836f0ab205fc4be807d12fe060459283f5091e466c1cf8695086225ca2acc4ef07ea01f41b7848f12922a3c5468189164a156453f833d0b022a0417187550c663bca2c0c36f12920624592807d07322a3a2acc36f12920624592807d073e2a3a277c68f00fa0dbc2ac8949118a2a3c0c484ef1649156603e836f030205fc592897f113e13ba1fac97107ea2c9403e8b1906de05fc1d28a7c89df3b0499390d50eae3aec383916f0d4618fca0243f58ab20dba1c0c71302be162c1c083af29a50bce9a884ee82f71c1c3a8858080fb0dbc03e818502f61be4592848f129225c41ce83970c1625ca03ec07d1431046629a925080fb19dc59b836f091e150c930811716f642fc9a783e500fa05fc53f8a81219e224c42082f3150a04641fa91870fca45ca179c36f091e15ec25f85930a6a514c546407d8cee2cdc85f89730cee2cdc9a790bf0d8e04944ba8157091e25d4867888f0fb61adc33b8b37022e4d343d1819112e20b8c03e82f3064d1be61b781870312060449a86c7929219dc5bd8b368cef0dbc33b8b25031225ea340c6b1217119de33b8680862f1ac4296870502ae48fc446888f0fce1874422936112960c5c8d346818d020e7454546818d0225ec1b7817f072e2a2a340cb2306d21adc1b7852d0af2123c90d8681097225ea340c97b091e433c4478845111a18741b785790a5a05fc0c28681150e285c2488a611b16041c08a8b330cf213b2340c36f0af214b435b848f243612fc0c2817f219e223c42286810d8e) (q (ReplayFast.packedGroup 6 0x1ac434d91db21061b6c1a884ad098212e43078a7b157a21e45604119a17e2b142bc895905e62af426081188ab71d140e692850ea2156c1dc83b116f60edc139836914c2041c4328189185e2d9461b8be50a620b0a432c9d50e5a276a2adc959039a4a140c48ac68a0b4d3456241cd839a2b344ee916514c2045408884a10ab6062461c41cd839a141443b8864910319dc53041cd8a0a073443bd16510e729840648871819e19da0e6c2ed10b207345624859a69a498408b86c1091a52120e6c75b0e8a2b2c1a694d910ea407499e9335155615540e690848a0b141442c875b10cb2b1c430c18912b121661e382310a0a1d1456586b1069a21640af90852006041c5628fad29f5216639583c70781141639583c722ca14141de9085022a04443c1948d0ab622843b14857a886414a2adc55b22c914161e3872b22ca1414530855b8a9204540888783291a4582282d1650ec6440c8108053013a19da259c4b3259214142ad416382c6007a37dc7170df5214652a8bef02f22af2427c023109e09141218c76909f32cc1248c6e907f4c84050826c906f1c7c1369213204520a622691231115209e120912e90370c0417647ef85fa37ea045c03702d2419489b4061811601823f0cf0d0dae3cc23eec7e10fba3b8a3f0c24504a63aa2191c70d000e52f20a4c1490fc20934a1883231d7d1f867418e750dae39f23eec24d1cf91edea5080b88f67001c7f642259f8608923d5c45f1e79192e7948e2504a23b3216ac64b0b7d004600882d485e7004417947a3802222a2360c0110d811e560088870868b00441a2478d80224f9a0f7c01103dd1bd600886f4819b0044066478b8022290a3c1c0112475036e00880da835300440d445a58022169232cc0110cb1195e0088656826f004409b477580222b5a0e3c011038d1dae00887b68eaf00448e6473180222da238bc011211d1c4e0088dde8e230044655470f80224e02380c0112219148600885208dff00444fd46f980225252365c011213d1abe00891008d2700449bd468f802245aa343c0112281192600886488cff00448b94671802219c233cc01121c919de0088fe68ccf00447ab46538022429a315c0111efd18360088f5c8c1700447ad45bf802216fa00fc011003d182612287dc82933b8c0a48ec28bf31d1498d847188e22f922f4c5e91c7a092475445e984aa09346f945bd97360bb22ddc2451a0d08ee003823a8b6f093473c41c9800e072427745b193ee0ce41a4834f14690f9e136800707ce13ba2d4ca1f066916067048ec905ea3af22aeccd9190a0bd466945598a9e1bea28fc5190a3e4192274ccb71992318a0e2ca2d0389136e49d8387239d12c663d8c7d0aed123e3d58aca8663123c19884b30972306a247cc27096212fc60b4435a1be10d40d84441802217a47ab443f8d761afc1de4431816e01f21fac74907060d34873933c87d742b42cc42f78b520bda136c26d0f2a01f21f4ce371c721c7c71d43e787be0cca1f2c01103a2004c02e8656857b1a9c15e43cfa4720f3a176cc8f175a0bb43af8230871b02bc03e4231871a08c451842ed871a28c4176823184622e3a176c38d05da2a646478bad24860f3e7cb85152342001c0ac8f7726ee0e845da84c528f90e36176849115310bb6176940d171d0bb68f28c8f266e2eb2139cc8f175a09cc54c899d250a2202139c99d191e2eb41d28b8f250a09ca15ec71d20ca199a11cc01122be0044120814b010a036c8a642338e1a157210bc75d07c1084e80b8ffd1f7d069671f8f3681af0e1438882bc818f086c7a88212811b001c2778e210c1a0924746401da19e22343f3800709de0e1c171836b0037088428540178036498400d80170e8e14d48c28875203a433c43f884110ee187418d8011000e4214530816b05d22a9c0ae815b09d24bbc65584ad003a02d44a684bf154900760088573154e069438794950d2628fc38f84808037005c3a38535230a21d480e90cf10ee18741f584e9003642145308aa68037005c3a38535230a21d480e90cf210a2dec5554017822e004429a8747230a21dc30e81070d8621d480e90cf0d66044408a8ac5072e4594285923b22522f7a008c0110d96085a008c21705da031c1f29261002219dc45b4011a626031c1f2926113fe035c04680110b7600741f3801b0b6e16c400b800709de0e841ce92f1035a0744a43868f0cfe023c31591ef0f2a086416c421785da031c1f2926113fe085c1199313071a24a445c890511ea22cc485423385da08cc4688d1f121508ce1768239042e031c83e823329e90bb61768d6f030605e444d8925071b031c1f2853d1aea4caa176c0c707ca498445f4217842e08e606b892a842f1d1410b9243018d08ce91c80c6842f035c2dd85bd003a10fc492800709de1d1c49683a307320e7c11c88e7120e24041788e8682931b5c77340c7818e05242c78233079e035c0468217121e22942008177121222dc26291c0842f031c0a483cf02fa163c06b808d115e100445384c502f2470444c40c7846627fc10b8687079e035c008801d0036005c46a88cd119e232c46b933d0a62223c4228681018d0526119821705da08cc0a48217091d08ce4ff8233071a371c5dd84ad1a3e085c34383cf01ae235446788cb11ae23442bc8118871b085c34382330ca602341f483e70ab1085e10b88ac8467) (ReplayFast.packedGroup 6 0x161c003850d02ae06c4295933713ba250c4e9895909ae04820d8c00709de2ed4874847d0b250486358858300221004090923f1396223c26292b3105502ee05d801081ef1d7c2cd93371386295405dc17701ed02e6008875f0b364cdc07b80bb017205dc52a40b9802202ec07b9239266e47dc00880bb01ee4cdc3b080b90da5055ea589144817302ec07b817701ee02ec0e78213203a3e5c295850d23421d7c99b858714da05bc3588825102a02e452e82092962055c52340b9a34212b47cb85110ebe001c23283ed03620644234816b0abe00dc39a80b9229a34e2109c817234212b499b85530afa05dc52e84c5222e297a0e7c0bb01ee073c2ab857d02ee082605d80f71f2e14ac28691a10ebe4cdc2c38a6d14ba1314a588a5f148e0e2c40c8a2707360da20e7c81f1f2e14ac8d0875f266e05dc0b7c16f0d2a1ca4849816b08fa041c9a08a5c82df29042768a5d020e4c3c0b540bb81ee46847cb852b0a1a1d7c2cd9239266e1d84003858713ba250c4ed89d313861ac409084d7039e45144e589b10afa1c140ab80bb103e082417640bb8b0a1d7c3cf901d105e05bc39a8455017619a421a41cf89ae04843588585095a161c26294b1139a26c420390a90e0a055c415876d10ea201c3d0888f02de1cd4243882d039e084c36c841b027e13942164213a1b61b820e7c4e308550646682923d212503de8d084ad1f2e14ac3af859b24724cdc3b082ed079e25644f78acd15962b1455e85830d620d4c34d81090836141c091836907262aac06e8abf098a2b041c5839b1525037610488211641007622f8f128023004400384ef01ba117c00e8be5070e0bb200ec011000e00740c880f702be358482983930382421206ec011003a306c1e3879b186e230406e8191803a306c00883c70e8a1d744f340f7a1d20f6c98d40dd97ca004405ec00709de0bb41c38042803b0044176800709de00745f2838708be02f4021875d0eaa30dc61c923f111a1f9c06e8191043e0dac1af82e302ae03dc5634191800e13bc1f38c6d109e1c6c38f808b0649037600384ef01623f9405a8fe923a617749b88727029246d420f8213174502f61768011000e13bc5f2838707be010a00ec0110e1a007405e83df26361c8c067c67d210902f600889d5072e2b1c1ca8b65017a001c27782b5003a0e6461c870d02be0bb4067905328864304613868301ba3602067c3950e1a057c00384ef2146379411d85b30b7219143c5931b0eba36d49098afb1902387a00ec39300230644563801d187200441d88be4802300445fe80c987060bb2008c191002201f422f801d18722ff456389d514460564383858b0ab64594929920919e2449c3b540af8cc61bd200ecbfd0a0a1cac008807d17fa03240b681590ab60bb400e845f070602bc5f2908507520eb46b08111244d03260c88ac680230644563801105da0b8419383b922ca005c0e780c9019e4afc33b8fb6864f14145fe42e183222b1c1d68010823f0e24176401197fa10fc00882ed0752047a008c2ed03222b1c5fe8be504824fac008811f186e0edc1fa8c38850b09043b38e768323115c5fe411f802230dc5fe824127d62d941c483690d660a145f2822105c61f641b58ac70fd21f6c7ac8b2b023e299c0558b7b185e0b6c34d8e7303223a0a142cbfd002230dc1a6838908be0a1456383b10ec63c4a142c36917fa0e2422f8011186e0d3412093eb07ba1fdc4228d8b185e13643fa87d70d6605b409284b9064e30e4170838080232ff41208389050a004425c8c390b161d441dd847508de33c4a5844b98e560f0a142c285002300445fe83a9087f115c563401197fa115c008428597fa09049f58b6502da0e241b484b914ce156c8b280bb0aaa2f941de843f04420b8c1b587eb0f9a0a143348fa88aab2ff40b6855b0b1a1c3498d908508be33c404544b989722ff2008c241158e2ff45f2813507662d9411080ab0046141435f858d0ab6153c8b386a3002111be6b0931b0bbe456c23791448a0b299c25cc18313a90076563801d02b22ff42ad84b907520eb46b09085263614060e092fb20a512e600e9165187212e443983bc89732f940948bfd07663f141fa8c370d7e440c83f916720422d8c80b8581066a081416e41cf97ca45945fe8241132a073c1b483b316ca4fac36341cf97ca2ff461c8337219e22540e789d4803b30e407b8397003a2f92247c75b0eba005c9d08bfc802f04643ae801714c2156c2478bfd002e04648b280bb0e8a0454088811709421e0c5fd89bb17ea12e43a88c0525c21402247c75b0231068e8b283b32042440c08a811100a61e0c9104119802e45942ad8745018e300c5bd811909222fec1d483b3076e14c434d8bd916ae1d8c602870514c24704358923f1376041c08a8111095a22343c1861d17ea068c27641198ab6005c0638c0306d21acc3a28b7b09224e7c5fd894b0d3621d480e8119250a298460281070e5e15549eb4119802e12442ad80c718060da43598b7b17f61d149cf894b10fe21040948bfd164e4bbc08390b52859031e8b28007073a0e5c5bd83df07421244530886f01b6014c02e80c70f6620dc40440178ab62ae400b875f158d036e05a80da802f156c55c87450b1e1d543ae8acd1596123c08c8369191e005c34a869b0a0904664ac90bf158a1b6c842811915551b6e0838c8f0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x163c7ee90d12382152408c812118061d1425688590d6228a45fd91c5099214c45fa8bef017e101c0f78bd901be48fc092888d11220da430e881d091608c47b085530d36434a0f7d1c11fba04642c790d10e8a28a42648bef0a9247145fa8c0310b22fec842823101621a6c7d187a315ed0326064858f03de04820e6c6b90d7a19e416c8726819303240e680cf83020042064d0d1008602be03e80c3002202bc06b80c91ac2033c98d40c9815e08e40648be8847308e40648bdc847315ec11c8b7b14c2323c083838317d653ec5f142398302032455540d797e61e6c60140af991e10c41c483870db62f6203ec0c30022153c647824100fa02bc8b3812d20fe1a8c35383450b0a035c0e7c389070e2f6206bccf119ea1c9425d860c815f02bc19b80af09da02bc1b48c8f174e0624218886101ae04a48b289691eda01fc11c40af86d2073c647407d8482004464780c300fa02bc1b48323039f2f6417181cf0c664842191c01104820c8c19bc18913610c8e0088c8f018601f40578369066e514c276838305c6433c0c081891126124c43089d31082262c8b292ef01aa0cc2057c54f22ce04b483f86a7068a1c9203ec323022204540838011018609040579453191e0d245f18bdd22222f6c0c08aab22ca1404250838900fa0ef21a4c2410646041c00880c3015e514c6478383030214045628abf22222af41df88f914f60d2478945018222045409491650eae13441988f2e89db06244ee43238482298400880c3015e060443040afa8a61f0c5f980af14c24e92057d45317f6323c2a78107064644442848bef09da1a5405784191c8d13b629684ed0c3a20f49d192ee848300446b0931b0482358498d8011019f06240c0895907521402061c0c3019e11d46024323a10e405c8b340cf8e8a004400388db08be033c64783870bf211c40af8d612426177ca5286ad01621a3419140cf800e4d3c647838708e1030e008874b0e8a033c06186db9ac24c6c120c241274a14060af83ad0a022982120c3a92749030e00880cf0e962f6495f874508be030c0e78387171d073e1c693a522ca298443883bc81872f642a79167025a41fc35186a7068a2e3c392838705b201f440080c3029d033e008874711b6276c067839d0e9d033e22f88db000e1d140088c8f070e2fa42fc80cf1ac100fe3ad803e80fb073c03e413d827a01f20abc24102ad11be120846e8db30904414408b8482022a36ac24121b91b4e12090228d8f09043db4233848208ca194c24106510e061208380857b090415e41a78482069a07ec24101f91ace9f4807c8d571e5403e467d8f1a01f2133c26700f902be057807c800f001c03e4663848245322b0c2410ac10cfe120833e835709040d5465f84823312305c2410ed10fee12083fa8a8f151c03e41a9848206a20e3c1c700f917963b5807c8bbb090480f4585a41201f22c0c24115c5157e12090e88ab709046fe4557848232722aac24116a514ae1208fe88a0b0904a0d40ab848202aa27dc241160513de1208f62872309041c844ef84822f3a272c2411329138e12094ea89af09047ef403d848200f225cc2411115067e120819e890f09048ad447984821d92234c24117690e3e120838e88af09049e544558482379221fc24115f510b6120900a88570904837442584823eaa20cc241279908b6120822c8803090483343f7848241ca1eed2b900f90f6e120937087a3090497343cf84824b7a1e6c2411f810eee95d807c87170904806435f848244aa1a9c24120910c9e120906c85c309047e542db84820f4216cc60b00f90b3e32f807c835b09040d6425f84be01f2132c26500f909a6134807c84c7098c03e40b3816601f212cc25900f9096e12d807c846b08d403e42b584820b6211ec24105b5087e120823c8427198c03e420984823daa0fac2cf00f907be0be801721a1046608c8ab8839f41fc8b387d50bb21a8c0f7413d8e121c74057403fa26a14f427d86a924de1a9409e87230e5200fc385847923261bd41fb416f83de01f209ecd170d564caa090c0b9002202dc4dd89dd0e923f744ed40b780223f7405c8011137627744ed80b713624cf44478845024221644e985310d020bb2090c9bb13ba26c499e8891103a223c3ed88450d62250c29d86df02f21a544ac8a61006e0bb48e4868106d2274c1d981351a62044c9958f77095a11ec3ab89cb139a0ef42f281351016480205bc0b9137627744ed86b1002204844ac8119128626ec4ed83a906d20d0c84283ad006e1c340af858705da3a9498b8f550cae02dc4e5934913a634c40898497084a118c8349052816f4214386815f0b0e02dc832807d05b6534c57d8ae08233046427b41218022421401b870d02be161c20089cb207602dc4e1807d0a6e08ac8e0885905da2bec23e888b13a60d341c48c7719c61a041288fa4817712bc1f6857d09ae10647bc880f102642a4411813d268102e60088761000e161c99b875f24723e5c8d0850d0a2a055c05c81b1017603de4ed83cd14d502ee00887610ebe48e48d08f970a2a161c003850d02ae02e40d89337017626c436a8a46817700443b0875f247246847cb85150b0e001c2868157017206c4256852b266e03dc09080bb03ea29b453189ef098a48fc52f888d1122101c30e881d0916154c0b74121802202e407b87610ebe48e48d08f970a2a) (ReplayFast.packedGroup 6 0x1b7c3978575013e056c31581690a421c449a8832521ea41043e8864724bd1b7e1ef85910ab6001c381884f18da1c6c33094068b231d7c1ef80070e06213c63685910dbd1cbe80394a50e1f1c6c832470387be09b237ac7090b791b8604e80b1238d17e626885f88dbf0c948e746db8cee153c3f24495892a34ea35cc0390cbe19fa356c5ad20711a7e25683311ee617c2343c75f0d0d1a4e78c80108d0f1d54055938a81a7104406984a48d030d7404546658eaa02aa30ec4570aed180e7be80da839735c441d8255039517e619885e98f8217a412682551be117a675182491c6d164e683824d1a25072e0e58d708b231c6c04540b98b1e02e22c2cead1e720924720457f8bbe52922bdc295034115e60a2801a8abb17a442f40198032003c51c455b805e00dc0a541c9800e08b40e4423384661c92142c99b078e23ac37240ad815a48c4136422185660e1411082848233163c08c89388aa7213c8e984ba8a9305ac01b83f68a5b1c1c3a886490e4514263a885468a03197c87c40c98b5a032205dc539017513b63a48680837f00e40df403f804e00fa1ddc0070775133634685be87fb07841fe432387da0c8a25fd0ff1a1112ee01184bb048a093466144bb9966091c67143c5878a34ba257c6d305c216b463844959a860934692449392ca26da247c703091e37b412a8e8a891f09241268e1a8917122c6378c7f04a631da245c48b049e0954661448b99c60944659424ba166008c671824b18ed117622e8ee088d31a4c44b440788d2122c2038d08891709441298d0a88d334d4689824f1a9d117612a8e00880f095469643e7849e38ca1e2c24f1a190e6e1278e3086e3084416e436b8c76026c9fc4349813a017400f4345988631042bb4339997250f219bccbf198215da16ac5fb05a90c8e2578f44862f1afc2ac4311892a15fa166c2cd069a251216fc8ed00a60dc2139c1150cee538c38742418b22004211cc2391b5638e41888e18847308e46ed830f1b9108e618683191e2d08c6250865684472fb425f82de842f087410b8dca843b4e8c0084217802207bca118bf283df180c4dd41b192aa274c55a817f17f104960c289e88237046c26c86930cae017c32c4119830e06144c940df830e006a064c5b308ba1a1a063c987090102be22f8cf0807f171c21384cc803700fc4f7801b14da1c1c057875321421c9405ec47d0b3902be00d8a6d007e27bc1d280af149d01ae035803f13de006c53683a5023e293a057c94300e30624008406b807e27bc0038a4f003629b44a1818908624284008403f803629b4139803f06d208ac527800707320e8c3aa8a47144e08843ec8a6b1fba02f201fc01b14da0e7c1158a4e8037006c527803f13de1cac035858f018d01ae00d8a4f126200fe00d8a4f0e56056401f8a47015e004409083a906d21adc1d68a271fba1c34535874900d640ec52a807114be1ccc852912880e346fc8e2406b8036293c395803f148e02bc00883a906d23f7453583430e921c3453083ad144e1adc01b81210b1a297419492c9071a297c32b934b01a229541768693218a298a01fc0af00d6297400d8a4f06ca1cac530810700e20ef401f857d019229aca7d82ec81933f7400840718022298401b810700d6297400d8a4f07660da4064838d0cae12840898a6305da15f4a7d807081931cac0088a61006e0484035801b149e056433181750a2a437c3a290cf112a1fe49a1834300e33f74535406b86ca1cac00d8a4f117a22ec05780110242298481d8431006e02c452a8303070a0b0432b84e5067e39dc6968223044201a4038806b144e128415382ad01f203fc72887711da502be00d8a4f0312250a00dc72b000e02e42c780c9148e037c5358843015e0da4867888d111e1f9c3ed82ed070e47fc171836b003627ba057c39d015e27ba06fc75d017b02f452340c98e560e5c4f793890171031e0be8120815f1cac10e8a4f017205fc05780b8807f1cac0558a63007e1cac05580c7128500fe39580ab002202e401f8a4f14d608c406483a90766291c7cf83f481931cac05c80ab03f6293a063c72b015646f439580ab073a062452740af93e202ae05780b9266e030c04680ab269e0e5c8428c8f020e031c1c98368818f21940bf8acb164e2b12055c08d015e4cdc06180b90156005c0638369024a323c0bf89dd275e276a063c2ed015e42fc0558017011a4cdc06180b902fe27744ed89d3062e26c2055c08d015e4cdc06180b9000e323c05590bf07c20e6c2ad82b523c6031c06494c9202e4262064c14b010a01fc33f40c7800e36bc723855d018e0f9a055c0af0172323c99b80c3011a02ac1f08633000e0f1416982890f660f9c6d78e470aba045c063c5df0e3a1ab426e808a8157001c1ce812922ca2dec53083a1018e032431981b10156027464781150222164c8f180db1bd61e74723805300ba0ad437c869f043102360579337018602e400388c10a9e1d74332821706d218cc647808d078a0ad406487e501b50236158875d000e0b4c14487b3296602341c3833915d90326003812908d102be06f80c3019204645ec815f0e1a07bc3b180d7015e33c43928cf520c907be064811917b2037c2478240823303244dd80df018600440648c0502fe2ae400b916516f601f40578bfb1806035c29685790d6210c490d833f01ea000206fc0c9180a)) (q (ReplayFast.packedGroup 6 0x9840ac816909f24ce44f242e58be230fc7d74261849212c4718815f02d23ec46d58e0f06ce03ec1b783d307d108be2c38589099620c481c9302836738ec79782491d4d063e2e78d7c829700e48e9852b08d614fc0d6898703a63cd479885ad0b5e170478e859512a207fc7858d4d1cce012401383e3028a09846c880e300ea006c3bc814b1f863d4c9518f3302823a4ca8186390136063c0d9822f05ca0c6c1b290871ded098601381450092098479385a5100a0f8c331832707f611947498f330eee0fcc31c827f1ba2212495a86990d161a5c3dc8ef70fc60d847a745a580921ef43c0807501c6364419383fb1d264a847994261804e3bec93d82608b2b14fc8e98f311d9e091c74980a100720d4c1ed41b58be606d430b45918852164a2a9c0371471146e3278eee8a2700bc2c683290162419486186568a171c0499943c7805e02743b2434f832a0d3c2c84285878e2a8414244c38a26460a08cc119050a2e3212acdbb1b7209546d144af88f600ec1fb40318b4a00c410c448d9002199a05cc76b01710f5ea7f8d0e86f716bc2da862e86eb061400d42b7805e0284305837b02d6057c0e483750da615a42b7867f189629844f2903b091a0254257859509e21ce41df86bf056e0f6c1eb426ba6d60e14135437b83920f941bd449f85c218721f2c28904790dee01780a102d2182c0e4837b0caa0f94245839d072e0a84239845b0cae11744f2903b03f6126616889ba87cb0e2c0e4837b005e05a430583e520761fd427f808e87cb07241f2851b21861b3a1f2c0a122ae0e5e1bc861c86f705a4305847708fa312c97d837b075a0e5a1cecc81091608221cbd0ad0e8d0bc603f80da848b00cc21641c987be1a1c12282f107420e5c0e443538a563dba18ec00709ca0e4c1a942f1800e0914356823a84fb31341298c44848b09141ef8665073a0e842a9826d000e09f42e5853f043509f6136803907ca16ac81c42458cca05642a983df04da001c12294f304ef1e2c02980da848b19941ef855304da149418180070aa60f7c1368665072e142c1ce83a50742127c99f8499048a094c12686091aee39241418e8107be412c1788e73063a0da2122c3df0cca142c24c8553000e09f41228d7b04ee393a24fc0390f16523422d84c3018d09f633283df0aa6142c1d0826d0072001c73f8e5904fa09fc6bf8ee50f1652342e8849f018d1d764c3844c8ccb0f7c3af8553000e19943ae87f68c130f7c0038609049a39d2387c7eb0e1d1fde4ad878f84da00e4216853f029118260038f0d0f1e4b0a20fc2451a5505260a487eb083e18243f047f59a6211ec2aa470fa8621c3c77347eba862094c1228eae8e1f09347414553a37208dc1ef80070fd616340ac85530e1d1fae8dc91d30dbd1fa602e81a0858f008c163824509d11f9e4a0806d13811f6e38d85768fb33ec40b580ff26ed1f5e0198884812f152c09980968fa326ec1a5801a83df07bc00847cd89b250aa3a1c58b0b1a0efa166c34b05991b8631487628dab356c85d936085fb061c00842fb85f637041898e0e85f70bf417d8daa8cab161c32a464b85461d0a303c5df0e3e194c5a24061892601843a4805a857b4c6c0af884f18da158c15e430b8a9e200209ec729027a1c8a17fc5970b0e29842ce90df060610c4058847d0a1a055c36a87290716164a17cc2ff06160be475b42ff85fe3afa230d28501550b4e0fa82d30b1a0a5c2308329147217e42b886e088c302c414a865685a707d416989e50dca118406d8607025601fc7b685510c06134c2f48dcb069a123a230c1f5147217e423082970dc11176325845d04a6093c71b42d185a22fd23e1c7630e451f06929863f0ccd1ede0b5922b0c551e863a9925280b7016c3d089c700da29623d1c0cd24651e2e01c86628b0b16143c5824d04aa37da22bc70d08ad164e472859304aa092469547a180b61e7e039801a8f370a2482947959d1a0924710478d92ce06044a3478b90b616123b8ca9d02fe2ee239fc29522c919ee1ef823c899f133c2ce847d24a50b1679882c51e3d133e2ce876b0cf60cfc2cd90df099e1444289873e8cf71dac11e867b13e91dae9e0823708fa46821aac01b06aa0d044b142f785ee36f23b4cecb1a5a3b3c1628e528ecf0edc4f2476580a6007a3b0c56f09e218aa276d35709d90fc639583f111de163c395812087e30fc43b0845f000e0bb41c388c113610fc639583f10eaf163c090474fa32219da3a3c59913c91cd61b3836e8e6713643ce84ba8e070e3400f45bb990632142bb459198ea31cc2bb447188e20e1c8ef457f848212222bdc4bf049e15fa21acc83049e332a121c2430af610d409f857f8b763422121c57f048604fc6d94243a1fe090c693457f9b5204fc685457b849e092491244359b4609146d04237a3a610d48dc8007046e31b442783e10e3616440458a60886b001c11b83df1ac210042ab87230cf2178c2de42378e3e0f8411b816b0ae615bc8428a610e061c7c2ef8007090e1c7432f94070af6156c21a84db008508de381871f2372177c00384870e3a00dc0b4838b0afe190c8038237015e008c12486630d3e467463d457f8afe001a381c71d000e15a40b5843f2372001c2c485690aca161c198924f19be12c41248ca085670acc4dd40c7910a031a36fc7030e3e16462c880070e060f7c4278c6d0ab6) (q (ReplayFast.packedGroup 6 0x38400480871a9e065c9e4408782623b440238e2906c641ac04341978262062c004826d008e338c673948d092e05c20c5c13104da0a8400440e1801204c40704171814e05c41bc88108263062c0988d4f008e00247148ce3032e021c12d87a70f623a5441c82251cd201747e385a30fd23cc42e485ef1e1a116479e81990c321f8479d8719251d066604e8417084e3c7c23d803b07fe11a426a4197868e08f20c5c2950011059623d803b0cc504c60048053008e04c47988211044d04c60048347067e38a42e480091e1a01341a381990f4e059416e82051cd20894098416585220a2c73482251d2901e67688f311f8e39a2023c009008e353c78682ed009b38a4985830d1ba603fc1e340479e5200247148ce319ce019c012804d1da201e40b28fc71cd23c340f1833b0baa174c78f8f3b008e065c985830d0d1a374c27a8f4f087a10cc1954047809238a401280470f5d05967948f310b9240fa098c25b1d2901e6794804d1da2059403c8ce700120a2c67184ef0cd2029c09840799c5200247e38e6903b2009474a83eb04fe4ad43dd877f0c76012403c8075096e08a20b2ce291e523cc42e485ef03e610a430b88530efe3c340a2898c826311545d08165034d013602680090562038604e826d19c6339c062c2a1041101360038f2901e60ac4022c3cb137500267148d9300123b44136827b009a353c0f580451e521214060844f0fa61f3c7e688350b424a32060ced11e52364c24280e50cd2273425394290ae61522022cd9300123b440268d4f01ca38a40f58025008a09b40508ce319ce031409d827900ea39a43bd87a9010e12bc78f8f0d0baa03044f0819d1e623cec985830d0c0217646e9836f0352146a062c04d07e6353a043cc9f03363cc421c8f1e809b00bc0048ed11b2619a40268f2901da12144e68f73095250a42f884112382023a026c0091b263b4413d8e29010e074c0268057018a10c401a8f1f08a6066a062c26d01420a6c1ce404d810e074c017800904da02847688d931c5239a402680e10bea1ed43d48131147212bc78f85d5018904c6768819b1e3e10e421d87991e62006c94081830945021e01780091da2364c71480871cd201340ea80e10f6a1ea4098819b1e3e10ec3cc8094826338a40048ed11cd207546c9804d01c21ed43ff826d014219a46718ce71472138c257846508e63c7c01685d5072e0fbc3158417017204c2043c0091da2364c71487f11e6207b42fb40099b2638a40048d4f005e021c12d8e95065e1f147e6876f03163ca412b8e690fe24e3c798843b1e1a172478f81f1005a3d3212bd2a303af075c786418b8012353c0438d93090a096c74a832f0f921fcc140863b0cd219bc2fa8e690862468c230869e810f00246a783470562364c7148ce119ca1b240c581d3040a08447868f291cd23cc4939804d0506172431a863b13422d3c74a82570a6e1b4420e80870da61f2c3b6831f074e0da20c5c0091a9e364c714818b079e1b2479881d3040a3c342e485ef1cd24a8c3da8ff5018a182c00c865f1d2a00d431d836b1e3e0d941f1802d10663bf434482ef261503160e98d931cd23c347148ce319ce11ec2398f1f005a3bf4721830d2616374c07f868d05de0ddc777400980ce364c1a38d4f01c6364c02283f907f61b241f281d31c5200946c980451d2a10bc232800909061214794847b09a63c7c20b85d524f90026140809b03a622ac7148025008a062c1a080c51cd21e1c3c282071f9a00247fa8f311e1a527407c84c2885f364c74a82810136074c7148025008a00642178341018a39a43c38785040e3f347fa8f311e1a5274261c36b2616390c1b28fd4885f120c2fc43fb84b610c474a87c7090612142688f2887f311841f9c01b07d7051478643e987be10bc3d543d38d920d1e1ef80b90f550d0602682830f1105e60bc8bf485970da4214834106860d1c94b82ca868348bc30d83411d090dbe2ec84cc84f3077c024827919450d9e00d834b05d90d860c08187002e006a020cfe10082130c3b9403f9e6200fc4c38f1e82f305e4560423b8bbe08ec193c0fb294908ee38e871f0716197423e859d04861b4c97d83af04760eb405589e4848731b4427808a813f028404f8c6d109e419211fc461003503ee193856f0ad21904167865d280e00ec01c816901f608dc321863f0b723ec411f833f233a3f7499c9213103508fe193865d02d2056411b863f047e3f748b789e520421b1211fc645064e15bc2b48641059e1974a03802f007205a412185b91f62056407d82370c7e08fc3f684370dca0fe49098300847f1b1400d823f08c2484c3e1432782d600dc320864301f61974167863f0032493c3318e1f233a0bee230937684c3320c1248cf081f7190c32080fb05ca474c13042e582d20faa130c26101f618fc3218c3f0cba45247d742618c82190c07d8587059e09840af81c51dda0bb207dc65d046e190c167863f0b7216b407d918120720cc4130815902d23ec477686e484c3190c3228641096250cc980900681f7474c07d422f849238c439a8e0e81f7197432086430b5a0b3c322822f0be214bc2dc826108be3cbc78d8cdd0e3e401c7778f2d1f62373c07d8ef484c3190432185ad0c8a0b3c117863f0b720b941308023200e3bbc7d882fb05d9098611b85b90c8218fc167864305ca14bc32882490962) (ReplayFast.packedGroup 6 0x11dc011858d0ad21b7c3918047009a117c03a88db09b501362b48cad0b75011e8298395072607045e34023816a02c423b8431008e0f7c026802302be4c5c1ca839328ad01362ed81590e02144c70f90ad02a64dda011c04707be1c8c23b85db1faa198405c80450862008c3e68075011636bc8e782f3009a432c32381a4804710c423b85db008e0f7c3918fd5016a02c400f8b1300460bdc05c805111b6473a011ceef09fe008c46d826080eb11c422f40519b5e0bb2023c47701720114218884f04864c5c53081c91bd6010c06184da808b10c402287550ed64f040238deb08fa15fa023c045074610c415a839f0eaa0e6431993c10e0e162c23b85db009a3a94023808b05ed0136058871105e21a02023c045074a1dac8e7404588620114136870704860134023847d091211fc23b884f0b16027c05a93170bb6357c17489e50dca0c0437c871f1b9611d42b0404d808e10c4022826d08fa122423f84770b161c1c04f8243016a176c6af89e50dca1bfc85f86f90aa206c46e5869b08ea0e246f5871f1b6238b2023c04504da10c4427858b0e0e52da022c431035608f40238045009a0ee42a886e5131e0d3419e8770809b10c411e8047008a123c32e860707721b941d78808808f10c43a984ce808b10c41da823c807f00fc70c83091c4900fe18981728067005499f922100630a5499f4009886a02ba002c67726c5000e00280030b1e04843d080038f5607240018f39001200c414b83ca80631eac00480311da20d847e2403180063ce43d580090e7600146718869047a1d8c3418f0d00662c3401f83c1026a04cc018801b028a0c0c6a74031826a46442a7910320422dfc042821104161dd407f8030807f0ea44f29021071a1b6a019c3c30066153c09487e50e9e053a019c01b0fa200a60c3899a801326ec002c0051da2002401480051da2000c79c849b01de0ab4a468d4e805300140148ed0801303a46c94005868e000c79c8005052e08f2002c0051cd2000c79c80091a9e00cc79480eb1b26011479885f304ca38a42e48299007e014c0d0816d005e3c340268eab0f6220e402384170982450c00b94a70021011e30b8f30808b0a641b8403f83a60b72019c2651c52000c79c81411d2a00cc6c9803f008a02543cc8f1f03ae2272022c44508763cc44798f1e807f38a40e9886b035e3c343d38e43061a066c6e98f1f087613d2019c0530532126c910400980063ce46718ce701e2038c7948d930862480c65287370b3500160018f3916fe353c00288fd01c6364a002c0031e722dfc2798d4e80070114794800300a2011c0788d4e800700140018009006607fc01f4033800a000c768803304f609d41598d93063a3a52019ced113160114794800500f200244b48201040606ec6a78f0d05963cc2002c0751cd20014768805100f200cc6a7856b0006338c67380771d2a262439583f11e7a0d840904077814e031203ac0331a9e39a400280451e52000c03c8d9324e618ec0608e94806739a40028ed10006002401983d11e623c3403a80e11b2501d6334800900a23b4404383d5137501467688045005100160018005007f01ec36440058006002400280471a9e083401f4005808e353c02284f28007011479480790012099412f8ed11d2a000c6c980ed2531000e00482651da2097c74a82750c760114794803900f2000c6a780051e6217bc02882011e1a39a4176822529321f3c42587f305920f247b3834d096e186a028d3ad08624704349400596c60022001c00904ca3b4412f8e9504ea0114794807901e64a1c1648003000a1f4c3e7877d044a01dc734842901323cc2022c13100a201d46a78ed101de0112098c075013707241f04087800e00cc1e3809d0f16021ca118a03074251f2043cac305e2450a028c009006601d47688079010e3a5413a809b026239a42fa8051041e3cc4786815122861e6478f85c702e208943e7884b05da0f241a6861482e3002404d803302a209dc8a1415180ea0024028820f1e6204c4734809b1da2021c74a82750c7601e420b843b02a101460988e690136014c03a8ed1010e3a5413a863b001200cc03c8051044e105c21d8f3102a33c7c2e381b507fa11943c541318012026c1e3803319c6339c1008525241e153409382a71409026e03a80871d2a00240198ed100f2364c04d81311cd208049078627082e10ec7988f1f0b8e4a944258f5309ee0542098cd931da23a5431d8079001217d489c90550f7a0f4441c8f311e1a21742958f3a810f002412f8009006601d476883d11e62021c1008f0d1cd203846c981311e7621744258fc308a23be41b984e48263091400440e180121f7c3de883910ba10b479d40878b02002203ac347001201d4144823d04b101d674a8075010d01ee3d9800880eb002401c80471a9e01e410681ff1e1a18f47348145009209fc0db87bb0efe038400d807500f6507401384171f0e3c7a070c0e31b2602741328a3902ca119416240478012082c023408781c2002203cc00900f2353c0e980871da203861e98264810f074c0fc8df51e6101e600481d3008e3b4404380791e61021e0fb8f0c80f337d4004404787d21b2413240099c520024023808700f2353c02981d3044e3cc40f88f0c80f307cc0f581d900f1021e098826d008e00246718ce70316021c73485a7092e05c43f440878316)))) (q (q (ReplayFast.packedGroup 6 0xefa067c0070aa1016e06780d3025e016c5ed8abd01aa30440988369021a006c9428b7b077211d46068c0b16ba0b0c24840d580b6034c6b180d5002104c606980cf076e2af2067c05b019e118411540d381a6304a097c13123f608fc098812f00b504c606983b11825033e067805a825f325c00840d380b6034c230801b0e56016c0c3818302410436149805a8213103c31140f38e1a057c2c3816b006e501a076c7530a8d01163d08707008a428206ac1891385034e008872b0156037a065d165229e298406586768173001c1b2823d044102ce05987028137122492f84290af6018a049c6d304d9023e0a1826c80fb001c155407ba3fa04e201fc751007d01ce1c680d50166195a027c53109d9003e0038745001e013c95f87070a8e1c8c039852b006501ce0038745009e4afc007870724b61c9432e86530c964bea027c00f08621d14007804f0e0e45bc92987230c9201cc0af83ab25f600cc16d905280e701ec8e98032809f013c287850d05da1d140ab80f2809f04bc00880070e8a0db4619804f08be0bb41c4805b001e1c3498d865d1ac21a54a2a815f0156006c08486c3104a203400380ab00360bb400787450dfa123430783cd0d2201cc1a7853308b630b2027c00f0e8a23c417680b90d4e1f540274075a636358435187d505b1003e23a801100fa162c383800f0e8a1c8c92985df0f9a117c17680750bca001c1c693a500d705640b59127006e195a007c74500fa1c1c39192530bbe003c8b786a3090e01aa03ec0ed000e1d1400792bf0a9604f435186a700d71f540b7400f800e1d1400792530e0e1c8c34a8651002201ac23a8bfb17de11b45f9406b801e1c1c2c5845f0e8a494c39185df05da01d433e85e5059e19d4003838d27b6118c4f281591c3d00fe8b7870724a61c8c2ef86a30ce10056383872322de153c30f87c0801f03b400787452636057c0698007257e1d140078d610d460db403e87d8801f001c07692bf0e8a00fc00787290e460b3c3848712801f001c3a292bf007e03b435386a302de01ac18586210b66123400783bd03ea0c0c32d400f83864ef41778015001e023c10c8265043501ae003830b0b661aa435183bf0fb20854246405b800e2fba01fc4d50e8a17f40038745257e03b4176869100b617c408691ab0c5e17fc04d871706f6117c01f8fbf02621bc40358743012647ac66b830718f5024e00380930d0a04cc2d88e5f03b23862099c115071a1aba035c0070d224afc1ec8335026a0f0403588ee82630dec2de403f9dda18cc11c8eed145a1bc401f8c5f0655043608682670cd609a439487250d4e15b42b3870b0e2e02cc202410d826223640868e0502cd04c609881df03f239ba098cedf03ce395202dc0ed0be21354003874502624afc02d86f70d4e1a8c0b7405b800e1a4417692bf000e1d1438a80950d0a1f9c02d874b092504c68d5909c80d7117c443806a81db03b4097c2ed01e7001c0e7845e81db001c3a292bf1ac24c6c353832681a7098c82940c5800e073a05cc00708be1d1409e8d61039d029e0c1801a80eb001c2c5846f039d001e0e480750172001a04dc5ad28d901d611b80c5237200ca011c0750136008c717409b814e4f0a03ac001014e3ba2003d31b000d008e1288002800f026c00383df104e0f7c00380d327821ca43928d050e161b4c011833300ea1aa446d80e180324dda069c2371896008a062c1c9104e001a061c9d70cad0306060841f1a69030612682531a45029e12984aa80f70a8c11640799afe09346bb404f8cf21834392404d9e4e3a841248e34808f06044d7404594c211f423b82e480670bb401184310066013c03c8725047a011423e8477016202d40d9804d0b3a176c00f80d303de0e240214045808a00cc03c843100461c9432e82ed017a1c8c22f92bf039e011c33340798e1a0bb403c803308620ccc1768023008a02ac00d81cf08be163c09081830b2e006c5f7817700de0bfc55c40798e121c3438e8b9a809f00cc218807b091237ac2ce8240806710c4019871f0e360bb419283150046090c11e804f25d201e204fd26f26561d8a03cc08b145a0e9ca21404f80661c7c1768325062a03fc01184310d920844648871b011611fc01b80b1168e49bc36d811c80670bb401987271ede119a019c43104da008c364804f0aba08442c980330bd20bb402287190dda3f3c247826d08c201e4073833f039501e616689ba809f09b40198023008a10c411e804f00f20a5c90540798156006c13685e9067e053417e81ee809f011402780ab04da10c4011823d287e00cc2f4801b067e0a5c0e58585090a05e2027c26d0862008c11e80330bd20bb4022807908b6034c240803b0156023c0274079815628ac24c834b091d013e2c888508067008c02280790b1e00cc2308121003607ec027409987120e1c1358a3c810f161c7779307023900ce218802300f608f403c84c5006602c405a823080f711f41364079804610c423e826d047a1b2405a82d280ef103c1824051a62e145c8f3404782be414c346836d057a1b2418587d8804702e4023843104da0f7c19980230e1a011403a8047086202e413683df0666117c39480230aea1c3438585670ada1cc435488db0d7a4ddc26d933f025e00c404b8303091e15e42c9404780461c3438e86f48047008c13683df0e49008e05c80450862) (ReplayFast.packedGroup 6 0x1d148298695086205ac01b81070762142c4d5808b13a653dc8e589c88117136408987830939013e023838d0016057c03a83dd009e46ea03ac0470016057c0b581c1032e01d4007804f263609a49ac40758016057c0b581c1075603fc354805f81564dda027c00b0756054a023c00b02be05ac0278047034e1e6c1d381c0808f002c0af816b009e08ec1c5826d06e6002c0af804f02d608ec1c58c81006e1c34245940701923d5498d8047075a017c7ee86a70e2e1bbc139938a80bf002c027815f02d608ec1c5848b07024c6c3ab8152809f017c0058f6f1ac2057c0b5870d0376022c26c89d300ea054c04680b1075e17740d3804e811b002c07d815f02d600dc38694a507ee0ebc2f181a7048501d602f800b02be05ac7b7870d1ac206ec04584d909be0bea02fc00b1fba065c7b780fb02be05ac386805f00ea022c28c84dd1d4a1a3c2ac407580163dbc0cb8fdd00be1c340af816b087e00dc28e8cb1034e1e6c1d380ff085600cc058847f2512007c93781bd09fd017e005870d02be05ac21f81e30356090c2a48477050a0e246598cb50aed013e427873308320b1a023cc8104da122c21240298ea201d200ac1531ac1002e00580af012e006c0468047005200540ce819927b605ac85a89d303b2016c0f781910e8a228a00ac0970036002c027804713b602340058097003600a4530805f002a0e0c22f8721015e06044a99159216a016a02fc02914c202343744029812e006c046802909221ba2014c08d0052003c02389db012e006c08b89d3020e02340ce800b03d6420a014c04713b6025c00d811713a61a6c005808d002a00a4383858b0706017c0ac80cb09a20cc47968cdd24264de202fc08d002a0e0c22f804713b6002c22187208017011c01480970036002c02f81968017036c383822b0862004c00580b90066221421687268173135c10f92130e4d017e04b801b01b6002c02f843100520054383858b08d606ac0f18385006603f4659839080bf011c04b801b011a276c00a82210172180c02d86310c22017c78540b9811a0054014878d077210c405c895e815f023404b801b0252003c095804713b6036c39080af0dba055a057c0290e0e025c00d8521022a023402389db025204b4007812b01b61c8408080af032e0d846d740af8052025c00d87070072148204bc197030e0044046c2110051017e1c18284808f065c014916f0ea21c1c39187c10c0a1a8c29686bb1ac605ec00a858b050a0e0c0578047003607cc3ec81871b8a1a82023c54f036e14a200ac015003606840148211022100560d0802908c226bc00a89a3076e011a00ac1a108c226bc00a89db0e9a06044a6849114c22dec083872c802b00a43a88014808f06044a640298052276c3ab8197011a0bf400d40299362011c014805f0eae065c0c3801b0a6a0a1411584ed13a5013e9ed89d2808f1d5c4d7802900be065c023801b0456274c0278284808f1d5c4cd875702764e2c0ac816b006e017c1f88197135e48fc44788450d621b8c30783590a7600a427683f50236274c158813502263ddc1a483c7043500a602f8757032e025c4ed804702ea274c5bd801b06b200a406f89af02360fd410e82ba81bf011c0ba89d316f6037c0cb4029808e05d44e98b7b00361d5c014819682eb011c0ac809713b61d5c0cb816b020e0a14298805f0d620fc43ab819709da0d3434d91cb135d011e3ab8197008e017c04b89db032e05d44e9853109da088a0bac75704524e2a04bc09701a61d5c0cb8285012e065c06a83550036061c08dc05f07e21d5c4d389af02461ad206ac20f22c9025e11281a3044a035404b89d281ab04d435f8159023605d204bc1970446006c2018225026a05642c686bf0eae13840c3821d1d4a05ac0ba89af12ce025c3c9838301aa34ea112c7570449011e023894c84471d5c14281968223061c4d7405f8eae065c4ec80df044625743ab800f13b2065c5bd849122ca298406589d3020e044408a89cf078e0274250801f029e017c88189db069a420c36a84ad096a183c7ec805a84471d5c11189d8823705642a0816b013a046a115c1170a8645fc3db42298a86045c91586c1230d04862c78211024108960088443032d088e0c0819684430d5c1a18962843b0ecc9c542178b36016a10ac54500b508460cb8461008a07ea107ca61013a21c40a741eb83d6069204cc0170085001e0038098840b001c24c409f800e027a101c007045d080600386e08233001c08c41f9800e1932030c00700c107d600382d0824b001c09241f3800e1d9a0f8c007078507be003822283db001c36c41eb800e087206bc00701ad079e00382168363001c0d841e3800e138a0efc007067d076600382a883af001c15c41d5800e0b5a0e7c00716e507260038a4a8387001c7e741bb800e2d1a0dbc00729b506d6003898e835f001c97441ab800e1b220d4c00705b9069e003823c834b001c5f941a1800e26b20cec0071371066600389b4832f001c4dd418b800e2fd20bcc00715b905ce0038af682e3001c579416f800e29320b3c00717ad055e003899282a7001c3b14151800e0f020a7c007077905360038b56828b001c55c4143800e300a0a0c00717f504f60038c048273001c6004133800e2f62098c007177104be25f857b04e10436050845681ab1e7c02d409b8136113402d40d3800e)) (q (ReplayFast.packedGroup 6 0x363a015c98700a611ec005802b0b2603c42f44053930e00ec33183f7001600ac025c593002b038c0e5400180020054015c47f0bc20c9a00ac00b00ae002c0008015009202bc765800100923b3c6ff8d2d010611f407d94a50bbe3b540258a39006e00ac6dc404b801602740f4404988fa175c1934015a3a6000600581e900a60054024804b000213ec04680a900b63b2c0018ecf0b8634b401c80d70f160d2447e84650992056c7698d45008607b42f788030d9a184a046c0d7001605940f44053802a0124025800109f6035c00580af02ca11ec257818f01ca0312025c00b196603bc13e4049802a002c65a853f130e02ba000c0150016000c02580d103d203bc29f8e531cee00543c5846501ae059400580a90092016c13f84c91da61744000404b802a035ca1c8473011901260578768802b002c20380ef091632041368015014202cc005401581ae09b4257801500b602a42038e5300960284640848b009200dc0b4845709710126005805b00de36e40298db9009237fc012826d00063d7c3d387ad1f861e440878a9502164d6c75b80f90bb21a3416a8ed30bea4ad40dc826f06363e4a00ac4071ca6012402580031bfe009413680a1082e005451c80371b72014c7af87af0efe495a029cdff061a058200ac0d704da12bc0508c8109161194239839d099209bc00084570ed20054777862905e6014a06cc565018d035e02b800a81a334b41238d268197115c39340c38582050a057c2c100be03bc6228c47015e11f42398003080e091c693808da62e0284046849e815f311402f80c50186117c05740c58006101c12394391a4d030e07d80f3294a312c2f1812e8167082414e81e8815f477406b40ad8a561c9a054cd2d015e3b3a04bc1530e0e1c9a04ac51709b21e74224407d8e3e1c6ca038213039a194c0a9406d82a61bb441f40599a9603ac67d4047802602740234057812e02ca029c1bb2716054c0ac94e8802b01640b9800b002a014c00d805700da050c1ad8d3a80b3002c02980a680af1d6c029805580160dd4008405380161184013c0cb00210056013805908c2005402a800b00a606a439f84eb03b606ac1c6802f00ae007c33b812715d5014e013805908c2005402a800b00fa13ac068805280fb01640b68016804f016423080d11fde0164017807d01221b0406d901b08c2009c331803d071e45949ad81b0804f18ac1c6802680fb118404085cb09ce099426a85f11d99016687c805700fa005402a81db012a00bca5080c3271640ec28090f900ae01f44eb801500aa002c13280ad01520162056cecf01d23642054c1f703ca394a02ccf0b1d7e078472e405580aa02a404a4055805e118402a863102a60204383862b0e4e05aca0a805880ab00bc02a80810c5637d402cc16b0cee02841c681ab04d9015637586ed0de611840178dc301220dec56191870cae015402c8b3b16c61ba40e1831517360eac7a7405d81c6365200ac015015a01740f4800a815f109c765405d815a385402e90f9012a015c03e825d0153111422394a1005e030c2cc938a80fb5284005802f018601f202ec461002a459470a800b09d603446be805301d61ff4766405383ba37fa00ac015015a027470a805313ae020c025805d19aa4b7430092c1043a41c41d994df2199014e00a80ad0016385423080af00a6034405480710189034600581c9019705fc00b40a981523b32062c46101b607aa057c0830096017466a910325b902a66ff8053044e077200ac00b013a00544eb805308c2220427540278cee05aa00ac0ad0016027470a80270f3a11fc01d8a3904c6005403e871f2699005626c858d02b205ac08987830029009e056800b013a3854054924f08fa02bc131802701de311438d80c502b24ed400a40c5801601f423081f90312072203ec10500f9009e054847d015e098c92780ad1c2a37fc6968ecb03361eb43c88cb31bfe11f404e871f0e36009c0b48eef092e0052013ced51d96009c6dc935b027e0c6408740af815a002c33181e3006e1c7c0b584fd26b605640b8817d14ed02a6056800b013a02a402d844d0bae02bc21881e3016719b476640af801602a402d844d0166112c2058409081a18b406c90cd22c202ba059c00b0a8a1534057c6931fe2072476640ad835609a2054d2bd012f03d40778d4a811b057401c815f07b5022e6a88f21084e3cca03acd1b1cc6109c73340639d9616dc76e405f889a018c02d404f818a0bb2023d33f02c5005613680ad0fb5002e090800b008e057c0b5804f1ede0b3c109826304d2414c07f80b300ea1aac17383ab065a16fc0cb80151962104c3fd805e80eb02344ed80750016013c0458d60811b011c005804f1ede09a40cb80971962023204bc0750a9e4e2a046c0470016057c0b5804f1ede098c82980ff01661c341678431011a4de4208807504261c5c294812b27150236023800b009e3dbc0af826310ad01d6023800b02be05ac0278f6f04c6414c07f80b3071a10c401b83a90a160344918837e809f011c1c6800b02be05ac01b870d00ea0f7482991bb046a096c02781970ea21a8c35387170dde199c658808d03e2142c05486591d4a430c1ae408d8d5616a426f81c6809f011c1c6800b02be01d41ee91bb13b6013c045c745008e10c43908361032d013e4ed804f036a01d4023800b02be0eec1c683dd2376) (q (ReplayFast.packedGroup 6 0xa7c0bc40218002002c002804128721e2c01a80c101de0082020c03d104e0004005800523a614fc2e589870a5603043ee8727242e0104264805b084e03bc0314041800a00043ee80c10016025c0778063084e442402d403d8142115c8e980ac804b1c94394870b0e1a14ac049402181c601e200ac44d00b6000400a80250042108c699824f1a2100861f38eda802b113402d8001004200f4214839b002900f61e2800080431084213802080730e2c83d803c804b38d41278ede803b2b2c3a48144801b002c00d81fb02ee0512002c09d000a01040d58025001a11842c381ab000a007407d819f006a00e4017835f1472151404a8f550e36167a01cc0fb033e00140208039011614ba01cc001009a113402d8e9d04920f5a01ac5e3064d007600280410bd20144053820b011a016c7f0801c801b06ac0028041001a0096019820d0416020c02d91d3014e261c00ec05700010036006865f003a198c51c862b0146003c0d5800b000a010401a80250bd201440538193041602346878fe101c6010a01ac1ab001606cc6cf81930416038c687402581f6067c00280410e360c9c2f184b1286606bc9bc401d8cbe002c0028041007200ec01b802f0bd205ac07d819f014a069c02688630085003600781ab000a01042c4801d0032009401a81b30bd203ec200819f064e1c6c0d38089009a178402d80490f464e2c006808527b601940008e9d05de1ba41c48202809305645d98328806b006401c878b246500760028033016a116c063400583560014024847d00320c9c00e81690bbe178401a846126564dda01ac0370bc211f421b84d1218e10245de811c803b001423e83270bbe17842f181a701f6493c02481ab006a10dc2688409177a0074a4191dd005e1894423851900f90076007938b07720ecc0a981d50f2a007201ac47d064e177c2f1840108c213f43ec881a800b00144c3800508f6197c01a81650096002a002c04f00160014019824b0032197c02e846103be072c0718593005e28e431580a3010e05aa02ec0050066197c00c824b009e069c0d584d50bf21624204805d02a60804a4191dd005e0f1c315940710f61c642f586fa80bb00cc2fc858904961c1c1dc94070ab64e2a002c00500631c1c05640058356082c106804f0a56438c04f80051f36054c23084c901c1001629587270e12013c04f8f6f21c606ac1058001034e001423093770062001e00382ec800b00e40d681ab041607fc0d3815309a6135405880b30a4e148c35f805d015e0bac00f8005271502ce0d5820d199e1564288938b015f0a5c8d4404f8e52013c00780ae809f013c23089510066166c1af40af8a560cca027c0012636013a053cea11e92093479340519cae17a2020c0a7015e069c2c38041095a1184059845b05be0004028804e8167010402d800b015e118400d806f034e12b486684b71856062c1ac8289014e06ac020805b0066083410584951a82108423f8d3c815f010402d800b09820042053c0410be2010402d800b097a118400580a7034902a61d781528083010425680830066027614481a68107261c04140418082002a046ce570eb9022ea52819f23f100b60ac858d02d600dc51c8329008e1c1c386802c8083069c256804122920cc2020c4ad013a12b404580410812077c046409d835602262048019064e175c2f0844d01120f1c9848a38811b092c2c484ad094a072c2b880e7280e00bc2c9408b85160a347b94041881216240d580830416083402085151fa5020e0d5820b041a113203ac4c700b501a6007813902ce05bc3ac813080cb154c842405f82fe002a02ec41100c901660a9802280af3a741268b771e85010e226805b1b3610a42108cfc805b04d40a7402b8842016a00aced9084e3b7a000c0010056005472b8059013a179c02e8043005a3e6c04b402d80ba005404e85e7000200ac72b805f034e01640018057035607fc0e9803900b61354269808b00ea00b423284830c6e0234041926901fe033467d405d802a00040158e5700be02742f3855500ba1194264805b005a023404184612761017601580150aaa00e400c805d08c20472016c02b0002005472b81ab03fe069c1378059000600b404e814b0bce074c005807500d2109c55886d71e45027681c8014811b01640018057000200540158e57035607fc0e98d491aa234ec6a68d531a02173431e86d70eee509430a408380b2000c02b8001002a00ac72b81ab03fe074c6a48d511a76346c6a68d531a6e0f8c2e6863d0c6e063436b810280bb1ae400a4059800200ac00a8e5700be178c23e832680af0094000402d9e163c1c5b88e5c802b000400a8025852e069a00ac0250002005414392fb0cf608ca012c00100b2005401580010356074c10380251a92342c6a88d3b1a3600b42ea81a7051633ec77e830d061e0bd46808d531a6e07041d39016804b000400580150056069c145805d034e0a2c005802501c635b2012c1ab03a6081c0d3826f0516015c02480030016028404192b50f6a1ea47af80e318ae31646c38025061e0bd401b8d971b0628e480b847306f9020e0718d72804b00946c68d731b0e35a42ea92b5061a4be202bc0570015005600081a7051e0054000805300b308640d540538bae00cc19340158002164c00581df002900ae0008053034e11ec005802b0516016402bc0f101c6) (ReplayFast.packedGroup 6 0xb000201c411f80010306002a000c0030002004400c800a8007000400782ed002a04cc002816d0006005c1db836905c633442c68707000e0024009806a80070154000c0050002011409e4001803a053400381a5000a2984083846100360bb4005801f00de00043a290972486050c0018141001a141c0a340018016001c0d28005003a053400f84bd002a04cc3828a61006e00041c68657020e10540c58783022605042be934107da3f7465786b10285007e00a81330e0a002c10a90df0b321d1403a84b3031500760028a61006e001c000838d0cae0694230801b05da005409983b909420ecc039813d02260da40c581410d6e1d6405d8745042d0056005800507520da40028015076204f42c186b7003a118486f8a61212e490c00d8215020e050c0ea8141024645a420d401d802200660c280ab00350056002816d002e006c0c28011075a0ec4530814d027a00dc35b8fdd027a00140b6801700361d140a18001002610c432b81a52592062c3c1811305da4d240a0400d897a0032009c0010719003629c80dc800b0014006846100be0042003c001086100160098011000a2aac0a282ed0706061c04c801a800b001c565800505d9001e00a87070002358c003875102f600fc0078abf00521c8c5628ac100b646242658322800b00641b48005158a004c007801127f62c9a009c4610019001600c80150002057c383858b0e56051426c86b31c3e001423092a701da14f400491350cfa1a942b187410ce20c44339801300f50016383858b02be387c00086b30022061c00d800524a60024352888280330eac00acacd002a1d14007909700390056055801b028a060c0c380b6801300042f29252800f00042844005804e002a001c36703ad00060048001000a001c017801500063aec3ad8019107e122c136806d0e321bbc35186e70d4e182c05084f10ec20e7451b849f019211e409b94270f2e024429084408033005400180071d7600041e8852b1ede006418b80d501a50066003852b0e4e04340038353000a0004004801500061d6c9c58ebb00162984181838b00721c3c843811905f20b040348125003500560038005002a3202001c00301420014003801909160e7400f8159075a127a00fc0070006000405080cb0d2a0024305874500ce002c15b846101b6033c374807f010213ac02d82bf06a20654281861110fa1efc0fe4019807a000a00ac0070ace02b2001c007000a09b4018800902a606ec00a801908c203dc0008007000a09b4230852500320f440018353097600bc530815907160c0c393870f082e40ec9a587090b8a1e2c363802d1f7e0abc0e982f91f1a17b430c884d10aa1a743458eb91ce6093475b4019800e00143c740158002001c002826d07a2002c16080c30156006c0a4838b02ee29840a240038fba000c76782471d2500260028025000f00040058005000e21b4625847d08ee002400a9317218632ec0758c50802b11f400592ab197a03ac6294009800200241e88007189621b423b847d0cc2191497d800b000a0b041d380150b0e4a7c0f392f4802b00040f1800b0582057c00286cb262e18841d790c318aa030c05581ce8013000400380a11896057c43684570a3e11dc856847f08fa198432292fb005e002c00280090582078c00a86cb262e01dc04a90c3075a07d40c58145017e316a00ac51d0b12036422481f525e9002600080070142312c0af886d08ee115c856847f08fa001419c83370012474c98b851d25ea11240154009812a002402d40078002001c3eb8032801315bc2b68cb71976108419b400780021f5c000802f0cbe18ac0b58a39000a090c38d8deb001e11842cd873c800300242c38019000e1c6c000846100920032000c019000e1c7c38d80090eb6161c010800100160014019847d08fe11dc97d8c4b002a4cac00f805b27da042498b82e50046081425b82c109d23092011ccbb049e31ea00fc00708fa45240044007803e00640108005107e1c64203848b0012161c000800b08c203c422e8473146e4c5c0ac8006803f0084002826d0142006441f871900121d6c1fb803b006e4ce403280b880330084002808f0012008400280230abe158409780330cbe006419384610bae177c3d2801f01a60544a018fdd0b36018200fca6121be00dc28a8047003d008e004870d0e46177c05e832680130084002800f006a37ac2af80230012333438687230bbe0a9419340358042000400280350e1a0104021804b08ca00cc330847d08fe11dc97d826f002a0ebc0a9804d009e4bd494f811f03cd013e365872f0c0217ec31081e318de0d1419c8cbb19120c84663404d82be00d2025c3270bae178402592fb002a4774054404b864e17842eb809b086e45748ee854d02a60ec49c540438b5a19741934041806a0084002848b04da32040aa8021000a09b4640848b006a1c34007850500824c5c0af8479002a11cc8ee83af00b10106640848b04da14141d781c2806b008400280350e161c6c0494035804200140208c4b00a600d2020c0010016122c1368c81080e024c05082e11dde127c0e280ef02b2095437483130fdd00d60108001000a1c7c6258c6d0066213ca03865f0aae1004193803b0136477421b915d02a615349c583b9076e06fc0e8922310ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35473 : (runProg 6 (evenMask 217) (s35473,get4 s35473 0) p35473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h72 h78 h81 h90 h92 h94 h95 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨Z1780,Z5782,Z1780,Z1780⟩,⟨(R u113 Z2605 113),Z7428,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z176,Z3864,Z176,Z176⟩,⟨Z1164,Z5211,Z1164,Z1164⟩,⟨(R Z1990 u110 110),Z6336,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2836 u120 120),Z7575,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4500 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,(R (R Z5399 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u43 Z2212 43),(R Z6755 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,Z7720,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4813 u72 72) u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1517 u94 94),(R Z5601 u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7115,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1044,Z4970,Z1044,Z1044⟩,⟨Z1849,(R (R Z5834 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2663,(R Z7452 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4000 u72 72) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u95 Z1188 95),(R (R Z5254 u56 56) u120 120),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2041,Z6428,Z2041,Z2041⟩,⟨(R Z2972 u62 62),Z7618,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4680 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1374,Z5455,Z1374,Z1374⟩,⟨(R u107 Z2237 107),Z6805,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7779 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z921,(R (R Z4837 u72 72) u90 90),Z921,Z921⟩,⟨(R u95 Z1606 95),(R (R (R Z5634 u56 56) u90 90) u120 120),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u49 Z2490 49),Z7189,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z5004,Z1095,Z1095⟩,⟨Z1879,Z5982,Z1879,Z1879⟩,⟨(R u113 Z2712 113),Z7483,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z310,Z4120,Z310,Z310⟩,⟨Z1215,(R (R Z5294 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2067,Z6476,Z2067,Z2067⟩,⟨(R u107 Z3037 107),(R Z7647 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4746 u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,(R Z5509 u90 90),Z1419,Z1419⟩,⟨(R u107 Z2271 107),(R Z6843 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u95 Z3255 95),(R Z7796 u94 94),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z970,(R Z4871 u72 72),Z970,Z970⟩,⟨(R u95 Z1622 95),Z5682,(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨Z2522,Z7242,Z2522,Z2522⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5042,Z1128,Z1128⟩,⟨(R u109 Z1931 109),Z6182,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2777 126),(R Z7530 u92 92),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z352,(R (R Z4356 u56 56) u120 120),Z352,Z352⟩,⟨Z1254,(R Z5347 u90 90),Z1254,Z1254⟩,⟨Z2155,(R Z6585 u94 94),Z2155,Z2155⟩,⟨Z3076,Z7674,Z3076,Z3076⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4786 u72 72) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1437,(R (R Z5568 u56 56) u120 120),Z1437,Z1437⟩,⟨(R u45 Z2311 45),Z6871,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3309⟩,⟨⟨Z996,Z4922,Z996,Z996⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5733,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2554 113),(R Z7401 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z4951,Z1025,Z1025⟩,⟨(R u107 Z1815 107),(R (R Z5798 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z7433,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,Z3880,Z183,Z183⟩,⟨(R u95 Z1176 95),Z5216,(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z2017,Z6354,Z2017,Z2017⟩,⟨Z2893,(R (R Z7588 u92 92) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z475,Z4560,Z475,Z475⟩,⟨Z1319,(R (R Z5414 u56 56) u120 120),Z1319,Z1319⟩,⟨(R u43 Z2224 43),Z6781,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7735 u92 92) u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4821 u72 72),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1530,(R Z5610 u90 90),Z1530,Z1530⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7131 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,Z4976,Z1064,Z1064⟩,⟨Z1856,Z5844,Z1856,Z1856⟩,⟨Z2674,(R Z7457 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z233 65),(R Z4032 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u95 Z1192 95),Z5263,(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2047,Z6442,Z2047,Z2047⟩,⟨(R u126 Z2984 126),Z7623,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4708,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u95 Z1397 95),Z5478,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7783 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z932 u81 81),(R (R (R Z4845 u56 56) u72 72) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u95 Z1610 95),(R Z5640 u90 90),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u49 Z2505 49),(R Z7193 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1100,Z5012,Z1100,Z1100⟩,⟨Z1884,Z6006,Z1884,Z1884⟩,⟨(R u113 Z2719 113),Z7489,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z4208,Z340,Z340⟩,⟨(R Z1224 u56 56),Z5304,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2086,Z6486,Z2086,Z2086⟩,⟨(R u107 Z3045 107),(R Z7651 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z593,(R Z4769 u72 72),Z593,Z593⟩,⟨Z1424,(R (R (R Z5517 u56 56) u90 90) u120 120),Z1424,Z1424⟩,⟨(R u107 Z2275 107),(R Z6849 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3271,Z7833,Z3271,Z3271⟩⟩,⟨⟨(R Z983 u81 81),(R Z4878 u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1636,(R (R Z5698 u56 56) u120 120),Z1636,Z1636⟩,⟨(R u49 Z2526 49),(R Z7251 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3525⟩⟩,⟨⟨⟨Z148,Z3825,Z148,Z148⟩,⟨(R u70 Z1137 70),Z5048,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1965 u6 6),(R Z6200 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2787,(R Z7535 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z361 16),(R Z4424 u90 90),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5358,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2176,(R Z6590 u94 94),Z2176,Z2176⟩,⟨Z3080,Z7684,Z3080,Z3080⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4795 u56 56) u72 72) u120 120),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1483,Z5580,Z1483,Z1483⟩,⟨(R u109 Z2321 109),(R Z7044 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩,⟨⟨Z1000,Z4929,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5747 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),Z7410,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,Z4956,Z1034,Z1034⟩,⟨(R u107 Z1828 107),(R (R Z5811 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,Z7441,Z2648,Z2648⟩⟩,⟨⟨(R Z190 u72 72),Z3884,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1180,Z5225,Z1180,Z1180⟩,⟨Z2022,Z6402,Z2022,Z2022⟩,⟨(R u113 Z2937 113),(R Z7599 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4588,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1323,(R Z5434 u90 90),Z1323,Z1323⟩,⟨(R u107 Z2228 107),Z6788,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),(R (R Z7739 u92 92) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4827 u72 72) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5614 u90 90),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u16 Z2455 16),(R Z7140 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R (R (R Z4987 u56 56) u90 90) u120 120),Z1070,Z1070⟩,⟨Z1863,(R (R Z5857 u56 56) u120 120),Z1863,Z1863⟩,⟨(R Z2679 u120 120),Z7468,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4048 u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1201,Z5269,Z1201,Z1201⟩,⟨Z2051,(R Z6456 u92 92),Z2051,Z2051⟩,⟨(R u43 Z3005 43),Z7629,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4734 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u95 Z1403 95),(R (R Z5490 u56 56) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u43 Z2245 43),Z6823,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3235 u31 31),(R Z7787 u94 94),(R Z3235 u31 31),(R Z3235 u31 31)⟩⟩,⟨⟨Z941,(R (R (R Z4855 u56 56) u72 72) u120 120),Z941,Z941⟩,⟨(R u95 Z1614 95),(R (R (R Z5647 u56 56) u90 90) u120 120),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u113 Z2509 113),Z7215,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,Z5018,Z1108,Z1108⟩,⟨Z1888,Z6122,Z1888,Z1888⟩,⟨Z2734,Z7501,Z2734,Z2734⟩⟩,⟨⟨Z344,Z4236,Z344,Z344⟩,⟨Z1229,(R Z5327 u90 90),Z1229,Z1229⟩,⟨(R (R Z2099 u72 72) u120 120),Z6530,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z3061,(R Z7656 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R Z615 u92 92),(R Z4775 u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1428,(R (R Z5538 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u45 Z2297 45),(R Z6853 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z988 u81 81),(R Z4889 u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1640,Z5708,Z1640,Z1640⟩,⟨(R u49 Z2530 49),(R Z7260 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3546⟩⟩,⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨Z1149,(R Z5195 u90 90),Z1149,Z1149⟩,⟨Z1972,Z6304,Z1972,Z1972⟩,⟨Z2827,Z7556,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z371 16),(R Z4440 u90 90),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1306 u81 81),Z5375,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2195,(R Z6598 u94 94),Z2195,Z2195⟩,⟨Z3092,(R Z7695 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u95 Z764 95),(R (R Z4800 u72 72) u90 90),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R Z1490 u31 31),(R Z5587 u90 90),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u109 Z2325 109),Z7078,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨Z1004,Z4934,Z1004,Z1004⟩,⟨Z1755,Z5763,Z1755,Z1755⟩,⟨(R u49 Z2577 49),Z7417,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),(R (R Z4962 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1840,(R (R Z5824 u56 56) u120 120),Z1840,Z1840⟩,⟨Z2652,(R Z7447 u92 92),Z2652,Z2652⟩⟩,⟨⟨Z194,(R Z3976 u72 72),Z194,Z194⟩,⟨Z1184,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1184,Z1184⟩,⟨Z2029,(R Z6414 u94 94),Z2029,Z2029⟩,⟨Z2956,(R Z7603 u94 94),Z2956,Z2956⟩⟩,⟨⟨Z500,(R (R Z4636 u56 56) u120 120),Z500,Z500⟩,⟨Z1327,(R Z5442 u90 90),Z1327,Z1327⟩,⟨(R u107 Z2233 107),(R Z6796 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3185 126),(R Z7764 u92 92),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z905,(R (R Z4831 u72 72) u90 90),Z905,Z905⟩,⟨(R u95 Z1602 95),(R (R (R Z5621 u56 56) u90 90) u120 120),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7144 u94 94),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3756,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1090 u81 81),(R (R Z4998 u56 56) u120 120),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1875,(R (R Z5865 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7477,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4104,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1207,(R (R Z5273 u56 56) u120 120),Z1207,Z1207⟩,⟨Z2058,Z6468,Z2058,Z2058⟩,⟨(R u107 Z3028 107),Z7639,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z559,(R (R Z4738 u72 72) u90 90),Z559,Z559⟩,⟨Z1415,(R (R Z5499 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u43 Z2251 43),Z6833,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u95 Z3244 95),(R Z7791 u94 94),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨Z960,(R Z4863 u72 72),Z960,Z960⟩,⟨(R u95 Z1618 95),Z5667,(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u113 Z2515 113),(R Z7229 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1122,Z5028,Z1122,Z1122⟩,⟨(R u45 Z1899 45),(R Z6136 u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2759 u62 62),Z7508,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z348 u72 72),Z4280,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5336 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6568 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3070,Z7667,Z3070,Z3070⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1432,Z5548,Z1432,Z1432⟩,⟨(R u45 Z2306 45),Z6864,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3300⟩,⟨⟨Z992,(R Z4897 u72 72),Z992,Z992⟩,⟨(R u16 Z1644 16),(R (R Z5713 u56 56) u120 120),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2550 113),(R Z7264 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3574⟩⟩,⟨⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z1155,Z5203,Z1155,Z1155⟩,⟨Z1981,(R Z6316 u94 94),Z1981,Z1981⟩,⟨Z2832,Z7571,Z2832,Z2832⟩⟩,⟨⟨Z406,(R Z4460 u90 90),Z406,Z406⟩,⟨Z1311,(R (R Z5386 u56 56) u120 120),Z1311,Z1311⟩,⟨(R Z2203 u110 110),(R Z6738 u92 92),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3101 u92 92),(R Z7701 u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4805 u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1506 95),(R Z5593 u90 90),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2330 45),(R Z7098 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩,⟨⟨Z1008,Z4942,Z1008,Z1008⟩,⟨Z1772,Z5774,Z1772,Z1772⟩,⟨(R u49 Z2591 49),Z7422,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,Z4947,Z1019,Z1019⟩,⟨Z1781,(R (R Z5783 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2612 113),Z7429,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z177,Z3866,Z177,Z177⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨Z1996,Z6346,Z1996,Z1996⟩,⟨(R Z2837 u120 120),Z7576,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4516,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1316,(R (R Z5404 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u43 Z2213 43),Z6758,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3117 45),Z7722,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4816 u72 72),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1520,(R Z5603 u90 90),Z1520,Z1520⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7119 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1050,Z4971,Z1050,Z1050⟩,⟨Z1850,Z5836,Z1850,Z1850⟩,⟨Z2664,(R Z7454 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4004 u72 72),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u95 Z1189 95),Z5259,(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2043,Z6430,Z2043,Z2043⟩,⟨(R u126 Z2973 126),Z7619,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4692,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1381 u31 31),(R (R Z5460 u56 56) u120 120),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2238 107),Z6806,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7780 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z922,(R Z4838 u72 72),Z922,Z922⟩,⟨(R u95 Z1607 95),(R Z5635 u90 90),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u49 Z2491 49),Z7190,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1096,Z5006,Z1096,Z1096⟩,⟨Z1880,Z5984,Z1880,Z1880⟩,⟨(R u113 Z2713 113),Z7484,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z4192,Z320,Z320⟩,⟨Z1218,Z5298,Z1218,Z1218⟩,⟨Z2076,Z6478,Z2076,Z2076⟩,⟨(R u107 Z3041 107),(R Z7648 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z579,(R (R (R Z4747 u56 56) u72 72) u120 120),Z579,Z579⟩,⟨Z1420,(R Z5510 u90 90),Z1420,Z1420⟩,⟨(R u107 Z2272 107),(R Z6844 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3258,Z7819,Z3258,Z3258⟩⟩,⟨⟨Z971,(R (R (R Z4872 u56 56) u72 72) u120 120),Z971,Z971⟩,⟨(R u95 Z1623 95),(R (R Z5683 u56 56) u120 120),(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R u49 Z2523 49),Z7246,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1131 70),(R (R Z5043 u56 56) u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1939,Z6186,Z1939,Z1939⟩,⟨(R u126 Z2778 126),(R Z7532 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u16 Z358 16),Z4368,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1255,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1255,Z1255⟩,⟨Z2172,(R Z6586 u94 94),Z2172,Z2172⟩,⟨Z3077,Z7678,Z3077,Z3077⟩⟩,⟨⟨(R u109 Z659 109),(R Z4787 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1439,(R (R Z5573 u56 56) u120 120),Z1439,Z1439⟩,⟨(R u45 Z2312 45),Z6872,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3315 u120 120)⟩,⟨⟨Z997,Z4926,Z997,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5739 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7402 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,(R Z4953 u90 90),Z1027,Z1027⟩,⟨(R u107 Z1818 107),Z5802,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z7434 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z187,Z3881,Z187,Z187⟩,⟨Z1177,(R (R Z5218 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2018,(R Z6366 u94 94),Z2018,Z2018⟩,⟨(R u49 Z2902 49),(R Z7593 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z480 u14 14),Z4572,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1320,Z5416,Z1320,Z1320⟩,⟨(R u43 Z2225 43),(R Z6784 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7736 u92 92) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1540 u14 14),(R Z5611 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7134 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z4979 u90 90),Z1065,Z1065⟩,⟨Z1858,(R (R Z5847 u56 56) u120 120),Z1858,Z1858⟩,⟨(R Z2675 u120 120),(R Z7458 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4035 u56 56) u72 72) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1193,(R (R Z5264 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2048,Z6446,Z2048,Z2048⟩,⟨(R u126 Z2989 126),Z7626,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4712 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u95 Z1398 95),Z5480,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3211,(R Z7784 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z4848 u72 72),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u95 Z1611 95),(R Z5642 u90 90),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u113 Z2506 113),Z7196,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z5013,Z1102,Z1102⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z7492 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,Z4212,Z341,Z341⟩,⟨(R Z1226 u56 56),(R (R Z5307 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z2096 u120 120),Z6490,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3047,(R Z7653 u94 94),Z3047,Z3047⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4771 u72 72) u90 90),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1425,(R Z5518 u90 90),Z1425,Z1425⟩,⟨(R u107 Z2276 107),(R Z6850 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3274,Z7836,Z3274,Z3274⟩⟩,⟨⟨(R Z984 u81 81),(R (R (R Z4879 u56 56) u72 72) u120 120),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u16 Z1637 16),Z5699,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2527 49),(R Z7255 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3528⟩⟩,⟨⟨⟨Z154,Z3830,Z154,Z154⟩,⟨(R u70 Z1140 70),(R (R Z5051 u56 56) u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1967 u6 6),Z6298,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2807,(R Z7536 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z362 16),(R Z4428 u90 90),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5368,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2177,(R Z6592 u94 94),Z2177,Z2177⟩,⟨Z3083,(R (R Z7688 u92 92) u94 94),Z3083,Z3083⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4796 u72 72),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R Z1487 u31 31),(R (R Z5581 u56 56) u120 120),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u109 Z2322 109),Z7069,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨Z1001,Z4931,Z1001,Z1001⟩,⟨Z1731,(R (R Z5749 u56 56) u120 120),Z1731,Z1731⟩,⟨Z2574,Z7411,Z2574,Z2574⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u92 92),Z4957,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1830 107),(R (R Z5813 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2649 u56 56),Z7442,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z191,Z3885,Z191,Z191⟩,⟨Z1181,(R (R Z5231 u56 56) u120 120),Z1181,Z1181⟩,⟨Z2023,Z6404,Z2023,Z2023⟩,⟨Z2942,(R Z7600 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4608 u56 56) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1324,(R Z5435 u90 90),Z1324,Z1324⟩,⟨(R u107 Z2229 107),Z6789,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),(R (R Z7740 u92 92) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z883,(R (R Z4828 u72 72) u90 90),Z883,Z883⟩,⟨(R u95 Z1599 95),(R Z5616 u90 90),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨Z2456,(R Z7141 u94 94),Z2456,Z2456⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z4988 u90 90),Z1076,Z1076⟩,⟨Z1866,(R (R Z5859 u56 56) u120 120),Z1866,Z1866⟩,⟨(R Z2680 u120 120),Z7469,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4056,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1203,Z5270,Z1203,Z1203⟩,⟨Z2053,(R Z6458 u94 94),Z2053,Z2053⟩,⟨(R u43 Z3009 43),Z7631,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4735 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u95 Z1404 95),Z5491,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 Z2247 43),Z6824,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3236 u31 31),(R Z7788 u94 94),(R Z3236 u31 31),(R Z3236 u31 31)⟩⟩,⟨⟨Z957,(R Z4859 u72 72),Z957,Z957⟩,⟨(R u95 Z1615 95),(R (R (R Z5649 u56 56) u90 90) u120 120),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u113 Z2511 113),(R Z7218 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1110,Z5024,Z1110,Z1110⟩,⟨Z1889,Z6124,Z1889,Z1889⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7503 u94 94),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z345,(R (R Z4240 u56 56) u120 120),Z345,Z345⟩,⟨Z1232,Z5330,Z1232,Z1232⟩,⟨(R (R Z2100 u72 72) u120 120),Z6532,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z3063,(R Z7657 u94 94),Z3063,Z3063⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4776 u72 72),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1429,Z5544,Z1429,Z1429⟩,⟨(R u45 Z2299 45),(R Z6854 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 Z3293 126)⟩,⟨⟨Z989,(R (R (R Z4890 u56 56) u72 72) u120 120),Z989,Z989⟩,⟨(R u16 Z1641 16),Z5709,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2531 49),(R Z7261 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3547⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1151,Z5198,Z1151,Z1151⟩,⟨(R u70 Z1973 70),(R Z6310 u92 92),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2828,Z7567,Z2828,Z2828⟩⟩,⟨⟨Z372,(R Z4448 u90 90),Z372,Z372⟩,⟨Z1308,Z5376,Z1308,Z1308⟩,⟨Z2197,(R Z6599 u94 94),Z2197,Z2197⟩,⟨Z3095,(R Z7696 u92 92),Z3095,Z3095⟩⟩,⟨⟨(R u95 Z767 95),(R Z4801 u72 72),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1503 95),(R Z5588 u90 90),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2326 109),(R Z7086 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3326⟩,⟨⟨Z1005,Z4938,Z1005,Z1005⟩,⟨Z1756,(R (R Z5764 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7418,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1040 u92 92),Z4963,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1841,(R (R Z5828 u56 56) u120 120),Z1841,Z1841⟩,⟨(R Z2653 u56 56),(R Z7449 u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3984 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u95 Z1185 95),(R Z5244 u90 90),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2032,(R Z6416 u94 94),Z2032,Z2032⟩,⟨Z2962,(R Z7604 u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u78 Z503 78),Z4648,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1360,Z5445,Z1360,Z1360⟩,⟨(R u107 Z2234 107),(R Z6797 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3186 126),(R Z7776 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z906,(R (R Z4833 u72 72) u90 90),Z906,Z906⟩,⟨(R u95 Z1603 95),(R Z5622 u90 90),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7152,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1091 u81 81),Z4999,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1876,Z5867,Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7478,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,(R (R Z4105 u56 56) u120 120),Z300,Z300⟩,⟨Z1209,Z5274,Z1209,Z1209⟩,⟨Z2060,Z6470,Z2060,Z2060⟩,⟨(R u107 Z3031 107),Z7641,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z565,(R Z4740 u72 72),Z565,Z565⟩,⟨Z1416,(R (R Z5503 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u43 Z2252 43),(R (R Z6839 u92 92) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u95 Z3246 95),(R Z7792 u94 94),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨Z967,(R (R (R Z4864 u56 56) u72 72) u120 120),Z967,Z967⟩,⟨(R u95 Z1619 95),(R (R Z5668 u56 56) u120 120),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u113 Z2516 113),Z7234,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1124 70),Z5031,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1918 109),Z6146,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7512 u92 92),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4300 u56 56) u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5341 u90 90),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6574 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3073,Z7668,Z3073,Z3073⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4781 u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1433,Z5550,Z1433,Z1433⟩,⟨(R u45 Z2307 45),Z6868,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 Z3302 126)⟩,⟨⟨Z993,(R (R (R Z4898 u56 56) u72 72) u120 120),Z993,Z993⟩,⟨(R u16 Z1645 16),(R (R Z5721 u56 56) u120 120),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2551 113),Z7281,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩⟩,⟨⟨⟨Z166,Z3861,Z166,Z166⟩,⟨Z1158,(R (R Z5204 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u70 Z1982 70),Z6326,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2833,Z7572,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z414 1),(R Z4468 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1312,Z5387,Z1312,Z1312⟩,⟨(R Z2204 u110 110),(R Z6739 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3102 u92 92),(R Z7702 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1507 95),(R (R (R Z5594 u56 56) u90 90) u120 120),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2331 45),Z7103,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩,⟨⟨Z1009,Z4943,Z1009,Z1009⟩,⟨Z1775,(R (R Z5775 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2602 113),Z7423,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R (R Z4948 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1782,(R (R Z5785 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2613 113),Z7430,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨(R Z1172 u31 31),Z5214,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2006,Z6348,Z2006,Z2006⟩,⟨(R Z2838 u120 120),Z7577,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z455,Z4536,Z455,Z455⟩,⟨Z1317,(R (R Z5408 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u43 Z2222 43),Z6779,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),Z7732,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4817 u72 72),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1521,(R (R (R Z5604 u56 56) u90 90) u120 120),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7125,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1062,Z4974,Z1062,Z1062⟩,⟨Z1851,(R (R Z5839 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2669,(R Z7455 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z231 65),(R Z4012 u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1190,Z5260,Z1190,Z1190⟩,⟨Z2044,Z6434,Z2044,Z2044⟩,⟨(R u126 Z2978 126),Z7620,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4696 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1382 u31 31),(R (R Z5469 u56 56) u120 120),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2239 107),(R Z6808 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7781 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z4839 u72 72),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u95 Z1608 95),(R Z5637 u90 90),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u49 Z2495 49),Z7191,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1097,Z5007,Z1097,Z1097⟩,⟨Z1882,(R Z5994 u94 94),Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7485,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z323,Z4196,Z323,Z323⟩,⟨Z1222,(R (R Z5299 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2077,Z6480,Z2077,Z2077⟩,⟨(R u107 Z3042 107),(R Z7649 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4748 u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,(R Z5511 u90 90),Z1421,Z1421⟩,⟨(R u107 Z2273 107),(R Z6845 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3264,Z7822,Z3264,Z3264⟩⟩,⟨⟨Z979,(R Z4873 u72 72),Z979,Z979⟩,⟨(R u95 Z1624 95),(R (R Z5689 u56 56) u120 120),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u49 Z2524 49),Z7247,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩⟩,⟨⟨⟨Z139,Z3821,Z139,Z139⟩,⟨(R u70 Z1133 70),Z5044,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1943,(R Z6196 u92 92),Z1943,Z1943⟩,⟨(R u126 Z2780 126),(R Z7533 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z359,(R Z4372 u90 90),Z359,Z359⟩,⟨Z1266,(R Z5349 u90 90),Z1266,Z1266⟩,⟨Z2173,(R Z6587 u94 94),Z2173,Z2173⟩,⟨Z3078,Z7682,Z3078,Z3078⟩⟩,⟨⟨(R u109 Z660 109),(R Z4789 u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,(R (R Z5577 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u109 Z2319 109),Z6873,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3317⟩,⟨⟨Z998,Z4927,Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5743 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),Z7405,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1028,Z4954,Z1028,Z1028⟩,⟨(R u107 Z1819 107),(R (R Z5803 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R Z7435 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z188 u72 72),Z3882,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1178,Z5219,Z1178,Z1178⟩,⟨Z2020,(R Z6368 u94 94),Z2020,Z2020⟩,⟨(R u113 Z2928 113),(R Z7596 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4576 u56 56) u120 120),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1321,(R (R Z5427 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u107 Z2226 107),Z6786,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7737 u92 92) u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4823 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1541 u62 62),(R Z5612 u90 90),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7138 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R Z4981 u90 90),Z1067,Z1067⟩,⟨Z1859,(R (R Z5849 u56 56) u120 120),Z1859,Z1859⟩,⟨(R Z2676 u120 120),(R Z7459 u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4036 u56 56) u72 72) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u95 Z1194 95),Z5265,(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2049,Z6448,Z2049,Z2049⟩,⟨(R Z2996 u90 90),Z7627,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4720 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u95 Z1399 95),(R (R Z5484 u56 56) u120 120),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u43 Z2243 43),(R Z6820 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3232,(R Z7785 u94 94),Z3232,Z3232⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z4849 u72 72),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u95 Z1612 95),(R (R (R Z5643 u56 56) u90 90) u120 120),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u113 Z2507 113),Z7200,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1104,Z5016,Z1104,Z1104⟩,⟨Z1886,Z6014,Z1886,Z1886⟩,⟨(R u113 Z2725 113),Z7495,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z342,Z4216,Z342,Z342⟩,⟨(R Z1227 u56 56),(R (R Z5309 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2097 u72 72),Z6492,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z3052,(R Z7654 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z613 u80 80),(R Z4773 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1426,(R Z5520 u90 90),Z1426,Z1426⟩,⟨(R u107 Z2277 107),(R Z6851 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3283⟩,⟨⟨(R Z985 u81 81),(R (R (R Z4885 u56 56) u72 72) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1638,(R (R Z5702 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u49 Z2528 49),(R Z7258 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3540⟩⟩,⟨⟨⟨Z158,Z3843,Z158,Z158⟩,⟨(R Z1143 u94 94),(R (R Z5053 u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1969 u6 6),Z6300,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2809 u56 56),(R Z7538 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z363,(R Z4432 u90 90),Z363,Z363⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5369 u56 56) u120 120),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2178,(R Z6594 u94 94),Z2178,Z2178⟩,⟨Z3089,(R Z7691 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z724,(R Z4798 u72 72),Z724,Z724⟩,⟨(R Z1488 u31 31),(R (R Z5583 u56 56) u120 120),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u109 Z2323 109),(R Z7073 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨Z1002,Z4932,Z1002,Z1002⟩,⟨Z1742,Z5756,Z1742,Z1742⟩,⟨Z2575,(R Z7413 u92 92),Z2575,Z2575⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u92 92),Z4958,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1833,Z5815,Z1833,Z1833⟩,⟨(R Z2650 u56 56),Z7443,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3886,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u95 Z1182 95),(R Z5237 u90 90),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2025,Z6406,Z2025,Z2025⟩,⟨Z2946,(R Z7601 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z496 78),Z4620,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1325,(R (R (R Z5439 u56 56) u90 90) u120 120),Z1325,Z1325⟩,⟨(R u107 Z2230 107),Z6792,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),(R Z7754 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z894,(R (R Z4829 u72 72) u90 90),Z894,Z894⟩,⟨(R u95 Z1600 95),(R Z5617 u90 90),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2478,(R Z7142 u94 94),Z2478,Z2478⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z4992,Z1077,Z1077⟩,⟨Z1869,Z5861,Z1869,Z1869⟩,⟨Z2681,Z7474,Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4060,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1204,Z5271,Z1204,Z1204⟩,⟨Z2054,(R Z6460 u94 94),Z2054,Z2054⟩,⟨(R u43 Z3015 43),(R Z7633 u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4736 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1410 u92 92),Z5493,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2248 43),Z6825,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3237 u31 31),(R Z7789 u94 94),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z958,(R Z4860 u72 72),Z958,Z958⟩,⟨(R u95 Z1616 95),(R Z5651 u90 90),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u113 Z2512 113),Z7227,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,(R (R Z5025 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1890,(R Z6130 u92 92),Z1890,Z1890⟩,⟨(R (R Z2756 u56 56) u62 62),Z7506,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z346,Z4244,Z346,Z346⟩,⟨Z1238,Z5331,Z1238,Z1238⟩,⟨(R (R Z2101 u72 72) u120 120),(R (R Z6536 u92 92) u94 94),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z3065,(R Z7658 u94 94),Z3065,Z3065⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4778 u72 72),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1430,Z5546,Z1430,Z1430⟩,⟨(R u45 Z2300 45),(R Z6855 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 Z3294 126)⟩,⟨⟨Z990,(R (R (R Z4894 u56 56) u72 72) u120 120),Z990,Z990⟩,⟨(R u16 Z1642 16),Z5711,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2532 49),(R Z7262 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3551⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨Z1152,Z5199,Z1152,Z1152⟩,⟨(R u70 Z1976 70),(R Z6312 u92 92),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2830,(R Z7568 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z373 16),(R Z4452 u90 90),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1309,Z5377,Z1309,Z1309⟩,⟨Z2201,(R Z6600 u94 94),Z2201,Z2201⟩,⟨Z3099,(R Z7699 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z772 u80 80),(R Z4802 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1504 95),(R Z5589 u90 90),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2327 109),Z7092,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3328⟩,⟨⟨Z1006,(R Z4939 u90 90),Z1006,Z1006⟩,⟨Z1768,(R (R Z5770 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z7419,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u92 92),Z4965,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1843,Z5829,Z1843,Z1843⟩,⟨(R Z2654 u56 56),(R Z7450 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z3988 u72 72),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1186,Z5248,Z1186,Z1186⟩,⟨Z2035,Z6422,Z2035,Z2035⟩,⟨(R Z2968 u62 62),Z7612,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4660 u56 56) u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1362,(R (R Z5450 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u107 Z2235 107),Z6800,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3189 126),(R Z7777 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z907,(R (R (R (R Z4834 u56 56) u72 72) u90 90) u120 120),Z907,Z907⟩,⟨(R u95 Z1604 95),(R (R (R Z5628 u56 56) u90 90) u120 120),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R (R Z2485 u80 80) u110 110),Z7158,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1093 u81 81),Z5002,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1877,(R (R Z5870 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u49 Z2700 49),Z7479,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z308,(R (R Z4107 u56 56) u120 120),Z308,Z308⟩,⟨Z1212,(R (R Z5281 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2062,Z6472,Z2062,Z2062⟩,⟨(R u107 Z3033 107),Z7642,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z567,(R Z4741 u72 72),Z567,Z567⟩,⟨Z1417,(R (R Z5505 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u107 Z2269 107),(R Z6841 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u95 Z3250 95),(R Z7793 u94 94),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨Z968,(R Z4865 u72 72),Z968,Z968⟩,⟨(R u95 Z1620 95),Z5669,(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u113 Z2518 113),(R Z7238 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1125,(R (R Z5032 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u109 Z1924 109),Z6148,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 Z2768 126),(R (R Z7522 u92 92) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z350 u72 72),Z4336,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5342 u90 90),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6578 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3074,Z7669,Z3074,Z3074⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4783 u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1434,(R (R Z5555 u56 56) u120 120),Z1434,Z1434⟩,⟨(R u45 Z2308 45),Z6869,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 Z3303 126)⟩,⟨⟨Z994,(R (R (R Z4900 u56 56) u72 72) u120 120),Z994,Z994⟩,⟨(R Z1647 u31 31),(R (R Z5728 u56 56) u120 120),(R Z1647 u31 31),(R Z1647 u31 31)⟩,⟨(R u113 Z2552 113),Z7398,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3578⟩⟩,⟨⟨⟨Z167,Z3862,Z167,Z167⟩,⟨Z1160,(R Z5209 u90 90),Z1160,Z1160⟩,⟨(R u70 Z1985 70),Z6328,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2834 u120 120),Z7573,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4476,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1313,Z5389,Z1313,Z1313⟩,⟨(R Z2206 u110 110),Z6741,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3103 u92 92),(R Z7703 u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4810 u72 72),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1509,(R Z5595 u90 90),Z1509,Z1509⟩,⟨(R u45 Z2334 45),(R Z7109 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨Z1015,Z4944,Z1015,Z1015⟩,⟨Z1778,(R (R Z5779 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2603 113),(R Z7424 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3652,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1022,Z4949,Z1022,Z1022⟩,⟨(R u43 Z1789 43),(R (R Z5792 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z7432,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1175,Z5215,Z1175,Z1175⟩,⟨Z2012,Z6350,Z2012,Z2012⟩,⟨Z2839,(R Z7579 u94 94),Z2839,Z2839⟩⟩,⟨⟨Z459,(R (R Z4540 u56 56) u120 120),Z459,Z459⟩,⟨Z1318,(R (R Z5412 u56 56) u120 120),Z1318,Z1318⟩,⟨(R u43 Z2223 43),Z6780,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7734 u92 92) u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4818 u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1524,(R Z5608 u90 90),Z1524,Z1524⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7128 u92 92) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R (R Z4975 u56 56) u120 120),Z1063,Z1063⟩,⟨Z1853,(R (R Z5843 u56 56) u120 120),Z1853,Z1853⟩,⟨Z2670,(R Z7456 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),(R Z4020 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u95 Z1191 95),Z5262,(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2046,Z6438,Z2046,Z2046⟩,⟨(R u126 Z2983 126),Z7622,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4700,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1383 u31 31),(R (R Z5477 u56 56) u120 120),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2240 107),(R Z6809 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7782 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z4844 u72 72),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u95 Z1609 95),(R (R (R Z5639 u56 56) u90 90) u120 120),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u49 Z2499 49),(R Z7192 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1099,(R (R Z5008 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1883,(R Z5996 u94 94),Z1883,Z1883⟩,⟨(R u113 Z2718 113),Z7488,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z326,(R Z4204 u90 90),Z326,Z326⟩,⟨(R Z1223 u56 56),(R (R Z5303 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2080,Z6482,Z2080,Z2080⟩,⟨(R u107 Z3044 107),(R Z7650 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z589,(R Z4768 u72 72),Z589,Z589⟩,⟨Z1423,(R Z5515 u90 90),Z1423,Z1423⟩,⟨(R u107 Z2274 107),(R Z6847 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3270,Z7826,Z3270,Z3270⟩⟩,⟨⟨Z982,(R Z4875 u72 72),Z982,Z982⟩,⟨Z1625,(R (R Z5694 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R (R Z7248 u92 92) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1134,(R (R Z5047 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1955,(R Z6198 u94 94),Z1955,Z1955⟩,⟨(R Z2783 u120 120),(R Z7534 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z360,(R (R Z4408 u56 56) u120 120),Z360,Z360⟩,⟨Z1293,Z5353,Z1293,Z1293⟩,⟨Z2175,(R Z6588 u94 94),Z2175,Z2175⟩,⟨Z3079,Z7683,Z3079,Z3079⟩⟩,⟨⟨(R u109 Z663 109),(R Z4794 u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1471,Z5578,Z1471,Z1471⟩,⟨(R u109 Z2320 109),Z6877,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318⟩,⟨⟨Z999,Z4928,Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5744,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),Z7406,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z4955,Z1031,Z1031⟩,⟨(R u107 Z1827 107),(R (R Z5807 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z7438,Z2628,Z2628⟩⟩,⟨⟨(R Z189 u72 72),Z3883,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u95 Z1179 95),Z5221,(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2021,Z6400,Z2021,Z2021⟩,⟨(R u113 Z2934 113),(R Z7598 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z485 u14 14),Z4580,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1322,(R Z5433 u90 90),Z1322,Z1322⟩,⟨(R u107 Z2227 107),Z6787,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),(R (R Z7738 u92 92) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4826 u72 72) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R (R Z5613 u56 56) u90 90) u120 120),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨Z2435,(R Z7139 u94 94),Z2435,Z2435⟩,Z3395⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3721,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1068,(R Z4986 u90 90),Z1068,Z1068⟩,⟨Z1862,(R (R Z5853 u56 56) u120 120),Z1862,Z1862⟩,⟨(R Z2677 u120 120),(R Z7460 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4040 u72 72),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1197,Z5268,Z1197,Z1197⟩,⟨Z2050,(R Z6454 u92 92),Z2050,Z2050⟩,⟨Z2999,Z7628,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),Z4728,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1400,Z5485,Z1400,Z1400⟩,⟨(R u43 Z2244 43),Z6822,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3234 u31 31),(R Z7786 u94 94),(R Z3234 u31 31),(R Z3234 u31 31)⟩⟩,⟨⟨Z936,(R Z4854 u72 72),Z936,Z936⟩,⟨(R u95 Z1613 95),(R Z5644 u90 90),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u113 Z2508 113),Z7201,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1106,(R (R Z5017 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1887,Z6118,Z1887,Z1887⟩,⟨(R u113 Z2726 113),Z7497,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,Z4232,Z343,Z343⟩,⟨Z1228,(R (R Z5323 u56 56) u120 120),Z1228,Z1228⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z6494 u92 92),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z3057,(R Z7655 u94 94),Z3057,Z3057⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4774 u72 72),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1427,(R (R Z5528 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u107 Z2278 107),(R Z6852 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R Z3286 u56 56) u62 62)⟩,⟨⟨(R Z986 u81 81),(R Z4888 u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u16 Z1639 16),(R (R Z5704 u56 56) u120 120),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2529 49),(R Z7259 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3545⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨Z1148,Z5055,Z1148,Z1148⟩,⟨Z1970,Z6302,Z1970,Z1970⟩,⟨(R Z2810 u56 56),Z7552,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4436 u90 90),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5373,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2179,(R Z6597 u94 94),Z2179,Z2179⟩,⟨Z3090,(R Z7694 u92 92),Z3090,Z3090⟩⟩,⟨⟨(R Z750 u31 31),(R Z4799 u72 72),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R Z1489 u31 31),Z5585,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u109 Z2324 109),Z7076,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3322⟩,⟨⟨Z1003,(R (R Z4933 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1754,(R (R Z5757 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z7414 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,Z4959,Z1038,Z1038⟩,⟨Z1837,(R (R Z5819 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2651 u56 56),(R (R Z7444 u92 92) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z193 u72 72),Z3890,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u95 Z1183 95),(R Z5242 u90 90),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2026,(R Z6410 u92 92),Z2026,Z2026⟩,⟨Z2949,(R Z7602 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z498 78),Z4632,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1326,(R Z5440 u90 90),Z1326,Z1326⟩,⟨(R u107 Z2232 107),Z6794,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),(R Z7757 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z904,(R (R Z4830 u72 72) u90 90),Z904,Z904⟩,⟨(R u95 Z1601 95),(R Z5619 u90 90),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R Z2482 u110 110),(R Z7143 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3433⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3739,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1089 u81 81),Z4997,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1873,(R (R Z5863 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2682 49),Z7475,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4084,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1206,Z5272,Z1206,Z1206⟩,⟨Z2056,Z6466,Z2056,Z2056⟩,⟨(R u43 Z3018 43),(R Z7634 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4737 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1414,(R (R Z5495 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u43 Z2250 43),(R Z6830 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3242,(R Z7790 u94 94),Z3242,Z3242⟩⟩,⟨⟨Z959,(R Z4861 u72 72),Z959,Z959⟩,⟨(R u95 Z1617 95),(R (R Z5659 u56 56) u120 120),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u113 Z2513 113),(R Z7228 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u6 6),Z5026,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u45 Z1892 45),(R Z6134 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2757 u56 56),Z7507,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z4252,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1249 u120 120),Z5335,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6546 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3067,(R Z7659 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u45 Z634 45),(R Z4779 u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1431,(R (R Z5547 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u45 Z2301 45),Z6863,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3297⟩,⟨⟨Z991,(R Z4895 u72 72),Z991,Z991⟩,⟨Z1643,Z5712,Z1643,Z1643⟩,⟨(R u113 Z2549 113),(R Z7263 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3572⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨Z1154,Z5202,Z1154,Z1154⟩,⟨(R u70 Z1979 70),(R Z6314 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2831,(R Z7569 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R Z376 u6 6),(R (R (R Z4456 u56 56) u90 90) u120 120),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1310,(R (R Z5378 u56 56) u120 120),Z1310,Z1310⟩,⟨(R Z2202 u110 110),Z6664,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3100 u92 92),(R Z7700 u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4804 u72 72),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u95 Z1505 95),(R Z5591 u90 90),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7095,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3339⟩,⟨⟨Z1007,Z4940,Z1007,Z1007⟩,⟨Z1771,Z5771,Z1771,Z1771⟩,⟨(R u49 Z2590 49),Z7420,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3707,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1042,Z4969,Z1042,Z1042⟩,⟨Z1847,(R (R Z5832 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2662,(R Z7451 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z3992 u72 72),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1187,Z5253,Z1187,Z1187⟩,⟨Z2038,Z6426,Z2038,Z2038⟩,⟨(R Z2971 u62 62),Z7617,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1368,Z5453,Z1368,Z1368⟩,⟨(R u107 Z2236 107),Z6801,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3195 126),(R Z7778 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z908,(R (R Z4835 u72 72) u90 90),Z908,Z908⟩,⟨(R u95 Z1605 95),(R Z5632 u90 90),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R Z2486 u80 80),Z7162,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1094 u81 81),Z5003,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1878,Z5978,Z1878,Z1878⟩,⟨(R u113 Z2708 113),Z7482,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z309,(R (R Z4108 u56 56) u120 120),Z309,Z309⟩,⟨Z1213,(R (R Z5288 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2064,Z6474,Z2064,Z2064⟩,⟨(R u107 Z3035 107),(R (R Z7643 u92 92) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4743 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1418,Z5507,Z1418,Z1418⟩,⟨(R u107 Z2270 107),(R Z6842 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u95 Z3252 95),(R Z7795 u94 94),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z969,(R Z4868 u72 72),Z969,Z969⟩,⟨(R u95 Z1621 95),(R (R Z5676 u56 56) u120 120),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7239 u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1127 70),(R (R Z5038 u56 56) u120 120),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1930 109),Z6176,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2769 126),(R Z7525 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z351 u72 72),Z4340,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5343 u90 90),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3075,Z7673,Z3075,Z3075⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4785 u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1435,(R (R Z5562 u56 56) u120 120),Z1435,Z1435⟩,⟨(R u45 Z2309 45),Z6870,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 Z3306 126)⟩,⟨⟨Z995,Z4921,Z995,Z995⟩,⟨(R u95 Z1660 95),Z5732,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u113 Z2553 113),Z7399,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3579⟩⟩,⟨⟨⟨Z175,Z3863,Z175,Z175⟩,⟨Z1161,Z5210,Z1161,Z1161⟩,⟨(R u70 Z1988 70),Z6334,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2835 u120 120),Z7574,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1314,(R (R Z5393 u56 56) u120 120),Z1314,Z1314⟩,⟨(R u43 Z2211 43),Z6742,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3104 u92 92),(R Z7704 u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4812 u72 72),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1510,(R Z5598 u90 90),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7114,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3357⟩,⟨⟨Z1016,Z4945,Z1016,Z1016⟩,⟨Z1779,Z5780,Z1779,Z1779⟩,⟨(R u113 Z2604 113),(R Z7425 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35473 ok35473)
