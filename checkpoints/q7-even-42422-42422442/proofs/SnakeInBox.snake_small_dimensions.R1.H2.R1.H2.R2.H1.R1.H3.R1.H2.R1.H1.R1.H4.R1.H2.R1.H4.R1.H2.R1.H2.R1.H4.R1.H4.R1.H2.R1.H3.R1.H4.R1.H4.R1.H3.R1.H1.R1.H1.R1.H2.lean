import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s35573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525313) (lf 9002812845468741419056) (lf 57349)) (node (lf 15906250925) (lf 1080953531370700830) (lf 15906250925) (lf 15906250925)) (node (lf 57729259987013) (lf 6715398556030482104350) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 6494001586253917896712) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3309861) (lf 1044939574134423612) (lf 2885804043)) (node (lf 1466419) (lf 1008916280780783688) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 1080973873275338824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 765690006005432334) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691175943) (lf 3473749) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023577) (lf 102266258800686) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777875) (lf 9298059835337991585850) (lf 1777875) (lf 1777875)) (node (lf 141303419347177) (lf 9445795896623801139220) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1466531) (lf 10939990040) (lf 1466531) (lf 1466531)) (node (lf 12819325103) (lf 138555109113976) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 950352991003951142) (lf 16980353229) (lf 16980353229)) (node (lf 113643749955258445950812216) (lf 9445498668943998795814) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1204363) (lf 141304224751841) (lf 7674701315354766327856) (lf 1204363)) (node (lf 61026049810447) (lf 131954482970736) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595147913) (lf 7600896314765679738910) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 8560081958509419560968) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112161729888388) (lf 3244337) (lf 1062977062656868412) (lf 112161729888388)) (node (lf 12013838485) (lf 1117015863829921888) (lf 12013838485) (lf 12013838485)) (node (lf 62127843434573) (lf 1135039059036438640) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 1044913185855340558) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84122774184073) (lf 3490145) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638710399019) (lf 123157516910646) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 9150593972437638709312) (lf 6510288969) (lf 6510288969)) (node (lf 1990771) (lf 6567833613938326896676) (lf 1990771) (lf 1990771))) (node (node (lf 1035927981061849222) (lf 12885450816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738222010417) (lf 1008900884732313624) (lf 35738222010417) (lf 35738222010417)) (node (lf 942181) (lf 116010288382000) (lf 942181) (lf 942181)) (node (lf 9187586568371679461560) (lf 9445561719338782097446) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 1062947375842558002) (lf 13221568645)) (node (lf 105015105904807) (lf 900819991971561526) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443753096) (lf 7822338308443889827870) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1062924286098374664) (lf 16040960235) (lf 16040960235))) (node (node (lf 927837191354310790) (lf 3211583) (lf 8707908145663846449220) (lf 927837191354310790)) (node (lf 34638307680295) (lf 113259898847256) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 8265060175009817395246) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202605) (lf 747678906030800916) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1532059) (lf 3244399) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 116561118134336) (lf 68723839311931) (lf 68723839311931)) (node (lf 9150593986187708924056) (lf 9298276015816687157320) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114419) (lf 8560118002699601379364) (lf 16712114419) (lf 16712114419))) (node (node (lf 7046897701) (lf 16644333688) (lf 7046897701) (lf 7046897701)) (node (lf 1153027620231119024) (lf 8264979098121896673304) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 1098994319904112696) (lf 1925283) (lf 1925283)) (node (lf 70926889558077) (lf 792726996932493354) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208351879) (lf 3326229) (lf 1153022668267028536) (lf 11208351879)) (node (lf 1450033) (lf 1135014320964337722) (lf 1450033) (lf 1450033)) (node (lf 12249124504285802504260) (lf 864791195556511798) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13429734148749317144652) (lf 9445777875628221857800) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268876947) (lf 3408201) (lf 10268876947) (lf 10268876947)) (node (lf 135802505322663) (lf 131951999451166) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 8265006136212335362102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926083956785) (lf 8707691946493453205524) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 104464276209814) (lf 3408249) (lf 104464276209814) (lf 104464276209814)) (node (lf 96111964126363120197550110) (lf 136353133035596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2056347) (lf 9150666047623862812768) (lf 2056347) (lf 2056347)) (node (lf 16712130803) (lf 8781532974780047196196) (lf 16712130803) (lf 16712130803))) (node (node (lf 102815948431499) (lf 1116999920173121560) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747289221) (lf 9150539907251877609496) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1099005866588143720) (lf 15906709733) (lf 15906709733)) (node (lf 17249001711) (lf 1071950177185005610) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 90119) (lf 70926620958785) (lf 8707691961886615994416) (lf 90119)) (node (lf 26941189349415) (lf 1134996726899245086) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 7822203200455068467230) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7674593206973476683784) (lf 16040911015) (lf 16040911015))) (node (node (lf 1400971) (lf 3227943) (lf 1153025966801928252) (lf 1400971)) (node (lf 11289920815357025861650) (lf 1135017068199903304) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405666967695) (lf 1080976072298594380) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167084) (lf 7231916388498450808846) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282175639) (lf 3424599) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 113261375242286) (lf 12416639129) (lf 12416639129)) (node (lf 1728711) (lf 9150593969139103825978) (lf 1728711) (lf 1728711)) (node (lf 141303419347121) (lf 6567788577942053109796) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1026915284114751620) (lf 10603749406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 7526983234382605828120) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 950356289807319082) (lf 778319) (lf 778319)) (node (lf 136905775554793) (lf 7231916401692590342182) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1597587) (lf 141304224555201) (lf 9002866888664269963312) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 138551552737404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906181) (lf 9150422816960100646942) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 8560090965708674318344) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105863866925062) (lf 3227955) (lf 1071986461069115452) (lf 9961593105863866925062)) (node (lf 16443187365) (lf 1117024662070427760) (lf 16443187365) (lf 16443187365)) (node (lf 53331750395977) (lf 8264961095818015064110) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 1152999578522845198) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119309428007049) (lf 3309923) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576115755) (lf 105565599039546) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 9298276011418640646208) (lf 5973286937) (lf 5973286937)) (node (lf 16443662515) (lf 7231916400593078714404) (lf 16443662515) (lf 16443662515))) (node (node (lf 2617548809) (lf 13691543628) (lf 2617548809) (lf 2617548809)) (node (lf 8657575997) (lf 6715398552731947221016) (lf 8657575997) (lf 8657575997)) (node (lf 106994141370981130044981282) (lf 1071972721602969648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615675) (lf 1044926379994873894) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 8560145031993947045938) (lf 11074183301)) (node (lf 131404458746027) (lf 1008913531129298998) (lf 131404458746027) (lf 131404458746027)) (node (lf 15772262603) (lf 9298077834343338311710) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 7674701293364533772296) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3440961) (lf 9445831951809099235396) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 136349643374616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823360118984) (lf 9150593962542034059310) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913457) (lf 9445480644649884631060) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627475) (lf 3408241) (lf 12550627475) (lf 12550627475)) (node (lf 173731159212093) (lf 138551351017536) (lf 173731159212093) (lf 173731159212093)) (node (lf 680011) (lf 8855446073854818779212) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 936838887815741476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7046832137) (lf 16912449603) (lf 7046832137) (lf 7046832137)) (node (lf 581699) (lf 7527172385566955733016) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 129756532932668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852675792889672658419772) (lf 7674647268860702900266) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7305658333200028598407) (lf 3490073) (lf 9445615772429915291704) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 954870336271843392) (lf 7583834161) (lf 7583834161)) (node (lf 15906513101) (lf 954863188104085558) (lf 15906513101) (lf 15906513101)) (node (lf 132507057873101) (lf 7231790287708884205582) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268876933) (lf 3391821) (lf 10268876933) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 12215222326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 8855392018564662329398) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991730552880) (lf 1044916484390223892) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 4362330137) (lf 3506553) (lf 4362330137) (lf 4362330137)) (node (lf 106115691405471) (lf 131955220676686) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 950352988990685192) (lf 6510321741) (lf 6510321741)) (node (lf 2023667) (lf 9002947946860493013028) (lf 2023667) (lf 2023667))) (node (node (lf 8633913991695816810658) (lf 819744752982736926) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8412670170696942895236) (lf 9298167903037351002136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 639585917903945736) (lf 16443613413) (lf 16443613413)) (node (lf 16846282943) (lf 8560145027595900534826) (lf 16846282943) (lf 16846282943))))) (node (node (node (node (lf 1138821) (lf 17249050849) (lf 882802288551755824) (lf 1138821)) (node (lf 26941189316623) (lf 102266125443130) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135164195684672269221896) (lf 7527091324072197799966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 9445480638052814864392) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3195179) (lf 1071964470836232252) (lf 13624270987)) (node (lf 12550824083) (lf 1117004870861127756) (lf 12550824083) (lf 12550824083)) (node (lf 1071971074416656582) (lf 1117005968829251662) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1957999) (lf 9002803819577788989454) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 3391835) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297241) (lf 136351119769646) (lf 136901614297241) (lf 136901614297241)) (node (lf 1630359) (lf 7822338327135587500096) (lf 1630359) (lf 1630359)) (node (lf 132506789224625) (lf 7231871364596804927524) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6912663591) (lf 13087653934) (lf 6912663591) (lf 6912663591)) (node (lf 35738356260921) (lf 9297870665461944008728) (lf 35738356260921) (lf 35738356260921)) (node (lf 106390194929471084095537232) (lf 950363986388828202) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 136905641238745) (lf 6789203551122010554406) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2483101701) (lf 141303419248833) (lf 9445777897618454413360) (lf 2483101701)) (node (lf 97318524510351) (lf 878307492130979886) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013001) (lf 8265006123018195828766) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 8560117987306438590472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911367) (lf 3424567) (lf 1153052355081388092) (lf 96217938911367)) (node (lf 134152768077988) (lf 86871619387416) (lf 134152768077988) (lf 134152768077988)) (node (lf 12396716465226540220488) (lf 7527136368864564609070) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040943823) (lf 9445831922122285285390) (lf 16040943823) (lf 16040943823))) (node (node (lf 7969822186296669536392) (lf 3178861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 116560715481146) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885013) (lf 8265069196502723313736) (lf 16711885013) (lf 16711885013)) (node (lf 2007157) (lf 9002803831672416895012) (lf 2007157) (lf 2007157))) (node (node (lf 7046832167) (lf 14228414548) (lf 7046832167) (lf 7046832167)) (node (lf 106115691389105) (lf 9150368770466037219352) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 950373882530496562) (lf 1876163) (lf 1876163)) (node (lf 16980598971) (lf 1153012772662378534) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 9445669812326908952626) (lf 1006706695)) (node (lf 131403384938639) (lf 900827140340645946) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9298113863140357341214) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 9002893888271801679880) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3178821) (lf 9003074085033454960744) (lf 1220629)) (node (lf 105015777091751) (lf 100066161770526) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 9298276001523035996206) (lf 696403) (lf 696403)) (node (lf 70926084186217) (lf 792714902304587796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14765211796) (lf 3506545) (lf 14765211796) (lf 14765211796)) (node (lf 35738356244511) (lf 123158724870216) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 9298276018015710412876) (lf 1810635) (lf 1810635)) (node (lf 16712114389) (lf 1098968476816998436) (lf 16712114389) (lf 16712114389))) (node (node (lf 10994520702000933650442) (lf 878304192119652376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1613893) (lf 9298059816646293913624) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 140746079068220) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345131228) (lf 7674674290458467172394) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 110511187370117) (lf 3440927) (lf 9445777902016500924472) (lf 110511187370117)) (node (lf 132504104607919) (lf 1080971125838446656) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132676) (lf 1135007173199233078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 738668408241160206) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220741) (lf 3359055) (lf 1220741) (lf 1220741)) (node (lf 4362543159) (lf 13691617356) (lf 4362543159) (lf 4362543159)) (node (lf 9002984002601856041108) (lf 9298276005921082507318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 7674728321559367811092) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 158336117375000) (lf 3375485) (lf 158336117375000) (lf 158336117375000)) (node (lf 12953575607) (lf 131955623329876) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 1062965519663857672) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 9003074047650059616292) (lf 2039929) (lf 2039929))) (node (node (lf 97318390292645) (lf 878307491057238046) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217785703672605851654) (lf 837764099294576670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813)) (node (lf 140754267521214) (lf 8781532978078582079530) (lf 140754267521214) (lf 140754267521214))))) (node (node (node (node (lf 1138823) (lf 17249018049) (lf 1071953475719888944) (lf 1138823)) (node (lf 25841409253391) (lf 113261241720910) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 9297978755151535980574) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 6567833598545164107784) (lf 7584161865) (lf 7584161865))) (node (node (lf 1679499) (lf 3326251) (lf 1062963868517138492) (lf 1679499)) (node (lf 8929061901273685835922) (lf 1117009268907638868) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071970524325265550) (lf 1080987067414872160) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 110620845065368920025317422) (lf 9445561706144642564110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677893641) (lf 3375457) (lf 1677893641) (lf 1677893641)) (node (lf 136902151184537) (lf 109963377180726) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510288981) (lf 9298077853035035983936) (lf 6510288981) (lf 6510288981)) (node (lf 8892402629997261095088) (lf 6567806592340562624548) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 127005338427527) (lf 12483584058) (lf 127005338427527) (lf 127005338427527)) (node (lf 70922862583865) (lf 900814493675225112) (lf 70922862583865) (lf 70922862583865)) (node (lf 140752589652176) (lf 1062965521945559082) (lf 140752589652176) (lf 140752589652176)) (node (lf 136904835801273) (lf 828753594928267302) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 8707691962986127622194) (lf 4630814725)) (node (lf 131403519221927) (lf 1135014320159031342) (lf 131403519221927) (lf 131403519221927)) (node (lf 7969930299079227113608) (lf 7822320294045380313118) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 855758700152324104) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 3178813) (lf 8707800055974254477374) (lf 783713206178758790)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 8855301942174068244526) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040714415) (lf 7674584206371291693076) (lf 16040714415) (lf 16040714415))) (node (node (lf 3959676955) (lf 3309933) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 138550948364346) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272217) (lf 8855446071655795523656) (lf 15101272217) (lf 15101272217)) (node (lf 13724918087124272316500) (lf 8560090981101837107236) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3825606693) (lf 15033983072) (lf 3825606693) (lf 3825606693)) (node (lf 106115624272048) (lf 8264961083723387158552) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892547) (lf 116010825252920) (lf 1892547) (lf 1892547)) (node (lf 16846315707) (lf 8560226090190170095654) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134560903) (lf 3195157) (lf 936849882932019256) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 1008913531397734458) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 9150666011339979096094) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930661) (lf 8781587002582412951560) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182981044251920580612) (lf 3293509) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841255) (lf 112160789856286) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 8855274924974350483510) (lf 1990867) (lf 1990867)) (node (lf 70926084186161) (lf 8707655917696434176020) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86441664369572064459407374) (lf 3277173) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148527) (lf 113263388508236) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 8855446078252865290324) (lf 2056403) (lf 2056403)) (node (lf 16443547861) (lf 8560145024297365651492) (lf 16443547861) (lf 16443547861))) (node (node (lf 90068884532267569981440010) (lf 1008895936929988632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115941660810297348) (lf 8265069170114444247064) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1153037515835310142) (lf 7315693605) (lf 7315693605)) (node (lf 1139548161054703836) (lf 882798990016872490) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 900803497552822404) (lf 3178789) (lf 9003083065844430651448) (lf 900803497552822404)) (node (lf 131953275027628) (lf 1135014321366990912) (lf 131953275027628) (lf 131953275027628)) (node (lf 100949364644900102929465414) (lf 1116994973712973882) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 6789149494732342476814) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3244369) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 16107536496) (lf 8120639543) (lf 8120639543)) (node (lf 974919) (lf 9298023806540972556346) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 8781587009179482718228) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 417827) (lf 3506557) (lf 417827) (lf 417827)) (node (lf 105015911309487) (lf 136354475212896) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843421) (lf 950352989795991572) (lf 1843421) (lf 1843421)) (node (lf 66528306077753) (lf 765703200144965670) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 130303739125925) (lf 954852741804097566) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503843527) (lf 1008900885134966814) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 7674584199774221926408) (lf 7449944167) (lf 7449944167)) (node (lf 70926889590897) (lf 801737494722134064) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 90117) (lf 70926889394241) (lf 828759092486406192) (lf 90117)) (node (lf 15906218149) (lf 1080971123556745246) (lf 15906218149) (lf 15906218149)) (node (lf 40136939708425) (lf 6862972508620426952734) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 6567788562548890320904) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 3326245) (lf 1062953972912341052) (lf 5033287691)) (node (lf 63225878470707) (lf 1080973874818842696) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967755) (lf 1117002670294368328) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 6567833601843698991118) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893331) (lf 3490133) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 105564793733166) (lf 8120639513) (lf 8120639513)) (node (lf 1777863) (lf 8855355991966666555450) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 9445831925420820168724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1351717) (lf 10201096216) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 774706007527112728) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 116009617293350) (lf 1810637) (lf 1810637)) (node (lf 113643491687329514818043960) (lf 6789194543922755797030) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1335435) (lf 141304224751809) (lf 8560145030894435418160) (lf 1335435)) (node (lf 34637770711055) (lf 136350985904248) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013061) (lf 7822257243650597011486) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915977) (lf 9445525674049088651272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3326257) (lf 1071984262045827132) (lf 1171471)) (node (lf 16443138213) (lf 1117015865977405536) (lf 16443138213) (lf 16443138213)) (node (lf 53331750412361) (lf 1135043457082949752) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090799) (lf 1062927584633257998) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064487979) (lf 131953610063926) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 9298167925027583557696) (lf 8120967257) (lf 8120967257)) (node (lf 7852679219) (lf 6789194542823244169252) (lf 7852679219) (lf 7852679219))) (node (node (lf 8486322024707295297670) (lf 13087801408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575929) (lf 1080958478770372632) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 950367285326413872) (lf 876647) (lf 876647)) (node (lf 9445854497302006923448) (lf 855775192826740774) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1098976173398392882) (lf 1220741)) (node (lf 96218744414351) (lf 900827140072210486) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 8265060166213724373022) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1071931485487333384) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 3350935) (lf 9003056050843736145988) (lf 7600842271574514024582)) (node (lf 93694038668630720082395158) (lf 116558433779736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353737) (lf 8265069182209072152622) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 7231871355800711905300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579283) (lf 3285391) (lf 10671579283) (lf 10671579283)) (node (lf 173727132655674) (lf 123158187999296) (lf 173727132655674) (lf 173727132655674)) (node (lf 778333) (lf 8265069198701746569292) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 9445561718239270469668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7046733833) (lf 16643981379) (lf 7046733833) (lf 7046733833)) (node (lf 140750441873584) (lf 8855274908481676066840) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990851) (lf 116011630624828) (lf 1990851) (lf 1990851)) (node (lf 70926889492541) (lf 7010555475006696325162) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 7674701319752812838968) (lf 13355835527)) (node (lf 4362477615) (lf 900827140743299136) (lf 4362477615) (lf 4362477615)) (node (lf 14027432139) (lf 900819992575541302) (lf 14027432139) (lf 14027432139)) (node (lf 13429788191944845590604) (lf 9445831918823750402056) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268876947) (lf 3424585) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 136350046027806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 7822320307239519846454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279995991999184976) (lf 855765297222090772) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 104464276209806) (lf 3424633) (lf 104464276209806) (lf 104464276209806)) (node (lf 11732417495893935570990) (lf 138552156323916) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1126020867216195738) (lf 9298240000213807661152) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2040055) (lf 9445615761434799013924) (lf 2040055) (lf 2040055))) (node (node (lf 129205167038635) (lf 1135014318682636312) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172896167502018) (lf 9298113859841822457880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1099008065611399276) (lf 16443580645) (lf 16443580645)) (node (lf 17249001663) (lf 1098971775351881770) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 155659) (lf 70926084087873) (lf 9002839867066505691184) (lf 155659)) (node (lf 34637904994347) (lf 1135014319085289502) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259970569) (lf 8264925058224903012382) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 1663115) (lf 3260711) (lf 936856480001851452) (lf 1663115)) (node (lf 12550856883) (lf 1135017070347386952) (lf 12550856883) (lf 12550856883)) (node (lf 113813078204559) (lf 1117004869317623884) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855504637150434525356) (lf 8560081961807954444302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546515) (lf 3473751) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 116559910174766) (lf 16711622839) (lf 16711622839)) (node (lf 2023635) (lf 9298167921729048674362) (lf 2023635) (lf 2023635)) (node (lf 132507057660081) (lf 6789149506826970382372) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1368103) (lf 13087522846) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 7822131139562495524888) (lf 12819226783) (lf 12819226783)) (node (lf 778271) (lf 950357389318963242) (lf 778271) (lf 778271)) (node (lf 136905775554745) (lf 7674638259462424887334) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 7158066364012550996100) (lf 141303956250849) (lf 9445588746434104508464) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 878301994572759086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502109321) (lf 7379562407478526738462) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 828737102253850632) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911371) (lf 3277107) (lf 1099008059235991612) (lf 96217938911371)) (node (lf 16443187349) (lf 1135039058432458864) (lf 16443187349) (lf 16443187349)) (node (lf 62127843418185) (lf 7084387489496965791790) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 9445588727742406836238) (lf 16175194319) (lf 16175194319))) (node (node (lf 828746454143238280) (lf 3342691) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276715) (lf 109963645616186) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 7600977402648716738632) (lf 8120901657) (lf 8120901657)) (node (lf 16577880243) (lf 7674638258362913259556) (lf 16577880243) (lf 16577880243))) (node (node (lf 7046750245) (lf 13691805772) (lf 7046750245) (lf 7046750245)) (node (lf 4362543153) (lf 7084333434206809341976) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 1098994319367241776) (lf 1892581) (lf 1892581)) (node (lf 2072827) (lf 1062940778772791334) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 8707718984583891894322) (lf 13221666949)) (node (lf 131403384971407) (lf 864793393975787578) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772278987) (lf 8265096195010743402526) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 8560145008904202862600) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3506497) (lf 8707908152260916215888) (lf 12013707411)) (node (lf 105015777091763) (lf 138548666662936) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 9298167915131978907694) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 70926084202577) (lf 7231889370199221420052) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12550627467) (lf 3441009) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 9150593979034708475980) (lf 1007691) (lf 1007691)) (node (lf 139104933028053) (lf 1044925280483246116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7046897673) (lf 16913031292) (lf 7046897673) (lf 7046897673)) (node (lf 1614019) (lf 7822320290746845429784) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 130856044576828) (lf 1876069) (lf 1876069)) (node (lf 114852675792889672658288700) (lf 8560090984400371990570) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3522841) (lf 8560226100085774745656) (lf 1122313)) (node (lf 1369155863667154990) (lf 1008911880586788928) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14832738501) (lf 1008906383632629814) (lf 14832738501) (lf 14832738501)) (node (lf 132507057873069) (lf 8707529813608332689422) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253525) (lf 3440973) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651826838) (lf 12483657786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 8855446061760190873654) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279994892218925104) (lf 1062930883168141332) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6509813785) (lf 3539321) (lf 6509813785) (lf 6509813785)) (node (lf 12953575611) (lf 136353267253326) (lf 12953575611) (lf 12953575611)) (node (lf 8389402717) (lf 950357387037261832) (lf 8389402717) (lf 8389402717)) (node (lf 16577880247) (lf 9445669804630327558180) (lf 16577880247) (lf 16577880247))) (node (node (lf 8633859947400709554314) (lf 878301993499017246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172895966150788) (lf 9150666008041444212760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 7674485120582419595272) (lf 15906676933) (lf 15906676933)) (node (lf 16577847487) (lf 8707718980185845383210) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 1204357) (lf 17249050817) (lf 936845484885508144) (lf 1204357)) (node (lf 61026184060967) (lf 107214867365946) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485877768) (lf 7822239229252087496734) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032807) (lf 6789167505832317108232) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476885643) (lf 3244331) (lf 1098986069003108412) (lf 11476885643)) (node (lf 16308986035) (lf 1135019269370642508) (lf 16308986035) (lf 16308986035)) (node (lf 936862535504150670) (lf 1080980470345105492) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856700463) (lf 801718803024461838) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282159239) (lf 3440987) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 138550143057966) (lf 12953526425) (lf 12953526425)) (node (lf 2023575) (lf 8265060184905422045248) (lf 2023575) (lf 2023575)) (node (lf 141303419117745) (lf 8560036937906308562980) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88859811120685952352403462) (lf 12215148598) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356260913) (lf 819749700382408728) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214430691536) (lf 950367284923760682) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 136905641238713) (lf 801731997163995174) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630585349) (lf 9482761497348356702400) (lf 9003074054247129382960) (lf 4630585349)) (node (lf 131403519221931) (lf 1008901984982138926) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 8855301933377975222302) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 8707691939896383438856) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113810124955783) (lf 3473719) (lf 1153055653616320572) (lf 113810124955783)) (node (lf 134152768077972) (lf 11543969816) (lf 134152768077972) (lf 134152768077972)) (node (lf 114912858317001) (lf 7600923345159537033262) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040943791) (lf 6272631656766815633428) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684850667656) (lf 3195245) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 8855365006862502707272) (lf 14564368537) (lf 14564368537)) (node (lf 68727597867093) (lf 9445525689442251440164) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3825524745) (lf 14228676692) (lf 3825524745) (lf 3825524745)) (node (lf 141300197744825) (lf 7379517368183718068248) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 1044951123972915250) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 7674701309857208188966) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 9445777898717966041138) (lf 2617368583)) (node (lf 131404458745999) (lf 918841538850160698) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388921925) (lf 8855446048566051340318) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 9445615746041636225032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46730922074131) (lf 3195205) (lf 9445795942803289505896) (lf 46730922074131)) (node (lf 135802505339063) (lf 102265185058846) (lf 135802505339063) (lf 135802505339063)) (node (lf 680003) (lf 7084387493895012302902) (lf 680003) (lf 680003)) (node (lf 62129722695761) (lf 7010555462912068419604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 3178869) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 131954818023496) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 8855446074954330406990) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 1153011673150750756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10994736881380318601250) (lf 900809545872900120) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 46734412161093) (lf 8265060162915189489688) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 950373883335802942) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609606975724) (lf 8707691958588081111082) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 83572078723204) (lf 3473695) (lf 8781713129760258621496) (lf 83572078723204)) (node (lf 132504104607917) (lf 1116998271643877440) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695823) (lf 900822191598796858) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 7010501416418004992014) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295408773) (lf 3408207) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 13825835086) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 7527136375461634375738) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 8707745989688981749780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 303139) (lf 3391869) (lf 303139) (lf 303139)) (node (lf 106115691307167) (lf 136353669906516) (lf 106115691307167) (lf 106115691307167)) (node (lf 15101305045) (lf 1098994316682887176) (lf 15101305045) (lf 15101305045)) (node (lf 70926621139049) (lf 9445795905419894161444) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 11879686315) (lf 900827138461597726) (lf 11879686315) (lf 11879686315)) (node (lf 13893181639) (lf 900814494077878302) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845)) (node (lf 140753999085758) (lf 9445615764733333897258) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1204359) (lf 17248952545) (lf 1098975073886765104) (lf 1204359)) (node (lf 61026049810471) (lf 123156846370912) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 7084387480700872769566) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032777) (lf 792708305234821128) (lf 8121032777) (lf 8121032777))) (node (node (lf 1417349) (lf 3457327) (lf 1071971067906097212) (lf 1417349)) (node (lf 12416606373) (lf 1135023667417153620) (lf 12416606373) (lf 12416606373)) (node (lf 1712209) (lf 1117015864433901664) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666798638) (lf 855761998687207438) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3825410069) (lf 3408225) (lf 3825410069) (lf 3825410069)) (node (lf 1116998273120780440) (lf 112162400469046) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 5973385289) (lf 9150539929242110165056) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464107209818288) (lf 765702100633337892) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 819750800901554310) (lf 12482797626) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592305) (lf 918828892184739864) (lf 4362592305) (lf 4362592305)) (node (lf 140752589619408) (lf 1098994318964588586) (lf 140752589619408) (lf 140752589619408)) (node (lf 9445854497302812360920) (lf 7010591501604692099110) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1122437) (lf 3227907) (lf 9445561725935851864114) (lf 1122437)) (node (lf 105015240155279) (lf 837769597188259894) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560226109437932765320) (lf 8855337962174994251806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 882780298319200264) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 3244349) (lf 9003074061943710777406) (lf 927828394254614662)) (node (lf 34638441930803) (lf 105563317338136) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595529) (lf 9150449847353957941294) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855513644349823500462) (lf 8707601874500905631764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302683) (lf 3342701) (lf 1302683) (lf 1302683)) (node (lf 1126004372998078618) (lf 109964048269376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885001) (lf 9298167929425630068808) (lf 16711885001) (lf 16711885001)) (node (lf 13724936101522781798484) (lf 828752495416639524) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3288637449) (lf 16107462768) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231119024) (lf 8855256894083166552088) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 950373882933149752) (lf 1892515) (lf 1892515)) (node (lf 16846250171) (lf 8781695105466144456742) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3227925) (lf 1044936275599523896) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 1080971125435793466) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493458500) (lf 9298239963929923944478) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68727060930637) (lf 9002947931467330224136) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981044251920580612) (lf 3342661) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 113260301500446) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 9150422830154240180278) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 8781442893991406600212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014032031887) (lf 3309941) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 116561923440716) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 9150593983432754987092) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618513108) (lf 9445588739837034741796) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 102816082665643) (lf 1008913529116033048) (lf 102816082665643) (lf 102816082665643)) (node (lf 97926681115943859833552900) (lf 8855364980474223640600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 950373883738456132) (lf 7852564549) (lf 7852564549)) (node (lf 1153060609204256988) (lf 936842186350624810) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 109961364447366) (lf 3195173) (lf 9445831945212029468728) (lf 109961364447366)) (node (lf 1080969475564880044) (lf 918844288233209928) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100948774286038799349235726) (lf 1116998272247857216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 747675607495917582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080579607) (lf 3375445) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136281) (lf 16644407416) (lf 66524279136281) (lf 66524279136281)) (node (lf 581655) (lf 8265042167208377647162) (lf 581655) (lf 581655)) (node (lf 141303419363537) (lf 9445669795834234535956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1351843) (lf 3539325) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 138553498501216) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 950356288330924052) (lf 14832804045) (lf 14832804045)) (node (lf 70926621024313) (lf 7010528451209908797478) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 15906218155) (lf 954870333990141982) (lf 15906218155) (lf 15906218155)) (node (lf 13893165191) (lf 1080958479173025822) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535)) (node (lf 70926889590881) (lf 7010564485504485965872) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 155653) (lf 70926621089889) (lf 7010591507102250238000) (lf 155653)) (node (lf 1062946280693907620) (lf 1116982328389730334) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729259986953) (lf 7084333437505344225310) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 6789149491433807593480) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171595) (lf 3162407) (lf 1071961172301299772) (lf 1171595)) (node (lf 11289668611578869858322) (lf 1117002669690388552) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858300559) (lf 1135017068803883080) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127393965) (lf 792711603769704462) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671562903) (lf 3539285) (lf 10671562903) (lf 10671562903)) (node (lf 11511308769138242404376) (lf 109962840309806) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2023641) (lf 8265096210403906191418) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 6272640672762163413028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1315106069256880132) (lf 13087473688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 105015642808479) (lf 6715326495137909162008) (lf 105015642808479) (lf 105015642808479)) (node (lf 2072797) (lf 1062965521677123622) (lf 2072797) (lf 2072797)) (node (lf 113643749955258445145505848) (lf 792724797909237798) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1597579) (lf 141304224686305) (lf 8707718983484380266544) (lf 1597579)) (node (lf 61027123585063) (lf 136352529481848) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035269) (lf 8264979101420431556638) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 801715504489578504) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43433863667727) (lf 3162419) (lf 1099005860212703292) (lf 43433863667727)) (node (lf 16443138197) (lf 1135030262339436640) (lf 16443138197) (lf 16443138197)) (node (lf 62127843434569) (lf 6863008546213539004462) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 1071934784022216718) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094446217) (lf 3162467) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487963) (lf 136351656640566) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288921) (lf 9150666030031676768320) (lf 6510288921) (lf 6510288921)) (node (lf 16577896691) (lf 792723698397610020) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288653861) (lf 13423370312) (lf 3288653861) (lf 3288653861)) (node (lf 4362575921) (lf 1116987275789402136) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 1044951123838697520) (lf 942183) (lf 942183)) (node (lf 9445854496202495295672) (lf 882796790993616934) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1351813) (lf 3326211) (lf 1153019369732145202) (lf 1351813)) (node (lf 131403384971431) (lf 918841538581725238) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 8855355976573503766558) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1098953083654209544) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3375425) (lf 9445777908613570691140) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 123155503644696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609906966728) (lf 8265096203806836424750) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946225) (lf 8707610881700160389140) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671579275) (lf 3309935) (lf 10671579275) (lf 10671579275)) (node (lf 1423205656265465914) (lf 131954281152576) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761931) (lf 8855365009061525962828) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 855774093315112996) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825606665) (lf 16644595832) (lf 3825606665) (lf 3825606665)) (node (lf 1597507) (lf 7527136356769936703512) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 116012436029500) (lf 1990819) (lf 1990819)) (node (lf 68727329366077) (lf 7231916403891613597738) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208417415) (lf 3408153) (lf 8707718987882426777656) (lf 11208417415)) (node (lf 7583703087) (lf 918839888039215168) (lf 7583703087) (lf 7583703087)) (node (lf 15906480331) (lf 918834391085056054) (lf 15906480331) (lf 15906480331)) (node (lf 13429788193594314358860) (lf 6493920524759159963662) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1220755) (lf 3457353) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 138549069316126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 8265042165009354391606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225344864161882050265136) (lf 882786895388966932) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 104464276177038) (lf 3449251) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115691405495) (lf 116562057658446) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 9298276029010826690656) (lf 1810525) (lf 1810525)) (node (lf 16712130791) (lf 8560226089090658467876) (lf 16712130791) (lf 16712130791))) (node (node (lf 129205167055019) (lf 94568940027934) (lf 129205167055019) (lf 129205167055019)) (node (lf 7822338331541218279556) (lf 8855446045267516456984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 6493893499862860808200) (lf 15638241477) (lf 15638241477)) (node (lf 17248936127) (lf 1153014971685634090) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050873) (lf 9445561724836340236336) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 100067102187574) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 6863008537417445982238) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 3424553) (lf 1044942872669356092) (lf 10403045515)) (node (lf 12282388627) (lf 927853686511222860) (lf 12282388627) (lf 12282388627)) (node (lf 131405532717199) (lf 1135019267827138636) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368015970476) (lf 8707655914397899292686) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12282159251) (lf 3490135) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 123156980039726) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 7527172407557188288576) (lf 1728663) (lf 1728663)) (node (lf 141303419314385) (lf 747687702123823140) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691372583) (lf 1409187) (lf 3691372583) (lf 3691372583)) (node (lf 7084410014100092207262) (lf 8264852997332330070040) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 950360687853895722) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 8560081975002093977638) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1089541) (lf 141303956250817) (lf 8560172052492199690288) (lf 1089541)) (node (lf 97318524510375) (lf 837765199141748782) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 7527136360068471586846) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 7010591485112017682440) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113810124955787) (lf 3359031) (lf 1153051255569743932) (lf 113810124955787)) (node (lf 16443023509) (lf 1135039060579942512) (lf 16443023509) (lf 16443023509)) (node (lf 62128917192781) (lf 8264979110216524578862) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 8707745986390446866446) (lf 16175194287) (lf 16175194287))) (node (node (lf 972861642219094152) (lf 3211625) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001528610995) (lf 112162668904506) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 8265060189303468556360) (lf 15101272277) (lf 15101272277)) (node (lf 16846315699) (lf 8560081973902582349860) (lf 16846315699) (lf 16846315699))) (node (node (lf 3825606695) (lf 13825761358) (lf 3825606695) (lf 3825606695)) (node (lf 8657575985) (lf 8264925054926368129048) (lf 8657575985) (lf 8657575985)) (node (lf 1925349) (lf 950360688390766642) (lf 1925349) (lf 1925349)) (node (lf 16980599027) (lf 1071947978161750054) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 8560172053591711318066) (lf 13221798021)) (node (lf 105015105872015) (lf 878307492936286266) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893197963) (lf 8855392005370522796062) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 7674728314962298044424) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 3522881) (lf 9445777915210640457808) (lf 12013756563)) (node (lf 101717107957927) (lf 11544018974) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 9150666020136072118318) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202545) (lf 8707628896098669903892) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1269909) (lf 3457393) (lf 1269909) (lf 1269909)) (node (lf 35738356244535) (lf 113263120072776) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 9298167931624653324364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980582645) (lf 1062939679261163556) (lf 16980582645) (lf 16980582645))) (node (node (lf 10920724719606016802824) (lf 878288798956634136) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1630403) (lf 8855337958876459368472) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 140746078969916) (lf 7315726437) (lf 7315726437)) (node (lf 114852675792889672121417788) (lf 8707664936990316838954) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4899151881) (lf 3359007) (lf 8707908139066776682552) (lf 4899151881)) (node (lf 106114751783085) (lf 1008913531800387648) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480325) (lf 1080963977670688822) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639757) (lf 6125057700878335901710) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295441557) (lf 3457357) (lf 14295441557) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 12886310976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 9150593966940080570422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 1098959680723976212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6510092319) (lf 3187075) (lf 6510092319) (lf 6510092319)) (node (lf 106115691372719) (lf 138552290541646) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820749) (lf 116007604027400) (lf 6241820749) (lf 6241820749)) (node (lf 2023655) (lf 8781695104366632828964) (lf 2023655) (lf 2023655))) (node (node (lf 8633913990596238000266) (lf 837759151492251678) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1630279) (lf 9298239960631389061144) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 9445372551661757775880) (lf 15906676901) (lf 15906676901)) (node (lf 140754267586798) (lf 8560172049193664806954) (lf 140754267586798) (lf 140754267586798))))) (node (node (node (node (lf 1335429) (lf 17249018097) (lf 1044931877553012784) (lf 1335429)) (node (lf 61026184060943) (lf 109962706837576) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485861384) (lf 8264961087021922041886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 765686707470549000) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624500363) (lf 3260715) (lf 1153029265336860732) (lf 13624500363)) (node (lf 16308920467) (lf 1008922877850550356) (lf 16308920467) (lf 16308920467)) (node (lf 1071971074416656526) (lf 1117009267364134996) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13503521126143666995278) (lf 828740400788733966) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 6715326495144419672198) (lf 3490139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711688377) (lf 102266795671606) (lf 16711688377) (lf 16711688377)) (node (lf 1108004269683425430) (lf 8855355995265201438784) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445818464107210014928) (lf 8781397866791225835556) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 100617059360903) (lf 12214362166) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592317) (lf 837764098891923480) (lf 4362592317) (lf 4362592317)) (node (lf 123709823844560) (lf 950373881993625642) (lf 123709823844560) (lf 123709823844560)) (node (lf 136905641107641) (lf 8560090982201348735014) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 9445831940813982957616) (lf 2483200005)) (node (lf 105015240155303) (lf 1008913530592428078) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906121) (lf 9298023791147809767454) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621465800) (lf 8781478916191355863048) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 113811198697607) (lf 3506487) (lf 8560172060188781084734) (lf 113811198697607)) (node (lf 134152365310100) (lf 95667712540696) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085573325) (lf 7822284274044454305838) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 6493992585651732906004) (lf 16040911055) (lf 16040911055))) (node (node (lf 972878684850651272) (lf 3244397) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 138001260109995) (lf 131953878499386) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 8265096218100487585864) (lf 15101272265) (lf 15101272265)) (node (lf 68727329300565) (lf 801730897652367396) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7046897703) (lf 15033720928) (lf 7046897703) (lf 7046897703)) (node (lf 141300197744817) (lf 7600878297068635340824) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 1062965522482430002) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 9445588740936546369574) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3293455) (lf 9003074055346641010738) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 954870335869190202) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 9150593953745941037086) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074117) (lf 3227973) (lf 9445831971600308535400) (lf 46730922074117)) (node (lf 101717107859607) (lf 105563719991326) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 7379535399074901999670) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 7231916391796985692180) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080563215) (lf 3195253) (lf 2080563215) (lf 2080563215)) (node (lf 35738356211743) (lf 136352864600136) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 9150593980134220103758) (lf 1810587) (lf 1810587)) (node (lf 16980549861) (lf 7231979450987862016036) (lf 16980549861) (lf 16980549861))) (node (node (lf 10994736874783047434250) (lf 900827138058944536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734412128261) (lf 8855355973274968883224) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 1062965523287736382) (lf 7852630117) (lf 7852630117)) (node (lf 1153060609606975708) (lf 9445561721537805353002) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 900803497552822404) (lf 3490079) (lf 9003074058645175894072) (lf 900803497552822404)) (node (lf 105564995961004) (lf 1116999922857476160) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028331806735) (lf 1008908582655885370) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 7231862345302922264590) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1745045) (lf 3440975) (lf 1745045) (lf 1745045)) (node (lf 66524816023607) (lf 14228488276) (lf 66524816023607) (lf 66524816023607)) (node (lf 778329) (lf 7822284280641524072506) (lf 778329) (lf 778329)) (node (lf 141303419363561) (lf 8781532965983954173972) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 319523) (lf 3416479) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 138552693194836) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 950356287928270862) (lf 15101305037) (lf 15101305037)) (node (lf 70926621122665) (lf 9003083054849314373668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 130304007577771) (lf 918823944785068062) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503794375) (lf 927836091842150430) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 6493992579054663139336) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 137455464202430) (lf 9445669807928862441514) (lf 137455464202430) (lf 137455464202430))))) (node (node (node (node (lf 1335431) (lf 17248952513) (lf 1153018270220517424) (lf 1335431)) (node (lf 34637770743823) (lf 123158389948512) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107132035271) (lf 7379535385880762466334) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 7010555456314998652936) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1679493) (lf 3178801) (lf 1098992666072973372) (lf 1679493)) (node (lf 12416606357) (lf 1080987066810892384) (lf 12416606357) (lf 12416606357)) (node (lf 44535523156041) (lf 1135030262943416416) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503521126143398363182) (lf 882783596854083598) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3825410057) (lf 3440993) (lf 3825410057) (lf 3825410057)) (node (lf 1531963) (lf 113261912113206) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 9298113881832055013440) (lf 8120901717) (lf 8120901717)) (node (lf 9445818464106941382832) (lf 7010528450110397169700) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1035927981531652258) (lf 13087752250) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 70922862583857) (lf 927836091439497240) (lf 70922862583857) (lf 70922862583857)) (node (lf 843877) (lf 950357389721616432) (lf 843877) (lf 843877)) (node (lf 9445854497302812360888) (lf 7674674288259443916838) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 936846584397135922) (lf 10000343173)) (node (lf 131404458762415) (lf 878304194132918326) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262138234951729288) (lf 9150485867354883948574) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 936823494652952584) (lf 7315742763) (lf 7315742763))) (node (node (lf 927837190347636870) (lf 3277117) (lf 8560226106682844512324) (lf 927837190347636870)) (node (lf 31339772796967) (lf 109961363914776) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353743) (lf 9298023799943902789678) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 8781388850795878055956) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 3162479) (lf 1269907) (lf 1269907)) (node (lf 1126004372998013082) (lf 112163071557696) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564270233) (lf 9150666034429723279432) (lf 14564270233) (lf 14564270233)) (node (lf 13724936103172250566740) (lf 7010591500505180471332) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7046832165) (lf 16107044931) (lf 7046832165) (lf 7046832165)) (node (lf 140750441922744) (lf 9150404799263056248856) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1062965522885083192) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 9445777892120896274470) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 1062950674377441336) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 1116999922454822970) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124497688531386436) (lf 9298275992726942973982) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68726792429645) (lf 9445669789237164769288) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1243039678052057092) (lf 3211591) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135801968418983) (lf 116558836432926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 9297996782744185028662) (lf 1744981) (lf 1744981)) (node (lf 70926084153425) (lf 9445525680646158417940) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 105014031999119) (lf 3252619) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 123158993305676) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 9298239993616737894484) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543))) (node (node (lf 96218878664843) (lf 1080953530968047640) (lf 96218878664843) (lf 96218878664843)) (node (lf 117111747322053) (lf 8265096191712208519192) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1153037517043269712) (lf 7852564517) (lf 7852564517)) (node (lf 17249034479) (lf 1044928579018129450) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 109961364447364) (lf 3227941) (lf 882809985133166652) (lf 109961364447364)) (node (lf 131954281685166) (lf 927851487487967304) (lf 131954281685166) (lf 131954281685166)) (node (lf 100949364644900102929465358) (lf 927851485944463432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 9445480641351349747726) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691192343) (lf 3391829) (lf 3691192343) (lf 3691192343)) (node (lf 4362543129) (lf 16912842876) (lf 4362543129) (lf 4362543129)) (node (lf 974871) (lf 8855337977568157040698) (lf 974871) (lf 974871)) (node (lf 141303419363505) (lf 9445777882225291624468) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1368227) (lf 3383707) (lf 1368227) (lf 1368227)) (node (lf 12819325111) (lf 136355548954736) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 950352990869733412) (lf 16980353237) (lf 16980353237)) (node (lf 113643749955258445950943320) (lf 7231889380094826070054) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11879686309) (lf 1008895937332641822) (lf 11879686309) (lf 11879686309)) (node (lf 8486430125394151096454) (lf 1116987276192055326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 8781388844198808289288) (lf 7449927719) (lf 7449927719)) (node (lf 70926889590849) (lf 7231925414389403238448) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 548869) (lf 70926621089857) (lf 8560118009296671146032) (lf 548869)) (node (lf 1433647) (lf 1116999920575774750) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 7379481342685233922078) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 747672308961034248) (lf 15638257831) (lf 15638257831))) (node (node (lf 1269899) (lf 3211559) (lf 1098982770468175932) (lf 1269899)) (node (lf 11289920815357227327522) (lf 1117002671837872200) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858267791) (lf 1008918478260535372) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167116) (lf 7010555459613533536270) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893319) (lf 3359063) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 112161863598126) (lf 12953526455) (lf 12953526455)) (node (lf 1777815) (lf 8855446063959214129210) (lf 1777815) (lf 1777815)) (node (lf 141303419347153) (lf 6494001601647080685604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15369347237) (lf 10940039198) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 7379409281792660979736) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 1098994318696153126) (lf 794719) (lf 794719)) (node (lf 113643749955257345633878072) (lf 7010555472807673069606) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1335443) (lf 141304224686273) (lf 8781505959779352690736) (lf 1335443)) (node (lf 61026049777679) (lf 138550009159804) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 8855274911780210950174) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 7674647250169005228040) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448981879698046982) (lf 3195187) (lf 1153049056546455612) (lf 9961448981879698046982)) (node (lf 12416491669) (lf 1135030264486920288) (lf 12416491669) (lf 12416491669)) (node (lf 62128917192783) (lf 7084369475098456277038) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 1098956382189092878) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307280490633) (lf 3228003) (lf 119307280490633) (lf 119307280490633)) (node (lf 67624059232307) (lf 138550679928886) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901705) (lf 9298239982621621616704) (lf 8120901705) (lf 8120901705)) (node (lf 16846332147) (lf 7010555471708161441828) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825524773) (lf 13690830883) (lf 3825524773) (lf 3825524773)) (node (lf 70922862567473) (lf 1135001674298916888) (lf 70922862567473) (lf 70922862567473)) (node (lf 942187) (lf 1062965522348212272) (lf 942187) (lf 942187)) (node (lf 2056315) (lf 936839987327369254) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1613957) (lf 3350935) (lf 7674701316454277955634) (lf 1613957)) (node (lf 105015105904783) (lf 954870335600754742) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893214411) (lf 9150503881753393463326) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 1152996279987961864) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3408193) (lf 8781713136357328388164) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 131951596797976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322191048) (lf 8855446057362144362542) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913489) (lf 8781397857995132813332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550660251) (lf 3342703) (lf 12550660251) (lf 12550660251)) (node (lf 173731159187514) (lf 136352327729216) (lf 173731159187514) (lf 173731159187514)) (node (lf 1007709) (lf 9150539935839179931724) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 882795691481989156) (lf 16443662549) (lf 16443662549))) (node (node (lf 7046897713) (lf 16912769148) (lf 7046897713) (lf 7046897713)) (node (lf 565315) (lf 8265006119719660945432) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 127557509644348) (lf 1597603) (lf 1597603)) (node (lf 114852675792889672658419804) (lf 9002803834970951778346) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 9445588750832151019576) (lf 13356032135)) (node (lf 62126769446959) (lf 918841539252813888) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432133) (lf 927841590339813430) (lf 14027432133) (lf 14027432133)) (node (lf 139104396091627) (lf 666610814203101198) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295408787) (lf 3375437) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 11678351406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974708232082422267924) (lf 8265060179407863906358) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111225898279995991998988336) (lf 936830091722719252) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 855771350710796430) (lf 3473785) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691405487) (lf 123159127523406) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321749) (lf 9298276037806919712880) (lf 6510321749) (lf 6510321749)) (node (lf 16712130743) (lf 8707800041680603316260) (lf 16712130743) (lf 16712130743))) (node (node (lf 6862972516324592599178) (lf 107213927727134) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412634141899923931268) (lf 9150593950447406153752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 6789041405042750504968) (lf 15638241445) (lf 15638241445)) (node (lf 16846348479) (lf 7674701312056231444522) (lf 16846348479) (lf 16846348479))))) (node (node (node (node (lf 1106053) (lf 17249050865) (lf 855780690384879664) (lf 1106053)) (node (lf 61026184060971) (lf 107214598930486) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877828) (lf 7084369466302363254814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 8781397851398063046664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3162411) (lf 1062957271447273532) (lf 11476787339)) (node (lf 16308953267) (lf 1080976073842098252) (lf 16308953267) (lf 16308953267)) (node (lf 131405532684431) (lf 1008919577772163150) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007367613317292) (lf 8781442890692871716878) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546503) (lf 3359067) (lf 10671546503) (lf 10671546503)) (node (lf 136902151184567) (lf 131953073193006) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023623) (lf 9150485886046581620800) (lf 2023623) (lf 2023623)) (node (lf 141303419314353) (lf 7010510435711887654948) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691307015) (lf 1597612) (lf 3691307015) (lf 3691307015)) (node (lf 1581121) (lf 8855148807692109463576) (lf 1581121) (lf 1581121)) (node (lf 8657838161) (lf 116009885728810) (lf 8657838161) (lf 8657838161)) (node (lf 141303956283625) (lf 9445525690541763067942) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1409359877) (lf 141303956119745) (lf 9003056039848619868208) (lf 1409359877)) (node (lf 105015240155307) (lf 864786796906020910) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107668971721) (lf 7822284265248361283614) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117024664621465828) (lf 7674674271766769500168) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 113811198697611) (lf 3408183) (lf 1099009158747635772) (lf 113811198697611)) (node (lf 101167016476820) (lf 1135043458626453624) (lf 101167016476820) (lf 101167016476820)) (node (lf 62128917192777) (lf 7379562416274619760686) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191861423) (lf 8707800029585975410702) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 972878684850667668) (lf 3228009) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911211163) (lf 113262180548666) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 8855355999663247949896) (lf 14564368585) (lf 14564368585)) (node (lf 9224480056519836713138) (lf 8707655926492527198244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288653833) (lf 13826023502) (lf 3288653833) (lf 3288653833)) (node (lf 96718788228421268288241712) (lf 8855220865286147522584) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 950367285460631602) (lf 1990885) (lf 1990885)) (node (lf 16980599019) (lf 1098969576328626214) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3162383) (lf 8560226096787239862322) (lf 1105927)) (node (lf 131404458746023) (lf 900822190994817082) (lf 131404458746023) (lf 131404458746023)) (node (lf 8634004080183119200394) (lf 9150539910550412492830) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 8560172030501967134728) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 9445831958406169002064) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 95668115193886) (lf 135802102669491) (lf 135802102669491)) (node (lf 1080987069898653896) (lf 9298239972726016966702) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856716849) (lf 6567833605142233874452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1810581) (lf 3482023) (lf 1810581) (lf 1810581)) (node (lf 35738356244527) (lf 116561655005256) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810643) (lf 9298239989218691383372) (lf 1810643) (lf 1810643)) (node (lf 16712114405) (lf 1071946878650122276) (lf 16712114405) (lf 16712114405))) (node (node (lf 1400875) (lf 878301993096364056) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 9150485864056349065240) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 140751649374268) (lf 7852597349) (lf 7852597349)) (node (lf 114852675792886373586534460) (lf 828755793951522858) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 110511187370119) (lf 3408159) (lf 9003056044246666379320) (lf 110511187370119)) (node (lf 132503030849709) (lf 1080969474624847936) (lf 132503030849709) (lf 132503030849709)) (node (lf 15906611405) (lf 1116992774689718326) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 6493992582353198022670) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295441557) (lf 3490125) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 13423181896) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 9298167919530025418806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363565) (lf 1153002877057728532) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6510092313) (lf 3219847) (lf 6510092313) (lf 6510092313)) (node (lf 106115691372703) (lf 123159530176596) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 950373879711924232) (lf 8389369941) (lf 8389369941)) (node (lf 2023607) (lf 9445777891021384646692) (lf 2023607) (lf 2023607))) (node (node (lf 8633913991695749628042) (lf 864780749256523806) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302198343) (lf 819749700785061918) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 666607515668217864) (lf 16443547845) (lf 16443547845)) (node (lf 140754267586750) (lf 8707746001783609655338) (lf 140754267586750) (lf 140754267586750))))) (node (node (node (node (lf 1597573) (lf 17249018081) (lf 1062946276330930224) (lf 1597573)) (node (lf 34637770743847) (lf 112163273670732) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455614661) (lf 8855256897381701435422) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121098345) (lf 7674611221371986198536) (lf 8121098345) (lf 8121098345))) (node (node (lf 1417355) (lf 3309867) (lf 1044949469739221052) (lf 1417355)) (node (lf 133603213631667) (lf 1080980471888609364) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416623758) (lf 1135023665873649748) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13503521126143666995246) (lf 7231952417295469838350) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 105565330604086) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 9150503900445091135552) (lf 1777753) (lf 1777753)) (node (lf 9445818464107210014896) (lf 9445480653445977653284) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 127005875364007) (lf 13087719478) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592313) (lf 864785696656195608) (lf 4362592313) (lf 4362592313)) (node (lf 140752589652184) (lf 1044951123436044330) (lf 140752589652184) (lf 140752589652184)) (node (lf 141303956185273) (lf 9445534697741017825318) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 7674674294856513683506) (lf 4630683653)) (node (lf 97318524477583) (lf 1135002774548742190) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769540) (lf 7527172388865490616350) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621449416) (lf 9445561702846107680776) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 113811198828687) (lf 3211577) (lf 8560226103384309628990) (lf 113811198828687)) (node (lf 134152767963284) (lf 100065759117336) (lf 134152767963284) (lf 134152767963284)) (node (lf 132505178595533) (lf 8265006131814288850990) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911023) (lf 738671706776043540) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 3260781) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 136351925076026) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 8855392028460266979400) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250681444) (lf 7010564478907416199204) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7046750217) (lf 15033172035) (lf 7046750217) (lf 7046750217)) (node (lf 141300197695665) (lf 7822239225953552613400) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 1071972721737187378) (lf 1990887) (lf 1990887)) (node (lf 2056379) (lf 8560172046994641551398) (lf 2056379) (lf 2056379)))) (node (node (node (lf 9597689991) (lf 3178773) (lf 855785088431390776) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 1008908582051905594) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 9298167906335885885470) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 8707800026287440527368) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243006692703223812) (lf 3260741) (lf 9445831973799331790956) (lf 1243006692703223812)) (node (lf 135802102669479) (lf 109961766567966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 8264979114614571089974) (lf 1728707) (lf 1728707)) (node (lf 70926084186193) (lf 8560081965106489327636) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 4228112399) (lf 3228021) (lf 4228112399) (lf 4228112399)) (node (lf 35738356146207) (lf 138551887888456) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 9298167932724164952142) (lf 1728715) (lf 1728715)) (node (lf 16980549845) (lf 7674701308757696561188) (lf 16980549845) (lf 16980549845))) (node (node (lf 10994736881380117200906) (lf 954870333587488792) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 97926681079912863791333380) (lf 9298077831044803428376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1153025966802100286) (lf 7315693637) (lf 7315693637)) (node (lf 1153060609606910172) (lf 855777391849996330) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 109960357789828) (lf 3293473) (lf 9445795916415010439224) (lf 109960357789828)) (node (lf 1080969475564880044) (lf 1135012670153392192) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61028197556239) (lf 1080966176693944378) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823917) (lf 6494001589552452780046) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408773) (lf 3457359) (lf 14295408773) (lf 14295408773)) (node (lf 3825655833) (lf 15033794656) (lf 3825655833) (lf 3825655833)) (node (lf 974937) (lf 9150449853951027707962) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 9445615752638705991700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 352291) (lf 3441021) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 131956428636256) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 116008006680590) (lf 16980386013) (lf 16980386013)) (node (lf 70926621122617) (lf 9445831934216913190948) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 11611234469) (lf 918841536971112478) (lf 11611234469) (lf 11611234469)) (node (lf 13490512007) (lf 954857689606422558) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 738665109706276872) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 9003074050948594499626) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597575) (lf 17248821441) (lf 7231979457584931782704) (lf 1597575)) (node (lf 61027123585067) (lf 131952939393136) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912455614601) (lf 7527109338470707314718) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 7674638242969750470664) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1679533) (lf 3211569) (lf 1153035862406725692) (lf 1679533)) (node (lf 16443187379) (lf 1080987068958376032) (lf 16443187379) (lf 16443187379)) (node (lf 53331750412365) (lf 1117024660526923888) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 936826793187835918) (lf 16175194347) (lf 16175194347))) (node (node (lf 84628054252196339615170568) (lf 3473761) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638710399027) (lf 116560447045686) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 8855446067257749012544) (lf 5973385241) (lf 5973385241)) (node (lf 9445818463007429755056) (lf 7231889378995314442276) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1035923583015338118) (lf 12886237248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8657575999) (lf 954857689203769368) (lf 8657575999) (lf 8657575999)) (node (lf 876645) (lf 950360688256548912) (lf 876645) (lf 876645)) (node (lf 9445854497302812229816) (lf 8560118003799113007142) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 1044932977064640562) (lf 11074084997)) (node (lf 131403519221903) (lf 878307492667850806) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769480) (lf 9298059819944828796958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 1044909887320457224) (lf 7449960491) (lf 7449960491))) (node (node (lf 927837191354310794) (lf 3309885) (lf 9445669822222513602628) (lf 927837191354310794)) (node (lf 34638441930791) (lf 112160387203096) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556937) (lf 8265042160611307880494) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 9445471637450629873684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 3211631) (lf 1269899) (lf 1269899)) (node (lf 1126002723126591642) (lf 113262583201856) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711884953) (lf 9298239987019668127816) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028083) (lf 7674674287159932289060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3825508361) (lf 16107724912) (lf 3825508361) (lf 3825508361)) (node (lf 140750441922736) (lf 7379535382582227583000) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 1071972722139840568) (lf 1925315) (lf 1925315)) (node (lf 70926889558125) (lf 9003074048749571244070) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134610055) (lf 3293461) (lf 1071957873766400056) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 1135009371618508858) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285802504266) (lf 837769597792239670) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429788193594314408036) (lf 8781695088973470040072) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1243039678253408260) (lf 3375433) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015642742935) (lf 123155906297886) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 7527136373262611120182) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153393) (lf 828743699323617300) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 87421510402190) (lf 3375481) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638307647519) (lf 131955086458956) (lf 34638307647519) (lf 34638307647519)) (node (lf 1663131) (lf 9298276022413756923988) (lf 1663131) (lf 1663131)) (node (lf 8121147447) (lf 8707745998485074772004) (lf 8121147447) (lf 8121147447))) (node (node (lf 129204361732267) (lf 1080971123154092056) (lf 129204361732267) (lf 129204361732267)) (node (lf 117111478853765) (lf 8855392002071987912728) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1062977069569114216) (lf 6778560549) (lf 6778560549)) (node (lf 17249034431) (lf 1062942977796046890) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 1138699) (lf 3260709) (lf 936853181466918972) (lf 1138699)) (node (lf 131954281685164) (lf 954873085252239432) (lf 131954281685164) (lf 131954281685164)) (node (lf 100949364644900102929432590) (lf 954873083708735560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 6494019603950962294798) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 3424597) (lf 3691241495) (lf 3691241495)) (node (lf 8120705081) (lf 100067235512366) (lf 8120705081) (lf 8120705081)) (node (lf 103367511432038938879508502) (lf 9150485882748046737466) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507191877809) (lf 8781713109969049321492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1400995) (lf 1335363) (lf 1400995) (lf 1400995)) (node (lf 105015911243935) (lf 138554572243056) (lf 105015911243935) (lf 105015911243935)) (node (lf 1810645) (lf 116009483075620) (lf 1810645) (lf 1810645)) (node (lf 113643749955258445950943288) (lf 8560054953404329705510) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 130304007577765) (lf 1008913529518686238) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 1135001674701570078) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 9445471630853560107016) (lf 6912794663) (lf 6912794663)) (node (lf 70926889525345) (lf 8560090987698906873904) (lf 70926889525345) (lf 70926889525345)))))))
set_option maxRecDepth 524288 in
private def p35573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449c713817706461c8c0638289116e22a44ae8892a2ff18ec2fc865f0b5224c44b68924a2f720f41538e2e8fa71f4c2a987daa2eb22e41a1516d87960faa332c0670a2918e61e5915d1cb638f472b87c50baa013c70f817b1ade198c33286390d7a1b543628e550c021724317876112af1ecc39749378c0218ba41fc8d71286256241ec04f1c3e38f41d0915d1cb601148b681f70406385c8938e5702ee1f1441e8df10542389c19188b722ea0d1241ec04f1c3e38f41d0804522da080c8ae8e5b1cae1f140c385d503ee385c31e883d09ba137c72683cb07d611443318937107e22f41a4483d809e387c71e804522da080c8ae8e5b1cae1f140c385d503ee385c31e8177224e071c0d68e551c1245ec32f8931126a20dc41e888f10b6255c0ea873d0006002c18180daa2f7181c8ae8e5b1c7a395c3e285d50c7a05dc027817b0d7a1b1431787710e7a254c41b888f116e075419080811c9237ac1279176a2db013c70f817b0312179c0e38e54a2bb45740fb916ca2ef01840cf516b8336067400c85b503dd45762f8817b22ba449c70b8177009e387c71e916b116e223c15488371c5e22e41d08342a2d7385c191916aa24f385c0278e1f224e08348bb80611bd545de70b804f1c3e05ec1039127041e067c3048e58908f211c49d4889907a2222495d1630c7a22642d488471255458e31e81d2a2af1a1c8a5c64312ab19142b148b783a618f41018e5690bf221c182c96f1121013e0fe885f060a392411a817b009e4572182c85f22fe45ec182404fa2ae37c42f88e5b03fa217c8a485e70876458c8a58e2f1caa1de42e585ab22aa385c8bf8e4d006e0f1c0bd819d033e013c0308deb010225548bb8e4905b2389c0638723001a1ce445b883492ab0ae48ab8df10be2396c0fe885f2292179c21d9163229638bc72a87790b9645fc1828e4905b225528aac17b045a45f40c485ab0b5a45528bfc1fd02f605dc0bc8e171c4e08b48be81890b5616b40ce828b21b945f60078011033e16d40f5517b83fa05ec18e91771c2e08b486e81e70b5a00440c45177864238f286ec22d03d10c168ab81fd229239348b78e5b229638bc0bd80450312179c2f68e551cae1de48bb83051c792556713872322f61ce445288b792da254a182cdf109be176c71783910f8a1cf44aa8839116e437418251778bda395c2d5916f1cb6217c0fe914b1c5e05ec15c81a1033a0184103822d1bd6385c71e808107221f148bb8344a2f7031c142513f842e44fc70b5179907e22aa89fc207044a088c89f516d8be245b28bbc1d122eb456c45c517383fa45c60bd8188a2df17c40fe916d82f645728b5c2a31c4d45a61e5804d0be60f9a8b3ce5d22cb1f9472c516389ba137c72683cb009a17cc1f4485f9c1207f48a58e2f22c206d472a48439086217a8b0c1fd22bf05ec2f3915d808a06228adc96d111d455e0fe817b0092455c72b85ed03114566443896f114d455e02481fd229638bc0bd82a1055a38f47138e5b0f8a05e439185d5031216ac2d685e71caa1de439b8953106e22940da8e0922ae0a1c18e83231c2e02240f6515785720aec0ce82351c9145560cf801903d5454e29791518afe13ba8a7c95d11a9452e0bd91491c9a452c008802d009237c414d82a91c4e396c71e8179018e1c8c26f80dd10ae20dc4528289063a0c8c18f8e171c92453611781e6a2974524726817b03120a9c14d82a90b5a172c2f68df11c4e396c71e8e57018e137c0bc87230f8a1cec4a98837114a0a2418e8323063e385c724822f03d145260bd804d0be606228a3c935228b257443e51438bb200d40c251418ca202540f6513f9bd63964047864d03d544f6330886d911e25b4498468f8ae614b42ca468d8d1a16b434740c192fa21b205fc0bf0032030289cd13d227212ac24e8b68a27b44e45a984a1169944ee2558615219544e65ac8b5f094a2d2a899c775226539461e3803907b60f5c728840709be37c289bcabd167605a456b4e519cb6101c72851358c32320a899c6d10f7e359a898c0950ac544be39485e30eb544b6048856291cb023c32381ee9097258c4b288c88c6f18dc61e8617187521264b389691092212c4728869082613ec08f512b92ce44a64a788e4a24f382470f82091c2d18de30c861b18b118d631b85ab0c694496389827ca247135429685149bf706c40d28dfa905714dc4158596a24312d422384929e5f04ec0af4f2b9e5e115c795511f82ea05cc0bb8f04a23b10a420c8514a237193435d4da39b46145288cc64f03d5445e19f91158f761ee42e44441828a00aa21dc4410a0610ea889c3cb09d217bc1f551118c9619242b141318a7a04c2887c13d027e00aa886c53d0265442e48d910992ea23f2883c97512354416675865b19dd116e222845aa207113424c51018a2a1f9c2b150ff87e6111c2598492a1fb076c19e50fb87e6125a87cc7b70fe143de25f90f58aea164a19cc64d03dd04d60f381eb0282193c3288562825704d4283812a866f0ce42b08336a1e718f432f50f18bf218fc34c50ef84a2068a876c5e30c5919b6336867f8cfe1722875c66f0d021722874c14702c1439e29582fb0f01439636386c32141438e5a38b7921c305b457144f589a213d42a184e4a1bf04ec0b050dd9be2046c71746c59cb2395c3628e1ea1b7021c0458562a1b305dc10f832103a5) (ReplayFast.packedGroup 6 0xe4489f804f1bf205cc6b78321034e07047048e550c0e465c6f5821d01020744448896f118231e415c833498f3060462f81a105f2006c033806518f20a6429f872b0a29467638285e10c0e18ba8c4c22d03ce00640cf515d83020b643038235033944fe89f81f31c2d44fe89f802d009e382471781a71bf144fe0168e2f009e37e471e818102e6070472a8607232e45746f58e49010208741c8832103a2224c447895d12da21f445c913f068a00d41008df11cae1f148c4519b9cb237ac8ccc63f044202040ea5197846e181c8bb48bd90fe0d144a188bca3271d343d587d4a3130a9472d5187810208640ea517b8bfa1a5a8aec181046a0b640ce513f805a38bc0278df902e606142e981a71caa45ec70450d990ba250c43f4e518ae613ba066c04f1bf208b40d38e08805b0334145802c92b315e42cc43eb811e0faa46cc5850fa911be0278df902e643640e88e59010208fc6f543618b46064a19ac15706c100b60168e57009e37e414f8e5b0bba033418e81731c7a1f14237804f227e37e2196d15b10f100b6066832d028200b2196c0cd230e013c6fc81730c860cd43d8832d1c7a385c724829d053e37c472d80350bba061443c888112da245c44788d921b239643798201009e37e472d85dd0d121a342f585e108a239347288e54805b35bc232802c8e43245c46c43eb846207aa016d18704020604016864707d602240f543eb819a191c1959187009e37e411682331c120fac34585e1035639521f5c70921f100b6390802d001e385c066831d230e060419e83b107d6256443c896d111e09dc0278df902e6081c11e88b703a525660278df902e6256472a85e10d1616d431787931cb617740c243eb809e37e40b987050de6395472c89590c7e21e44b6888f03a6081c10d83ea8e43028403f8e17019a0c748c3804f1bf205cc390868d0e0a1bcc72a8e590c7e075c449895d10fa256489fc035053a37c24acc04f22ce37e241ec17303091c860508d6f0b0a436a237c18510fa257445d834688cb1194237856287d7066c70442cba2b60752066c04f1bf20a7c72d85dd053a37c401a8e3d230e06040b9818510f225b4442888f0e42033414c82b905960b347248e0907d6385c0f980890e6e079c89f864d046239646f585fd08d7014c0c943eb842e0c840e981d10b4600240c940cd809e37e40b985dd006a061443f894310ba060406280cd01ba00a400980211ade137426f8e4d07d620f470b43eb83e61cdc8a085ad0c9e0fac2358562907b137c726804f1bf205cc2ee8035030a21f44ae88bb126a20f42f285eb1caa395c3e290f3068e1cb4368832122b920f626f8e4d09ba00a4009804f1bf217741f5883d08a2395c3e286638c7a198a39cc3b1047609f239bc1f303d91cb635f91888e43461c14e8df11c7a0a7c72d87370ee20a3c0278df902e6177401a818510fa257449a887f128625648c98e550eea39741db831b022e0a5439687210b8616bc42e81811ade1ce439d84dd09be393402383e907d614f4235843f21b646561fb802a8e73013c6fc80350e66037a39bc7210b7a16bc0278df902e6177401a818510fe250c4ac87370e721ef43e087c509be397472b8e4d0e1211b434351938e4216dc2d7804f1bf217748c9862f0ee21e5c39b87c11cb9464e0278df90bba1af437c87051cb2395c3e29188a30f06040278df902e635bc70f81a5037a382472a82cd0c0e068400d806700ca461c14c829d053e16bc3958df11cb6145401a85dd030a1e644408633122e0ffc88e88d91c9a46461e384df07b1461e70f804f1bf2069470482cd030206f472a8607034201846f5801f033a081c0b9831d05260a7414f8df11cb600d42ee91911c2e06140f2887910fa17244b6895d0bc2223c45d91871cad46460b9808103a2224c4ae887d0309463e0409184a31b006c14c50d98c7e436241bc5e9009e37e40168039006a39346f883cb09d220da8c5ce571cb21b148c4c63b0cbd461e18e804f1bf205cc8b18e170656392471e83930f8a0d128c2c17303a1460e2978514a3031e4c717517f8dda18c28bdc60702fa013c6fc81731ade06142e585d90bba177c72b8e5b1c9a1ca41e585c90cd618bc3188789223a0b6c03281a0a2cf05cc2e98184a2cb019c0d047a58096444a3cec79d0a0a1e92497c95d125d05260a58149005545768b38e489073224441c893f0d2d449e4be895e916f18fc72c4835906a00321a1c31d068638f2452c5850fb105760ae80b890d7193c2b1484d92ba24d241ec4dd09be39341e5883788da0faa31cc3c70bb6137c1ed404f808a013a2eac96d11490626426886a809f20f47178e3d22ba396c0278e1f02f645ec6f888b71cae1f142ea8e5d0fa61b6414d8e2702f21c8c0638639106e229414483231c2e06242f381870e3e32822ead15d1cb620f471785d50e46449a2eac83d1c5e1754893c29b1c4d175645b915d1cb638f472b87c50baa45ec6f8804f1c3e05e414080c70c7220dc4528289063e392489385e70be6395472686d5078e45fc8b251279c7a45ec6f880c702f20a0431c8837114a0a241918e1702f606260fb818892b71cec06e89539086256a31cd15d1cb638f445b8e570f8a17548bd8df11262254c39d84dd09be39341e585f307d6114431c48b7a2f637c441e8e2f1c7a457472d817b0bda06240fc829b1c2e)) (q (ReplayFast.packedGroup 6 0x15ec1ee84ec866b18343058514857f1edc0c2c76f0fdd013e0be860d22c900262e085b500b6067a003c92310d100060008e1f000e39241cd80090002387c103804f1bf205cc1b08e2f030a37ac0d28e0904a2090c72c8e170c7e074c448896f113e09ac0de86bd0d9a1b1472a83991cb906160008e1f009e37e415f83611c5e061472e846b12ba0cd2235c3611c5e061472e80090002387c103804f1bf2224c450918f04d6385c0de86bd048a395436283998c0e1e5c1b1c5e10c5d0cd600480011c3e00b4713804f1bf205cc43e88a9037a395430383350f2e178c31787012226395a1b0c0011c3e013c0dc8df8830b00240008e1f040e00b4713804f1bf205cc0c28e59048a385c0409185112622444ae896f10fa22a444f8361066b396c2ee8723066906160b986cd04d6228444e895d12da21f4454893d06c6061400282890b4e169434b43638b3a167c34b43618002387c103804f1bf209ac0d281bd0d7a1b347048e551cb218243c983438bc618ba066c5e10d1500260038e49005a0e647134001800e39240168e27073200b471380011cb61c8c0278df90bba081c0b980cd1c2e0024704823706c637ac04081d91126257443e88a9066b0d0c1444009819a385c0168e270002396c391804f1bf2001c724820702e60b0414388ab1286222c44a83351bd608fc72c863f0bfa002219ac08100a60d840ec40cd805a389c0008e5b0e46013c6fc80071c92081c0b98231045a08cc6f58e091cb20b0402985fd050e45640c94001809e37e423580010b96177c2ec85d31c9a395c72a8705019a07d4323846d0d1503362358001000e39240168e27009e37e470b8329019a37ac11b8e0908de0b04449895d066911be0038e49005a389c194820708dd0cd62d08173066903360038e49005a389c70b8329106e013c6fc846b0002174c72a85d91cae081c0b980a30102097c0ec919d11221e4c3c7896f1c5e397446080cc906f11ac000859d000e3924103802d1c4e013c6fc8173046608e411f8e171c1237ac19482c100a602040c9885f03b111ae0038e49040e00b4713804f1bf205cc2d183631c120b042358e59046608fc70b8deb0652014c0c9888712de2244237c46f1c7911ae0168e27000e39241cc8207009e37e40b983631c12168c0168e27000e3924160863f1c2e08c46f580530326221c4b788a70b4e0a1a1b1c22d047222dc70b4001800e3924103802d1c4e013c6fc817300020d8c16082bb1c1238bc1168239046e385c72c8deb065217e40408e5503b21e4c449919d12ba395c43e911286c717dc0278df906c6396411c8e090bf639542f186f9034e460431743638b4a001c7248207005a389c0278df902e617f4704822d046e385c6f5832901020764449895d066b22a4143400188d6395c19a80011cb10cd60038e49040e00b4713804f1bf205cc1198239047e385c7048deb066a0b0402988931112064a000c46b1cae001c7248207005a389c0278df9000225bc43d8891114e0cd470b836307330c7c71e4363805a389c0038e49045a3824160804f1bf205cc1428343800a061219ac1730652458a066c0071c92081c0168e27057603341cc8e1706520d8a000c46b1cae081c49f80011cba1b0434b4001910e0cd472a878f0e1e178c0038e49040e00b4713804f1bf205cc31786071c120b040c9800106850cd60278df9106e38bc71e8335006a0aac6f84837809e07046fc446b906e0d0e71e8335805a389c0278df9000e392418f820702e6061443c896d110a223c0e983351c2e382411882c108d637aa004c19300120762003c343000e385a1a1c04f1bf208bc1208e1f057f06947044007809e37e40b9800712ba224c1a18e1f034a3824127824d2335001e0168e27009e37e40b9887d124e0afc49d8235047a382472c81a70c7e17f471780071cb6444c89f8e56800f05cc39180070309444e0278df902e6457249dc2bf115221f40278df902e6387c0dc81a51c5e3824127824d1cb237ac8cc8899118624ec8898e572316453472d915d8556450c6f8514d8f8a38f2889c02d1c4e013c6fc8173229a396c3918185000a444a8a6c04f1bf205cc89fc83703090afe454802d1c4e013c6fc81730b420afc6f880c722270a241918e3c857f013c6fc85dd1cb6176472b85df1c9a012c2369112800f001c2d4402d809e37e40168e2f057e06e470f50dd808600aa6b7c647011207ec0f64c7b8126158a630c22f0c8e07a25cbc08922990d0e11e88b7009e37e40b98207047607540408dea857f0afc0168e2f009e37e40d381c11c12457472a4335840e08b42378e16857f0cd414582bf066a0c740168e2f0302013c6fc81a70382382472a8607033a08b470b9189111e25b445c8342872314ec28a4343871e0d0a15fce49227e00b47178181009e37e46b790dd1c7a0e4463082f7057e0be40e08b971c1231ec72a853f0c0e06840338065231b1d8c28a5189805a38bc0c0804f1bf205cc0d381c11c1239543039197033a37ac103808103a14376145833498f3191c86e433598f2392489f802d1c5e06040278df902e6069c0e091891c12395470b91971bd608740408e3d07220c845ca81d105ee22444b788c106690b760c0872b05ba46340d04c799c9238f463c8e17231344fc0168e2f0302013c6fc81a70382382472a8607231131e60c0802d1c5e) (ReplayFast.packedGroup 6 0x245c43b4855922e215242ec94310b916a64b685a8906b25b441a491192da24f2427c96d109d16a649285a8921f24a42d4454d92261532486c9150a99242e487854c921324442a644ff921613fa46ec90909fd211648684fe87e323741f8400d908a003241dc83b00190b2e31e81770f8643cc1658930a37f161c8df529582764a4e0828160a1cf1d7c87352458a7e49126f5c3111bd50e6626a839885bb182c16e4639806e18e28ccc17723310fae0bf83eaa2ef05f48bb48e582fe239288cc17f22310ce60bf833887c70f2c1f143e987960fa2397c4d90e5d033e26d80ce834305f40d041a382fa068a0f3c17f03cd067e0be819e833b05f40ce419b82fa066a279c4d509e513b626a84ec89e31354278444f879e113a1f2c3cb07c90f9e1e583e687fb0f341fe41ef82fe07ba0f4c17f03d107b60bf81ec83d705fc0f5429983020a6292dc53524b548763d5921ca40f0dc490349578ed2255a6b7c17f1add465e0be9196a28305fc8a0515583e2455287bc53521ed4a4601580e9020604b2947c579251b14d42cb528b8fee46c2944c5370b2d4a1e2bc92858a6a130c2ca52838f6a1ecc35287491cae1e72277c5310afe135407a84eea503154c0a8475182163cba277c75109dd464e2c29192a4ff18ac3cd527d807601ca93dc18d1c0937c61c48df0a4f3178c3ad85b70c5d49de07e82c8906f1db441b47538ea61d0c70452758f560612939c7db24de1f5a938c7451c1149be33391e4a4db180c31947db8ce61d543ed526b8a2604ba918c3f30a2923562108514909b213446a48e3a462238a934c97911df248c4774903920625e2933c3ef08b61044442c88511d149962f38630a4c706347d852618f3e1e8c3a08748a4bf221c207525d8986166a92dc575097e16524b9c5230ff625ca92cc2f90ebe1e0292bc575096a11c24b9c9730f9549564b0877ca40b0c24902525390960eba928c74d0f3d493e3d787ad0b9149362b087d8a497259447152238aee488a924c06d15dd491e2bb88250b2d22a64ae88a8a48b1d9c18887a2a4870be4920c75f0f094536299914c830b0e240c244e389a2138a91fc577244d48f632091e4a477185c30d8c80a4730f4c862523787de104a91ac6eb2467258c918c965129548be406922d8ec61e7a420c00d122e21028a6c757229948ae1f9919aa453144409649039246240a913c5390b2d383e03180bc9bfb397c6fe81ab1c1d23c64be88f0a44b09a457c48fd82fe23f2911c825119d0d8626a8360a4431ab43f8494d929e253290fc7550fb1487640687630fdd11be1c1846ea43738747c381a91e4d48660c68f86a29b13542be914ca42f06341645215897643ea44dc94f113525ce3c082e585ca25ca909c88f118d46868fa8780a1bb039486e40f781ee4682908c14702cd483e2238562a41b1ab4419520b856e0b3415a51e189aa15fc07a91e085cb25d44b042e385c6144c1725209903a0ef2903c76f240148160768109240714cc0975201902647628ffc4d10e66139215fc37d057d47f629c91fb82120c248d951f9891202fa6f8c5551be147de24d8598a3eb44244b051f38ede0dc43f751f1827647be088838902c1454e26a9152a3db13441e984e0a24f449c16348ad92fa22b28f5c579103e165a45bc57f116d47a635991e4a3cf0aac0a85127a24e22b2483c97d120e13fa8f2c7690eda17228f1d18906ee144c3f7515189aa45428f0c53309dd233e26185350b25233646788cca3bf03440a851dd81d6476e2c2815091ef253c47b51d98f561fba8ebc7570afa1f528eac3130255474e18983c2a3a30dac1df51cf9052471a8e6c6150cb642828e5c38321d1472640891c78aee165a8e2c527238718543c251c180ba01da0f2d11503c90dbe09d836ea37f14842578590a37b13642b141e586f20cec19e829703c946ee3038630a37313548a651b7a1b600aa8dac0ab005546ce075812ea36314dc45051af8ece1e7a8d6c5750982164a8d5c51323530da48744e5189aa39428d3c37b21d122c64b288b090cf24744b28866a34b196c86b51a38eca1d842e451a181ce00aa8cfc5850f621f528cdc6ab0921463e1bb918b8fde15840b0518986ee437a8c2c7b50f6617224abc4d912ad46061109018a2ff1edc1c187f4a2cb1354277515d8bc21a22275c4d509d524864918920a2b316143e8514d81da13ba89fc38b22271ab43f95107821e01f61fb851480f701ec007807c9cbb15dc3ea47498c4a1d2272dc6010bc245fa72cc6b30d6e172272bc7410e9e1722726c28b066d39263d483410f95389e18a83bc9c3f16143eb4e178fda382634f86a50b9137e629f812e86df0dbc6f8c11102c137ae29f86c4927715e40a849278a7618ac3d148ff8206041c015482f8a6e20ba47ec64703d523862c086790fad23060758150916f03b40a841e583ca1722074c0e901c200aa455c579114f14dc40b8596914315e42cb489187e610fa447c97512e520be2bc882f0b2d222e20a888791fa22164ba88e090fb259447f487586f60444874486591fa25d443248698f6e1d8c40c836b0fdd168629b85a090bf041409748378c021fb2410d10712e51d263b1861f0b921ed434f87ec8d8b042409745dd8e7e1d242e445a5924621d22d0c5771042165a2cec921124625a2237c10521d111ae0a28160873314bc2bf84ec86c3))) (q (q (ReplayFast.packedGroup 6 0x190433f53a98b021a143eb53a78f6e46ac3f753a58912132a23ec44508f94e8e33d87d6a743076c19b539f8aba1fc294ec10f25394e7628e852717954e6e40f93970b2e4e662828507231d21164228784a72f15542a98377258e4e561bb87eea7271ab438b536d8aea4db2209c58907de104a9c8c7a90cb61f3292ec53524b94e3e05b8162a71704f42278562a6b30294486d35902b123b60a0815090c715b41e988ec89eb24344bc44e78ebe4dc2202c7b50fe9100e06481148803148c9c5418989a2100447d89052212241c0c48961023e10143c1440189a213d42738403023e218c0c4890712d61002201c4030816241c9c6c95f0f054e2e28e852b17b94e262b684e4883b10bc20e85149ab71814301851484a7094c2494be197c214946ad425384a612429adc5e326b54e1e33c867b01414e162b392d2a70715b4969538187a6138a6a3c56f0ae2351a9bfc7810b3b16742c3537d95922b8c9bdc16b16f1446619d9119066d4de63d887d726e60cfa9bbc3d308b54dd625e8598a6e707ec47e53718a3a4dbe399856f25a54db62608598a6d715840a853698ac24a029b3c141265d4d961ef80f307314d3e9a78436a567488c2bb84c10cf24acc47053638b0219e423853618e661e02941c7630fde4a0c3f9535f802201d28d7c30f235d003646d800ca6bb1d343ce535b8bc21f4a487c0b70931195e32b890e8b5316a4468535990e611fa9abc08903d54d563579353896e12529a8c05b24f9385e9378e16a69f01048b6534da676161440987ab0fae17a40a0836b21f20cf4900864102fe142c8f2934b879e158a9a4c5f10eb54d1e35690f8880310043c15345905a249a9a1c3750d721fca9a0c60123094cfe2898166a67b46143f65321900a4c8291ed33b0f56204c2c287d70bd2480491e87f0a677204c3d588d8a67319042e45337903248b2998c14126614cd639083d6a6671dbc35a9326a6630a2c997c7b706754cb611c86baa6570c0c30b8786a653160c2b1532786e246143f7532583764032991c7f919394c863ff8ca2a63f20f446d8882a63b14e4450531b8d6a1ac42e44145828a02b40af5319890a057a98bc3fd0a294c5629c91c8a62725c43e348ed89c223b4230445b8ada116c47684e0a6231ea44854845908a25a2987c05700ed4c360838076a617011c27653098f6e1fd2983c3f309214c16489924b10ad4b0632d92c108b149be339926ea607111448553018a0a144c09652ff8b0a1cc43ea52fd808e0f9297dc3ef172d02c62b3851909520f4c95140ab815602c4015524d8b0a4932143c061050d4be694a8f2f071602f2926d24d23b54bde30d9242a5eb160c979d10f02a14bc629f831712bb1d8c4ae52ef901a1eac976c7630fd90a5e14b872ea5d717cc8b652e9820a3cba973c54f02a14b96157912f056d4b8e47b891ea5c3011c8b652d781d64b5a2a5c54b08bd4b7e0839290a5bb142c2b152db87e6132a96cc6410d154b5e18b812aa4eb204493a52d58a1e1262445c3d30ada222c27152d3a3421392968c0f509d94b3e02383e6a59b240c3e352cb81663cba964c08501414b1e2898160a55712ec95552c582223cba961c45f2583152c3e352bf8ede0e243fa52b782821ec495b52bd80ae01d295dc38325731edc3f752a582821edc952487391ee21ca03ec05f00f94ade3eb87d50ac617a4322868aa56b195423052b38aba11c402383e8851f1dac147872ea563436c050441389fe44a420949658a5a2592957c5b70eb5221e20a828d910e1382086c10d0519196632c87c6a55b47943f65111a2221234227524185f64902955c3f309254aa61f7847aa54f01041f249638226258a885d10b09c123b64768900a54b1fb42418562a2fb45f479752a389c6442448d8586a4bf15b41e9925f09c54a8629691c8a53f03d43ad4885881e221422c529d821600aa146c28d019d4a6e2f783e68a5314a43c25299a3ea138294bc57710221662930c447092148ae2bc8594a387159c3fd87330b0e442c2725187920e23ea8bec0a308f545ae2799169056d0c9e193890aa2c71eac3f85143900a470a487c841121d37ee4088dfaa1df204415f4c798bca0f9a42bcc790ef920d641a88569bf71dbc8ec4c7989f2103a630c7ab0fd91d4e3a987ec972f111423c497d8bca0f8a4bac03d008213b24b9c11312df017428a496d8bd217ac3cd850f086d25962b9859292c70434015495d902a4982495c177125521262b589728a5314a4424413582fe04d23a4c8150e91253e25d922a928f204c8e8494382fa31e249ec17f22d51cb62e6872c926707cc5cb492982fe318239bc17f0e6d24960ba9186924706bc6fd491782ee458a2c8c17f22f905ce0b99142850f05f4877417982f20a1a144c17905110a160bc8284832705d40c941d582ee07520e8c17703a1075e0bb81d683a705dc0e941d982ee07621ebc3c707ad0f661e383d887b70f1c1ed44e789a2139a23dc58908f5139626884e489c3134427045878b0e16420acc58b02b112062c4848088ff162423f44798b1211e223ec58908f92436491890c908b248c422483b92ba20ea42dc95d10b5234e4b788d290b325bc42c487b92de21ea48ac96f126523b64a788ec91bb259446e488d92ca2232489c96512c524264ba890891d325d4474490b92fa242a461c8c3128d236e46188da90ef) (ReplayFast.packedGroup 6 0x9940c68f8c800b1614002467f85320ad2002ca11247a16fc2d888130f561fc400283bf0de60804345433381da13b20a5c14b034e06fc705414b9c6206a47cf40058f56204c508923d079e480428585630b621fc434280051e7a0ccc0a540058f56204c3ea94030f56204c4708a11247a48043ea8017003e00143b68505243a481c2348593077a068414f833723c60c4c4a3807327e6336c33f8f34945b253448f4a11a4021db440987ab0fe2487478780051c0228440bd817d030206f40d88f08942300140bf8181066e05ec0be8f051e423c6479a8f371e12085c33f8a2d04da2842782ce01002a05f40c0801d0356336c0e0807306263e42700c17f03020cdc0bd817d1e723e5481f90491f960c8410b8a11145a06941368ffe9beb17ac2f787d29be737d40de81b1039237ca6facdf5038606ac7004df5a7d637d2739c64d26ad38a635584c70e3d380e91d9135193d336e66d81c30356380a66dcf95035238a251dc4930d75284e15b80cb81960a6233fcf3706423c622a4c26d03390d162f687d2800b204c3d587f11e3a19041a28005050248043b69207077e1524509867f04720672509c2810f56204c3f880051e3a19041df8549066e2844509923c9177148c25693fe8cff39cc7bd831f1ef10d1640987ab1c3e48043b688130f561fc490e88a92402001440987ab0fe2190445d867f05820a0490e920727f2152419b834527fa317a1a2c2c114760ca41a24cd9835606c47924a3b947628f466d926f0c2e336233fcf050cfe3c72454c6ed06c519fe40987ab0fe2190400282810f7a0e3c1df85490cfe4d6c2f685eb11523fa233fd20110261eac3f8864105020cdc002876d0ed24874379868b0cfe0d8c9fe467f9422284c33f4f3d82fe1934a0081ec9e3b204c788c7ab1c3d3c3e4a386f9077d3c1640987ab1e0a387a63bc32318ed3c163d588130fe200149fc86f304f20a043d588130fe200149fc86410a920cdc90085130a0a08fc45d81b503563cf47a28f1d06260c8c8e7816527e52a06551861515011526119854927d922f600e801f23c922ee2f693e922e1167e2f69170800b204c3d585850fae00140fa83be841706ac0d88f26800b481c90087690eda204c3d585850fae3c3c90e867b06c61f54a0286810d0a1d5c3f8864127d245b43de838f000a082c7bf8f7b1ef23c147c58f7c84170a0419b87d70416167c0d58f1c8b3f0b0479f8345863e06ac78d420b85020cdc7f493fd1ead00161408337240e48043b4876d10261eac2c287d71e1e487433d83630faa501434086850eae1fc432093e922da143c28287bd071e0d1421b820b0b3e408400288a991763d62002d0210cf61ef445e8323000a3cfc7ad88a91ea922f60d594068b3f167c45e8e7386460ca47d148bd917a001478b88a91e2100162e98004917b3ec47d288a98dba101c67e459f9f6e3ea44548f12868b0a0419b8f0f0cf619043de859f068a4ff479f88bb05823edc4548fa89177420485a88a98bbe00121a2c5d3000a22a443c915b0baa0d1419481ab1f450d161a285a70512002c0e882070d7612240d58fa3043a39ea454c5d3107a00e40d58fa4868b075c0e98081040e1aec2448e9b042e39ea002c323068a001445d88b9228a456c41e800303ad167e787867b0c821ef4a038323068a22f445d88b91152456c0eb81d30016020410382850d7612242cf8e72a80f3d14786902186523d5e1608f3f947628f48754f0f82fa068400f90ea917b169c1918345117622e4454915b051205e400581d1040e1aec0ce84890b3e0634787459f85820874736420ba80a0e3c45e820b0b4e167c7a48f5706460d1445d88a9051205e406382bb1d720aac79f459f8b4e167c1c78005211641fc01c8329107a501c43c826d0baa06740bc82c11f4d00162d3859f06460d1445d9145115220f40028288917b42f484b8f650072177c41e93fd11793e2e18f83450ba600e445d91451079082ea028201071e082c7ab81bd2041082e1949407068a22e48ad81d3040e082c10b819d1f15501e80981bd1e9150160ff82a90775500e15483bca80300948f253ff900a4dfa9fed3fd06520c7c7ee53fda1020c8c7f453fb848a06729fcc813077d4fde25a8592a7eb185485353f396664fc655c816b15a5251e9ad862e8297204c3d587f106760cdc0a5864d03d608cc4a353ed84664fb29f7c59d0f094fb632681e89eb73d6c1608f16a7d706dc7834027804e00a48f253e9802a005c8f242878c120a1a9f3c5730a5a165a9f2cac7095a2afa3a9c7530fad4f8e3f887f30eda46129edc5110216043c9ed8492a7c315a42c353df8ad212b42c353dd81664f6e056802aa7b3131c38f84890e2d4f5e2dc85bf0d754f562bf84eaa7a715fc4764549866e0cec0a581ea88f3152423c51b5a7664f1486f813b02c603cc08791b4a7a3154c2aa833ca79f0cd40d153cd889a00aa1b0c52f06c14f2e40e93c986ee0efa985c04326151d4e3d5926f0ea513fe23d88f709fd11069d9816502c6043c22053c7a3ca1fca9e2c57f21be4ecc09d8507021e058c2768085008e00aa9e1c7a90f954f0604280bca77f46148f4c7ef23d21fc29dec4bb0d561c729ddc13b0b0605429dcc58526d61f529dbc14702c54ed6283851108794ece0a1810b02c14ec6282843ca75f042c8d453ad8b0a4eae09d81508cff)) (q (ReplayFast.packedGroup 6 0x525608780c90055524e558939182da2b127e5c17d1f953c7617c8f1ca65715c49c851438a564caa290c521228544462a891109117146c445525f8a36497a4b6c5e112d91e0e2958782833305f40cc4d339a5634ca696c4a71a593cfe2818f3ea74f0e0c9d34be188022f82920c52b24810fc61e483f0a88b159ca2248a98c0222a29fdc60927f54fde2ba93f69a8b01946a2412180b20482700c64d1c014e76295939ca6630df4998494383ea250a499c17f126524a60fa8928a92304148d454418a5a5102a47c539239d52361498956a79b125c24a83fb2799522e8df84af123e25343755489903a0eeaa43c76d0ed2461470487f0a30713548c151a18e66468427054858ac644460489110a9070adc15787290eb51e0e3af82fb0f0552060a3815ea5a30f2c2bf92d0a8ff51fc40187fb14e951fe53c8809155d463626b83cd0a7e4632518c341272128ae5158a3106b228fa515c34f069a28aaa3ec74d0fa551ee40987d6a8f320b41e154778312279aa3ac5712585285e50b865b14414cbe0a0836b265d51ce18983b8a8d703ac6f543338afe0ccaa33c1890796170c2d8882f28ce51ac4d5809f131d51ae0c4946b1395495e1e583cf24ad51c630a881f21a951ae41789c528da51aaa37c535097248aaa36c3cb0ae61ccc4d9546b937e1fe432d945d28d3207c86b45738a5a15cc2755467a8c61d6aa32c3cb28c714b42b992d0a1871ccc86a4f158b6216e431685c30eb60f2c5548a8f15062ab454b83d30e66186c8614dfd847a0ef26f9cdf31bfa06dc0e18f14a8c30c643b188190589517e1e58332a8bb16c42df8189259b1a24959c09f0d0d3eee39992cc91c70c6429f93368313204c2c29173079e16fc2e180290b8e0f3401285b90b62007c0a98189244e474c075831304c205444768fbb02560ef42b089bf00d61f5c08a865504021a2c23492b3055e0a648fd836d0a2e14f405c8493138a26944d7861511c54ace00b85b122e1062695991730b6216e42c28f6d251a18b400b801f00ea1664012818902a215843eb84690142080410183c3060e51720c4cf6d0b0a4a348e7851701a203d43d587d50e6226148b9858b01f626cc4e289a50312481c4cb41898ebe0bec0c4545d8342248a7b6cf6d13714ace00b80250b623db47dd80f5270e1f4c15583c304e6028495989b89f77161400b802502a215849c387d69edb05ac4c24e5f8ac21f5a710c7ab0fad382e4f0861513a937ce72f8fbb03523db245dc56911752a065408a9e924737cc71089231e2606ec705545b87960f3429e843c865f0cbc2b154599e320812a29c7b10fad513e13983c2a8971dbca2954498b0a0f3c26b8a8d82821ec42b14a7d951a127c2548a7c951b2a342518a7aa6c70f2c1e79362866714cc19951938f560f3c26b85850276158a8c7c3cf079a466a710cdf31c423cb40d48f8c822b1fdc2e4944928961ffc4058115231e464c53a518f8b9227148b9c74d267504565578a790ec60454283853f13c605ac8c78a0a822b0c543b1801709ae00a41e6801f0a2a515c18a83bd07860dc4a27811501d645cc157545786ee0ef2a2ac53f09ae0f343b3945382121452a28c11105d54dce9b9833ea45f1d3429f8317245d513e434944d86e20a62a25c9b90b91512640289b8a46f299c1e98a688e6f022439b48e3894a48dc47186eaa88f20549764f599eb21a1c32187eca88b14642c352cd8ade4b34272544385460cdaa20c57309d91f3e1c092b88f931f242a387cea87f2bcc0528ae6a387148c8e14f5b811e19347ad543d8fee0f0aa1dc16b156550e606582b0a6e702249b983671add28e600786a980320282351c6a90d46172251bca3714721722a1bc08926e550d60c0817f067d50ce39785c8a863194c2e4542f881629faa16c42d08e150ae02d8072a85305fc0f685bf0055167e022859ea84f02240f3542582d22fe2a11c16902da2e82a10c2d1283f181c0ce42898e460a22a0ec5e7283700fc8b854198b6a1a2aa0bc71104fd3ede19093f283bb077c0ee81991f6e0682a0ac05b282718240d047018e020d8aa08c43300ed503e1b683b8833316e40cc802aa81b181c0d0540b80b6015c12c5409812e00aaa03cc2f07a630aa0b9d14502e50cb68cc832d10795016303940380b60682a00c63d03a94fe64369198a7d708043eb53e98c120672928c061033548f615483c2a47718ec330520183e60cf2878c47521e146ce01e8076a26b016c0cf50b580b6066a810c05b1fd3181c0cf4823862a208a193c78f0eb50c9619283269f97067c7dbc01f0b913e56304819e9f2318ec36087c30cbd3e2e04783389eff1e8c3cf861f1cad3df602b80ba9ef70c4c8d944fd8c1245da201c61704ca0be480342c58a7e1e8a161c2c509fa0b0a090c121080513a615884e9055d3d6e12581ea9047208c9284d458a261fb43f78609049e0b7c0d14d339a6634bc2518d449a5712b46954d2d894212946964d2b894e12bc6954d33893e12a46994f598c821a1a7abc4cf09211a9e35383f909213d5621685e500820fa279fc511084204b2431c51b10c53cf62f085e90f353ce629084a30b0d3cde2908f358ad6161a78ec75f0c361e0a78cc08903dd3c3e02085e5085a0f9a002c8130f56001470f4f09953e2a8c5248a351e0b185c17c818d1f3d380611981ea99b709b41df4a118c2e) (q (ReplayFast.packedGroup 6 0x546e1b583bcaa334824a89551782d62b0a904c30706cb0dc4904428b860e0d94145830706ca545a145c28b066e07dc157551785160cdc15780892a2b0114050551395a2543e0b58ab6aa1b0dac95c52738d561eac93987ecaa0320744f489eb1832385e2c2933b0f561f6c3a28e170fad530e413919ea81312eca614baf903a0dac1dd49dd975e27745a28d59820a46224eecbaf168a0dbc4ee940917ca33ac69c852b05f65434068836f19d61d7c07a95011ab2358c94cc56d25324b4aa86c36f19d61d7c09d93ad1ac6527c6ac857f02a15026a8694092a1d5436a04813b2a1a0542a04d40901a202c45a954098a4615a49d68b5322164f163998b7e93bb27745f294091ab203d454e8a9f06ee4f12a04c36f19d61d7c17d852b0ada5024068950125a64a646b15511a5923cbaa04c36f19d61d7c17d856d0a562a7454f813b08a24eb40a88d630aa646841e8813b06ee46249d981630a0e1444289810f010a1fd401593a528112776a88950f2a222774398915316e154464ee87330e624cec5bf54958276525486f49dd93ba5434a88549582c60214a4a551182760544a87c0f516e154362bf8b7093bb148c2b489dd275a0344a8684e493bb2dfc291856913ba03448ff950da2122584a8690e7158d54361b78b2293bb148c2b4813b08a205442a889dd27c2127c24d852306de4f9459189bb137e2da417d875f07e646841e891890a0e4f6ca04c03b08712776291856906de246c48e91892212244c087810b09c20f442918b230ebe439c3be89dd13be18449da8ba30076502296dc43d25b610eaa85c0a309312ebe5d78b449a0f141495c4baf975e53dc6838ae0aa1314f48fd51d581d64752a83c76f06e20424186812b025e14f4a834d0781d60c4c095926b1a0e04248fd853d06e2541e01d82eb2a0b016c03b4d0781d60c4c095803b0b161144a7f9507153e2a746758d0702721ea43bf8d590a3a1ccc22a896124b11dfe075950488ab223c88485710a3a1ccc27084550efd541e18980eb025600ec22889bf1376541ca828b70aa0f26ec29180eb025600ec2b8873322162d4c29e94ab025e040c015809715f1442e25483d32216161aa82c533295222dca55910ea9ef53dc5705503892a12641f984ceaa03034407a93711ab144c63db9131067945ae13683baa2cb45ac8b2445588aa1f1a8b5c52f22d52ebe5d78b7ea9ff0dac0a087b7067a03ac189926b0772022498481f31c0153f68b484f2975f2ebc2c2845101d64774189812b0ac204fc01d80a1102653ee3eb820123a5475e0bd82ae982f12a45a94bdb8e6247825d7cbaf15c12f0e1ba8004975f305c2c2920723ae27744ef8be51776148c3af80ff269a2f0c09c835b10264cec3d580050fae1cc42f48375175e0be43c0895f12d20304490815927c2028c052849b17b643ec3a2931aa3af481c07d816b19d61d7c17d934d1a0e0d6c99d80050e620dd48738cc712be22b490b4c17a3ae2e3c6298c3b0a5615a42548587123a244c9038c1729f3439c94cc7312675475e90394f90a5605ac69c8ceb10264cec3d591d70e623564873856d07a64a62a7ccbe5179a15a429184a90b0e246c884881326761eac8eb873123da2f7aa7bcb7729eb05ac56352f381364bcaa79c2e509ed1f261d792130f9153c6349847ca9df003c00880b8912314d425c88908a9748d43c245478a8e152aa76c3871bf5476640891d8a9d71df4a74c2e50f8d43f60bf80890055412e2558b3aa07341747e9832320713fae1c087b7028243f27e6cfcd1fd6412c19190829f9b53a47ef831f1f9953a6194832120814e2e01084db271552fe28e94bea9cf08e411a87f4a9cb0ccc299929b24994b7e28392de85230a44a6f54e38a02143409654e18b5a16d431954df8206033aa6ec5010a1a04ba935c50524d506660cc81a0a9b7041c034522987a6186c8625057a0ae0e6c1ca9011203641f626f8ed0a0af40141d290291da6137c80f50059dc641f426f90868747140c9144397a00a0e8c1cb83ab201d4016a6d9005074a415aa6dc39b072a400a21fc43f087217948b654d980ae00ec03b54a9866615fc29994a8a9af0e043e7920d261153563d586ad101e1fb2828c9b915ee026c8874ff59fea4144191909ea9a7080c15a54d1827a060414c85c3221d533e5bd94cd82da2b92a65cadd299305b45b754c78a7a0ccc07684270259531625684a116cd1dfe268856d12110a36146840e89ef1dfc27b8786911712ac30a888aa9871abc98354c18ada147430a83d3297f4a643c3531182724c427ddc51d1f7552f61a88341297152ee15b82af0e520a62881c0af220552e6995897b119a52de13483aea96b271c5ba89cb26ca443aa59cb71137626fc9b2802aa96327a44f5802a89eb162c58a8b1d16462c9c51887a90272111427a54af86a20d5458a54ad9412282c01554ab820e01bc09654a9a49a17bc98583e6a56b0504460524d81da4542874d2b524990dfe1bf90e8a94f1eac1c587ee89c712ac27154a5a1ba476aa51c57f0282237e07a815082ab162c22283ef081e237c478890702aa11ea271c56d07a614ac8e2861512c2259c884912909c6046420a54a18a6a12e42ca549f8ae20f4c8d0549d8e6252662bc9498920715c439983d31c92240c270549b8a061652a4cc52d01ea45921c2c111070a437aa4bc56d2701) (ReplayFast.packedGroup 6 0x196c0a989d71d57054c9f9811b0f523eec5b749d793ae3aac01d927183e613ea839c65b080215c40a983b906e21f94770900920e64fcc59086c90f521d7ca7552698bde4b82920ce3314ad482630b90d28c87190c7dbc81f27cd2eee7db82f917753ede17d8b229baf15c423092690f8d190e2bf88ed071e054c1ea865b1f6e11442b887a71bae190c17787711fa6185c39890d322a618d2321c57f11da1ef42bf8eaf0d0e190c3228e330d1a0bbc26a83070ac604f414c92089a1715fc1548d0aa4133f4c39894d2a2cb454c96784f2a2771dbc3f950b98f521d4c989506584021a327dbc38f02a60f5432d857f0f4e15c422887711bae0ecc9e98151027a0c1c7db904922a6133c31a913b16a1412617787311fa7054c9f987a90c2e53cc3e34fb78f7a1dc43468e331d5e1a1c0fd82990b6a0d8c0a993f31642185c1ad93fd20913c0e3da81ec9dc30c0c17c8bb89d5f17a42f584f29c6716bc2de86869baf0e3c0a983d50cb615fc3d387bd08a24f4c0a891650e8e375c5628e17827a385c0a98e3306e20ee40f983031d5741748328fb71fa538ce09e8299055e07dc181903927e5385e1008203077251341574dd78afe45943a3875902a204fc09e856127a6054c34680a1001e005400b804526164d9415785050a0e133c14c837107721fd417594e7263602e489c8eaf02ae42e24ebcee1023238ca3d3c38f02a61af4145857910624a1c9ba88ed0b324f9c2cb939d0a06141428381510ac204fc3d382ef060e01ec755875f1c2e375c13983bf0fda0dd419c86f127d202fc102806902f64bcc4ea949f13ad375e1c781530d7a0a2c94388310af216642cb850502a2158409f87a700f60c1c2288dd69c2f20c4183857902a204fc2b085970a0e1414281859911da4dd40a98e1704e60efc3f6837506721bc49f480bf040a01a40bd82a925e651b473181191e05385e41883070af2054409f85611c2d3aae1c781530d7a0a2c418857911da05442b0813f250e16642cb85050f4e3aac13983bf00f60c1c283850326ea1fb41ba83390de24fa405f820500d205ec4cb92f29d570e3c0a986bd051615e4943883100f60c1c70bc4510b2e14142cc8dd7814201143f787ed06ea0ec437b93e912451e9e1e186ff0fd91d4e2c5931087e314742938d348517277414583d50ea62ac43d38dd70a462b941f894f89baf4824a804d57876241823d3c7a715621d7c06882fb26e203d456e49d98c8e07a23d3d20915a11d4e0688b8d0a561e9c3af82fb13b2315c4ff89fd26761d4c39893831895276617d875f01a24dc407a8c4a8f4f3054183952717f10f5614583d50f4e2764068816b01ea2b2c56185230ebe4cec39882f927092f6624f93e093b303440b5875f01ea2b0c17c93708f4f0f5414589dd0f4e355c5f488270b0a27640a094c30f621f5c15293730675276607f80d117820d6c09c8585104e27644ed875326760014939837508022f743988bd9175a4e2405288fb018205626abc3d505161e9c06880f51a770bec295875f16f64a645b747a78f4e2b12479c2732a411e9e3af80d105f64dc407a8b6e87ab0f54a87920913b9183ea74878089f70224050448183c20cf21eac58b13ba0f545dc881d2a520dc43b792071782444c3f987ef17d204e45d686910d561e9c2b8835d17b2375c22280a5121221bc479815909f612021eac9dd07aa54a459043d58c1e2c82145c3d505162b7a42cd2710fd90a2e14583d513ba216440e836b0bfe1ab435580bf161a0d7c75580a516cd342e8a994fc94af17a43ad4859aa3221644ed89d91a762fa242cc8591a16296452b8d3b904e385a42cc35b0272548c1ba885904e62bda42ccb0d103a0bec07f875f031a0b2445a88ad0b4a257c0ac924121ce029430d873126762a9c5528d571a761aac42c5523800a2deaa8cd5191589547e1fd8498aa334fcc40e8af704e60efc1ba87a902720d6c17d80ff0b161d7c586818d059222bc456845512be2dbc92090e70c361cc48a98b508ea7161441387532675183e183860ea97f15fc2b1428b87aa0a2c56253ed903a0efa956c61b0ada0f4ca5f428b87aa2774590830708a20a2c307c3030c1d419e18395248c1f0dc440e876f2a4a419c3f9906104e64fb47ea832118e902d605a802a87ab54644ee83d50c1e4ab455853b98b5e0a62956c523255a4f842548ad6a55b247448992410c362b5a307c16b0a4615a495685872a5a183c398933b15954ab62548abc8c1f05ac40e84512a5a1cc43998ab3158609cc04d857f09e6548c1f343d5aa32277430783d5156121664a793bd0aba112c31392ac8bff0dac87c43d58a460f541f890e70e624ee457243f192d224849f0849f130e262c5728adb104e161493943d58a4615a41ea90e72a3e25844b4888f12424f8424d849f27e22b6c3d487c7159a195440e86ab04e61c6a1eac7310e66454c56e405589a24e242708907018e0f5402a85ff01ae21641f8460f82d6183ca98873115964ee641393b88c1f05ac307953182d6148ca9693e1093e2b044a7952f8aa2157c0a8552d8a462474a95c91324b1183e398873322a62b0a1fac3f50c1d54a640e82be8ea71eac3a9552784e654961b89488aa3354644ee55238eb219dc27985e51c5338a438b410d827a0432a90c81d0785547e476951d8aa620741b587f1077e4f4435682731ce5))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee630d806d1cc1153646e854c975b37d41f1492990520f0a1eac14b071e054c1ea892917722fa400283b117ba2f0c5d64bdd8c2e1af43b8826510261eac8188bc1906e251a5dcc14b17722f0c5bd4bb992520bbc1c7815307aa052c5bd8bb9240e4cec398914312be22b407d8b2117ba2c325dcc34b000924a62308d3b1fa63ef42c28401269a204c90380050f562f0497f87d717720d2c49480ff1dc21d7c8308fd50f020c8c8934d3b9f7a4d347de858502961184903933b0f562c84a3d8d3b0caa03443a28af71c2e476a819c0d10e6243a2805c4330c693f4e7de88130785284e50982b09f9b021405c4eaf8afe13cc8a98eaf259d3ef60a58b7a9d3303d48a944619f6e1182683c19b033a019419a4d058a5a394494d944099fb109c4ba83e699d305342b14c798bde4b3a5ddc52b01f6047a4ebc09503dd0fde1fb91828a8b191c0f6446182962dec3ab933a88bb11742a28460876b204c71041e98c2a43320a5c14b076a275c2bc81e90f4f207c1b58d070b2d152618187a683d7207ca8d41e98af207a432d86bd0ee241cc2bc81e90d7a1ef422887710d1a07ac1538307103e165c94685050c6a01ec7ac85ab0c2e3dbc73081bb035240c42a48fbc83d707a435e84510f7a38cc398881f07860ef40f583712871275e1da8bbb13ad2f763af92168e03109463c43b582962eec1da87010af207a435e8771103e4a3431a861721a91c060f4865b0d7a1ef42288771248249e440f92088d9314748ff43b58ae2052c06881e91776196c36487a90e020ed439bc36b053a4d9a380c4011a0a2f048ff91f522851b267dd87c717ba25dc4899142876b1cdc5dd8401029607a432d80d10ae20ed483a8ee119d24cc48ff8fbb22121ea44b0914317810ed639b814b03d21af43de84510ee233f41b88ee120f61f941da907920161b2483785e105161c0267ec14b03d21af422887bd0d1a2eec06883b903ea33f469bc1410f6e0cf267ec65b0ae23f4c6748fbb0f522cca674c30317b91cde5dd814b03d2196c35e87bd08a21dc4920927925320a94155873706e20dac1ba8ee119d23c6481c4737829607a432d877108a21ef45dd86bd248249e415582a525320ee49b38ce90e6e3f32674cbc10c2e0c0c8364bbb81ea052a321c4850ac514a62f0862d051716d434341e981a20e3c0a9828b0af203d432182ef177641240f48733060e2f7c674875f103e1664946849b0a5234da0f4c643071e054c14581e9177615e43b882a7103e4a347bb863521aa01ec0e18e62977703d432182ef03d20e3c0a9828b0af2034441892870b324e7424d8bbb04e633f4399830715862c7c3af8b4f0a53186c036852899fb01ec7319035054e06ec7bb4bbb81ea2eec3998af497770e3c0a9828b10624a1c07a864305de07a4068845125fa0c1c8648af526e20f4c3af8b188c8703d40f4838f02a60a2c3218c6d103e0ef41b892e5177641ea63bc26d281d31b6418944e8c8703d40f4838f02a60a2c321881f077a0dc46368c770e66324a63bd03320f5190e0f4838f02a60a2c2bc883126ea16641e182710e161c443218c770ef2429c3e290d298ef054c05f943f1d6107a61c78153051615e43de84510ee21e9407a9299054a0aac40f928d077a0dc41ba836b1d3207a404b81ef24f201ec5dd906120d240ec7ea90711c6e0c8c2058cfc83d307a463b8c6d20670bec5d14c77a0c240ec63b8fd49d33207c1de83750af20f0c9ba82730c860c0c55947a785f22eda321c153017e50fc74c414b8f7a11443b887a7029615e447690330c86196c0a8813d25c20c1c9889073262738cc101867ea62315e43de87710d1a41ce40f928d0c6a482278ac05700e5190e819814b0af223b432187a70f7a11443b8931102a21584183881f0b32165c9468f150a06141428386350fde1fb41d8837527d241cc04d84c900f6122403492f329a205ec15a5073827e1144a8a9072a3e7207c8f95311a0664b840a552e58e662dc2970c57902a204fc22882b7008a0fac0fe80a0a4d3080c3465033829615e432187a70f7a1dc40a8856120660c1c154927924d14a662d685bd0eb549a62bc881f0b2e4a3428287ed20e60ec43f75073877e0dd49f4807b1245412628e852b17bd40ce0a5864307d645bc2bc87710f7a054409e88ed29060abc2d782991ecf0dc4755c81f07790fae40f83c283d707fc346414b871e054c1ea865b0c861e9c2b887bd08a2052c17781eb13ae3aac86b8fd30d1a07ec83283eb206a0d9c780c26516193aae4eb81eb05de0edc1d98eab20663f4c1f5826515ee076c5864eab8766275c3de868d03f60fac1778fd287d74f4447641eb8f7a1dc4920927924120a7c1d993672091052e1c7815307aa196c32187a70f7a11440a581eb0786419483b8f0121ae046c3998bdc83d7196c3de84510ee2490483b8f010786046c5d0877103fa4b94904414b88a2052c0f588ed06d64f441dc808903e6028402282b683d711443d38643071e054c1ea865b029607ac56283eb13af1ccc5b743eb9d5641d20f5c7bd0d1a080c15b414b8ee21ef43d3838f02a60f5432d864308a2490493489d711da0dac9b3855127a20ee4151912f03e6022427d8e01290600ec98485ad0a0a143c1f581eb25b6126411684cf2272185c0a58f6693af1dc422887bd24821cc483983b5158a11443b887bd2482) (ReplayFast.packedGroup 6 0x1ae455a8267207625244a588e922124c148199380a69f4c442bc9347904a4dd2960c14b25824122988c7db08b62b2a97fc5350972164a975c6af09294b9632a845ea5c31dbc1c391ce90af138448091092252258442b52698c2e13da898c7b722620cf491cc651089d116e22d92c10fb64b84561851d0e6649a45609287158e128492f8ab9266248e455b52e188b64b043ed9269158252749438ac724be528c55c525f8942196c222857124be3922934d46f08b548e63af82f5247143ae3af82f5293d116e3ed845b24d24e742b88ac3157a0f4c399861509564c14875445b88b61f6c56352d387a2518a22dc7db258649a49ce8ac3157a2b041e98733093a116a961c579224d4b063ed8abaa4d3114489b525f92f223bc22f52338a161fb28cac381268d412e1e6919491d7078c88b47db82d21f6c475904aa45323a444792c291d715e494287b70a6a05042288b45294205448e4859516922cfc0688043093615c432d844508be239c47588f110fa40d43648b0316823fac26a92b0a3ff0f4422e504b8fb64cc491991ff0fb6412c228913724522cea91cc56d0cb61ccc3c0860f12c223a42a35229828214ac2bc8b4123be48328ffc7db266247fc914923385f62c5a914c4510fb644dc9988b41167614ac58b875f293e2d22906c56d0c2a4e0492f910909f225848e25209a86e0cfa89bc0f50af23416296930b1a0942e640d82be8fb705a43ed489189720fcc29a934f1121222e2f585e1086d1f6e85c857924124a8440887db251a054c08d811d226e222c5a05209a17215e440887ab2542236439887db251a2d04a608b3a8fb720443d585790fb61f5a8ffc7ab133e268c83c8b448fb7268c4cf87db168942e60b490b8a3eb1dbc1c387f4a2271dbc1c39112a39f206c88950b9a1722d22893c81b26e943ae4758977258143a698d87eca1a7196c3e349098ede1fb2437c90910dd42e618190d30ae215e45948b4109a21ccc22a896109ee43a494294a1168a2cfc32d8445217143a630d8b3aa1a71a3ca31949909360f4439893e710362ca45a28dd78f52196c6eb507b8ebe0bd43c050498296412483d50cb8bc218b283dc15329262f1a83cc585101e1f5c3edd26f0fb541de3ec828f21d541d61318269198d41260b490488eb303d43ac5073856e17a4a41506f8e661f2a42cc76d0fe91f6e3d58585101e1f6c42c88d8a0db1d543a28e588eb31d648a850698fde48343fa504982962d0a81dc61509561ba281cc7ab101e4e8a81ac4a1014a53c2439c4a1014a056443994f09fab0ce44eb813f0ac523de47b89008dc713dc91986e29fa7443c1eac96307ed052e3b8814b07aa523c2bc85390b2a47f4075831323aa4ad4097893b0076041c03b94d1084e0acc157833302f617c488785c30eb537d632d947497c70cd40d04bdf8b6216e4317428b8b560a2a3bec5b10b7218b21eac14b08a20f54075831310260f0c2c2812b02a2537401d856127d64ac22ddc5b30b7618ba1eacb7b08a2052c18980eb17be0f0c8ea8be307aa0e3c3b88df513ba419432d8fd321ae45bca7f95070ef93f4e83b87310ef20adc8b090d29beb11440a580eb17be0c4c1e191d500760f543b882730142006403b853d23f653fc6fa4fbd8a3a4b4a5efc3d502960e3c3b88bdf01d60c4c8ea94ff103a541c4ee8df519de0ee41ba8ccb04ca0be4201818d280a3e0a730c4990df6124a70bc08508c12f7e0a5831307aa052c1c7815308a21dc407591d5007620744ee865b29fe541c6fa83b90fca0dd470b82b3056e49a47de8097030e11845ef81810ee20a642db85c30c5e39827dec03b08a2028401082990b5e45c270bc77108a203ac8ea8df50cb600ec94c92411c2e025c0f7846124f208140bd82a30be21d6c2e18e61027a537a730c451005601bc2678617279a53148654e178ee2114401d80eb014200843be85f122e137d601d8be30efa07f48b7917127720aca5f1c03b17bf006c5eec103025e2ee629e80768efb520c9dc82ae89d3042417544558b1604e43d4845488c3015c05c43eb86ea444a1eac14b01da4f4c2bf945f0a660ccc22883d508a252a40a543d5a6ca52ac45b8313240a1dfca68817b09d1052e2288771029611841ea857907d61af45dc8bdf239e20a428285170a6a16645d6849b240e4cec3d587310fae1fb432a86910c2e18d4371894b122613dc3be85490ebe2f745d94bdf829611841ea8bb907d61af42bc84510ee22f8c40f928d17a24bf431a8bdc97730fac35e857908a21dc45dc91cf1052141429a8bdf00f618d4903933b0f561d5415487d70fda1904345800506ea4fa4100892297bf1af48e7853510521dc403d86350c2e2f7a5dcc3eb0d7a15e43b8881f251a01ec31a8bb89a7701349754bdfa0e204747304bdd8c2a48e25e6c11b023a222a1f5c4510ee20fac5ee8acb239e20a429a8bad179a20a469d4bdd87d611445ef91cf105214d45d6807b1a762dc45ee8b529a7715e42cc870b1c412f7e1f58b7f0af220c4943859900f61c445dccbb916ad0fae2bc84510ee20fac56591cf1052141429a8bad1bea2f365ef8d3b179937d62cc87ab0fae1bc637887ec9a7718d491443eb8af21dc41f58d3b239e20a42828535077e01ec903933b0f560dd415487d70fda4fa445489229a772dfc418928700f611445ba92fd16ae2f761e9806d1ca5)) (q (ReplayFast.packedGroup 6 0x4d562239354975f09cc5d7492d814a2db205ac07b0c6a248a057c0af0169065e0cb825c91a7234c496410d81ca0432259c44709664c1a8cdc38123d144562e4911523793ee63b783710fe512de22384b723353d96223894e9d5f1d5c07a8eaf0fa5395672a8f6503523ee28dbc50d020e46da971c63520e1492e971858692af255c704441191ea492c20852438c2e490aa3ac10301c604b25e6c7ab101e2382271cbcd09c550d6a4387eea43f45b490f85eb22d94c160a094348fa320dc86590ed0fa10d561aa930482ab0f4c0aa50d981ae436441e502ba6021fd2813d02b0fc2409a5e4c055179151be13486171bad51b630b82690dd144ae0c0817f066d103e207912b238951362a987eea8731794317441187de1274208540f80c206829f5c7ed291a382290bc0ff06be485a9e2c5eb0bd213aa9c4c4a507de02949c453a38a560bec3af8844a7231fbc3f686ad07194e261ae869312194e063a3828ea6c31c3c41952fb8aa2253a906c4ab24194b0602b802aa17f14749b044a18e66128222dc45b270214e49c4816d25820154a57939124b64bec04f93a315d203fc9e293fd217e185c9f553fd86822baa9f5c2f5075e375c464873312264bdc5a750bf96e22cd42b78733217d4f1604f853925f648929d1c5390af216542338332a72326ac58d8b2d13520f7c5ad851d0ade1ccc83d82e51c910f7e19994a907be1dfa97bc52725ed4e2622d91fd270305b402a938288b74e040b4838f08b64e1655f809f15654e0e5ae809f15ed4e060b49390a6ff2dd45ab83d316c54dce589826716fd4d3e3998e48a623160c95a50698ede0e1c834530586ae329297dc57509821652362c3090d894b062bc92b4a543177c41e525f8af223b2926d0db089d48d603080b8a427449c3559131897a15442a984910a1e1fb2894c49d25f543ae72c91f49ca32ad41338ac68d9315bc36443dd87ba0cca6fac5270c2a0fbc26888449baf494c27b436186c202641ea4d2f8ade39224b5c6170c3634ba4b3c575096a526c9304857896a16521ead36507aa03da3c3c56b0c1f148c9bf44f590364db2250c4ab10ad052e24f8b2e82631aac1484055894201548a684a10262015422884f5029652a429c80ed08a20ccc2bc85951ca217bc67e812d020e04ac39883d10796126c9439365256a479c8878a4b14de375c53b4055829601545a084f580aa128409885390af2165422880eb256a13d419992a11ca252a4a2f9365298e109c3989287294252ac081812b23ce04fc88794b3296a266492f89ac89eb12840989315094204c48fe80550f0e1284098931d0af201548fe92b509ea183c58f875f16ea2d3c59891c506820b94995478785ea2c7a307c81b16e113d6250813123fa015458f82f500aa04c42508579256a4a1c5b88b75297a2cc220ac26716163fac57a43ed84fa3fac13f432587a643aa02ac325094204c48fe805502960be458b4325894204c42bc92b523fa015498e881b1022052c2b6851d16922d1458b8b290e66196c3af87a90c1d015617f84a1026214e42bc8595263a204440d913100aa03ac19293c5256a1ccc28e84d10936162c5ab94af138e272c5938b3907a618543af80ff027221143c283ed12be259c06088ad2252056416484150146062c0358afd29b64bca192c4a1026215e429c931d1022015407587332956271c4e592f315f90156898813109424c7440d88110a7215e42ca849b2426215c95a805505ea2c642b684d1294213d202ac4a1026215e429c85950936484c28e80550cb61e1a02ac055094204c42bc85390b2a126c9098857263a20445ab4055894204c42bc92b50a72165424d921310ae44c498e881b102215b428e84d1022e162ca5084f5295e1d7c07f878112be25844b588ad11d2442444788cd058e0b246fa8055167209a42228325075d484e250813122624c7440d88110ada2dfc2bc92b5164652bc59a80ff217d1e1e13486170f0d215e2b683d30c2a215a898c13123fa1282875c51d0ada1382828c7ab20f11e1e91a8786929744c42b1490383ee13ea475c61713b922f606080ff02720d6c3a981590886542a148c76f06fa4c22098c4a1136a240c29e813101d64774a5590508263052c5a18b7b0ae204c45b7851d0e660bfc1488b210ebe0d5407f9259217e257c59988ad059206345868feb15ed0a462509509120504c65bd85710942240c29e89b9136a052c5a1845109aa0ccc2bf80ed249a4d942f7873112962c841aa80ff217e2ccc0a087b70522436c958802b020e01bc1fb81310eda22f414f88eaa17f1d7c17f83411c9225c44bb897b115a244c46682c909ee06c41d7494b82121dbc1849183083604c2481c9b9136a052c5a184a108a21dc45a889030b0a1eac17f861b229a2dbc1e992ad0e6241e43ec8b77099e18d425590bd07c717ac1f148578a4e215a481cb7b16a2149c0a58b4312962dbc4818b33266243ac590494b92961282824c7ab101e53541c687eea077484c1d7503387a6424a4bec5711c91252e22894a892931d543a285c88fb74bf485f44a18296412498887db0af24b044a48ac11022252c56384a125422b0c4be928d157925f622883ff0c2a0f4c26490cd12fa42fa4a5c7ab130a260483c4949a6221f6c9a78ac710221eac2bc94a123924f9c2cc8abd0a0a145c561849b0c2a0f4c3f6856d0d22) (q (ReplayFast.packedGroup 6 0x32ea224ccd11996202465e43dd88ea2c221edc3b104f90f663fd8786874f20249f742d38ffa116a167c019002201da001ce010f1a180c00183630e0a09641c08d6e81b300640088072804f176441e887922b618f4492400385a61e341ba831b024a0b4c3c680d906ea10b418d800301b210cc7008259011205fc01d86630b62412c062802701b300ec169878d0c0618cc2d785e70bc60e0415a807700360a62013c1171c02000c3c686030a0a0ffc21986630b96179c2f1862709e21f8c1ba89470b36009c06c82cf07b23b9401b8eb9074e3afa1ecc3d91d763adc47083dc87b3035c430884711b60f6426f8f751ee23d447c88f76859f3cc475a8f2b07b5036601c883d10fe220c42e884701ae03640d28edd1da23b647c88eda81b33b247608ec51f223b1a013c5050fc6166c1ba85e7059e009c224803501b1198e3c686030c5e1f8c38d42cf8a0a172c2f387e306ea166c01382cf08933ca47b18f5d074f0e9c2c78b42859f20f443f885d01ae036676a81a51d85009e8088f47034a3e92001c20705a638043c686030a1614141d882cf0636045c092802703fa09bc88f872b0c6a18bc1ff8433085a172c2f183810fc60ad43e984f105320314224866300063b9406c90911e8e3a741968fd881b30f1c22b8fdb213a3a7c7d38ee709be020402980d88007000c49c883d10f221fc441915b10ba211c06b8d1d08ae3bec7c88ef89a3b39a476591991de924e649c88e188ae3da47b58eb90f8a137c1d48d1c8cc7045c47086631e992386756883d10f221fc8ad885d01ae3b3477f91991cd5198e7af8f711d763dcc3e084df0752526a224c8e10cc611247af8f711d760f6e26f803707b511262248e751d5b00d401c8ef29ceb20f443c888122b61c841eb8ead2332431a224cecd1fde11247fb4663800639d441e88791102220c8ad8721108e0f5c3318ff31f223fc2331c63d03aa198c04087c30f8a3ac273ac00307ba24e678f8e7501023bda1eec3d70e4224e41ee8f9105963daa1eecf7507ba3af2165c6c32475000e0018ef11dee00dc7598eb91d7e0b2c75e4ef79ec63d8478f82cb1eb93bc6001803500723bc47658ef51dee0b2e36182ca91c323848a08ee5a2f600d401c8ee4a2f73adc01b8f46a283450441e8f511d6e0f747a3514190f22204488872107ae42447ec8fa521161b0c31f917a91c33bac7a6908f2156112601a83dd89be0f6a013c03b0c065074a0b827f0e1e1cac1c087e70892009c03b86330036178c33f40278e56189c0138299056a2384a50953d26c60f743ad48e1aa760f74470875a8893142c329855108924ac2395c7250e560ad2700c2d7280913ee78a8057252a02ea167c78d007602240f98e0109f6160c09a822f059e07b48a094e1086650b2167c58302820b3c19dc12502a10b3e3c6807b086610b4238855d06760b3c18d83b70fe1556e094843500f5037643f885d01b955663cc842f0c69555e04091990152215444b555582225404aa9c56102cd55462f28632a09714f4825802b00de10e2aa7c83126e923dea4b88f708f53dee28885031ef555361bb8004aa97015c9e053d382764772986c12f261a04aa4a9d1e1066617bc076857f0a6604ac67e868e8e7703b49e940db818e137c39180db12a61cea1edc0db11ae0f6aaa4c7ab290a1fb2aa3cb3d15b205b45ae5545956605a45665543818e035aaa0caed02de2bdaa49d493157554fe723840b212954f60128017014154ee0118015014154e629d8537099d54de2258498aa6b2c3c1348b0299df006c01080bc99d733ac677486faa52111443753ef8a464fbaa99c08f03dd33ae3fd87f919d554c61328f86aa5b023c0f35529827203fc1ad8158aa4f015c03a80110179252e3db894aa67f521499f5523828e1edc8bf8f5b067946e629991b8aa4304ec46fc57f11bd050e0428073005611840a194deaa3704ec9a547818a560c043c05079800a0dd43d5907904f2474aa8cc561027a46daa8ac5370b35542e248849507f602e27a0c53f0f3d3c8e7918f4103623c2aa84c13b02c54c5e19a9316a8a71eac2bb88110fa920d62c2945281b320d406c53038b1215a498155078ebe0be490b55018ede1fd2a7ec2bf0ede07bc32787eca9f304140b254f18f6e1fb2a75c40b07ad074604081d086570cac19c54e986320b129a4d3490565536e0759506a9ab034492f51198282026404f9118a9a732f43ff8cb8a9a318a43119184a98f007401180b8a9570504a684a31900228c278ec5271e3944462af911092db14ec4b6449386ea124a14bc76b052d0fc629183f0a92f146ca4b49d78a7a52aa328c65113ad07760be81dc9e132f7c78452b78b0a4ada9ffc52327fd4a0e40a9282910f146c44353278ede4c9a933c49d24cd28c62b88a3087d71d8c40c83eaa5ab4b543f954c3968e202c5be54c18d5a511aa45c619291552f640a82bea96b34a43ff8d24a4432df43ff8b808927207491043bb803e00941e680b90925079618a83ba832f0de40cb81e4a0ef1eac8fa906d0d6e41da2a3c4ad0a8d487e023921ea943189ca5054b3808a240aa57c35d19a5528631085c8a697135c9a5549f8ad61f329a9c6ab26a54d269a482ae8e0f527c59d46f18e0e1bc2a4fc4af1689475e0c091d6a9372d248a68b40a933111c24a48d790ba235aa43c4db09b20a629a9c44726a5) (ReplayFast.packedGroup 6 0x2d020b0d509275e46ac0b08085021e00ac04d95228a93060c5a08869000d0736418925c819709b41dc4007839a2dbc2bc81cd16de060c5a0881f15ea001c585837519b5001e0c18b41039a2dbc40f800727362b74598835d244e165c453928d0b320efc28085050a0e2dcc5a78b0900f6238430d8e4a800f07345b7818316824e6c56e881f244e2b0c1b88b1f01961584453928d16e615245849507116a001c8ef8bba8197060c5a08371039a2dbc40f92270196165c58f82070eaa2dd40c18b41039a2dbc40f85050a6a1fb49f48b0900f606347068e110f86381a0f4c2090591032e0c18b41039a2dbc9cd8add16620d7440f9227158603ec3aa8b7502722bd44d989b1019619f4338868323ca1fb48fb869116e2060c5a0881f21ee2d3c9cd8add14222d949fb84b50d6a14dc5b990cb0ff207a2508c3ef26b1032e0e68b6f03062d049cd8add16620d7440f9227158603ec09c8af5136626c45ad80cb250a449c33b866b169e2d948f283ef093a02943f686911219032e0c18b41039a2dbc40f875516e238cc14580cb1eb214142cb40cb83062d041b88b1f040e1d540e68b6f103e2bd40c385e101960c541d8819d14222dca065c5e91cd60ac406590728eab2cc40e68b6f03062d049cd8add0272207c57a89b3136215dca4780050f56514c81c8ac306960dd4a3d87450eaa2dc407d8b0b0d0a19bc5ad91e510e6318498d8b6492bb15dc3d5945318c22574a3d875525b125763d586f128f523fe418936c839b2bd44ae8add03062d040e68eb110322dcc291800516ea15ac3fb88ff16e226cc4d88eb50b0e4f7c24d84a716b6462404d8b65088e4f6a75ac1831682257456e81cd1d6220645b985230fee23fc5b8891d1226490c75a495d839a3ac43fb816b158625740c18b4102d62b0c18981cd07723ace1368af4839b060c5a0837715ba0dd458588ff16e23acc0e695169d67060c5a087ff100a2dd48b98b729d63060c5a089b313623ab456e951706260ef247fc183168226cc4d8881d11fe2b0c0b58add1d5b0ddc09d939702a2383e078949491ff23fc0c18b41103a0c4c1de837512bb073458548ff936626c44ae88ff1c1d25760c18b41136626c44ae83151c1f2dcc3fd905116e925764d989b120a22dd43fd8e0f12ba2dca707cac303062d042828ead268a2dcc3fd8b752a9a383a756cac30b1a060c5a089b31362150494183771c1d39d641093e09c1f05ac56e4df190321fcc99b87ef0f461adc2f1918497bb0db413883c0839b060c5a081cd1ab22b720e6c8ff16e6060c5a091d5007603ac18981cd16ea26cc4d88af5013e025c5ad85711be22f740154df180aa148c0c18b4106263aec5a784a90b0e2464456950729b62c7a0e6c1cd03060c4c5a041cd83062d0440981831682523c5b78e7516b6161447f8b73136626c41e187ab240e4ceca3d8b1f0e621d7c6ec8b71039a22ea6ecd26f0de63182462cdd91a0e3ed20e6c2f905ee2dcc47f8ac2830707345b781831d5a532a161c1850ac247ba0c1c2c315ba2dd40e68b6f027647bc0c18b3108de3ac2161d4c9039b0b0c3fb81cd1d662b72161c1cd15ba16341618b750b422dcc73a805516b520962bc882a882b2dd4161c1cd15ba22ac1698b72839b073420a8b4e839b22ac161857923e2496c29a81cd23922dd20e6cb7316e2201c09d81cd1662472c1c187b70a1a144ca8494850fe9105673a88ab16e647c458f82c316e2201c17a875f238a258444785270c2a04ec2bc8b5b095610545ba91c91022231220ac8071462196c59884150a950b0e1619287169e15e440d84f5224e22842cc8b5b16ca141c24d83ef088a45f2161c8ab16e620945ba87fd250e2d3c29391f1163e1d7c17a88f512261e1440d84f51142141428392bb21be2cc41a583410585209609d85791cea491c41288c58a02141428395491e5d11ae29c81110ede0e248f78df129f211ac2ad85950a2a121c707488d80ce067a290c7490f66511a161c81b24ba4c742bc8597224e4bf484485072a7e0e2ca938f2e839b2c7c0e68b7305ea0d341a08e7529722d6a0e6c8ab0307060c5b7856b10062c7c1a68341299605bc5618105252a03ac0978ec30a06145c29e8b73169e0bd43af838b1616098c1d788c91196244c49085210b0e3ce45b884a916ca12dc5ad418396de1ea41a082ef163e05bc561831716e61d7c42487312996200c1a6929503060ebc131838b1615060e08280eb252a0d3446288c9115a244c44692f7169e0e2c29e8b0b025a098c0c6806b058607341408183056923fe4d989b115ea3b0c04d809711fd3b2640b931c9d8f14e49154ec5820a3b0e0758df9862e37e21bdc37b25293afe08890de9d731ec40a08eb89d7b04ec2324ebb820e01bc8864eb988ca20d275ac36f163d3ace98e816915853ac60b78ac29d5b04ec0b791dd158539d604f8af49cd71d3c2f0879c9cd3127c9f09303123134763b187f299a3090c3039176997b135c26c85570ab250c239ec5db0e792c26561806d169d24e622b840907ad20fe8ad89168e7b137c8c8883f0e7912c6361847509612386388841d0c69220e28382d510b921fe4018c9890f310d446a485d809e068403285148f0f1c141b1472ba28e20f2001c23b047a000a331d47f0b9729b455387fd1545116e21695508893112422d8cc90ffa32da22dc8030ff6)))) (q (q (ReplayFast.packedGroup 6 0x32ac06d8c0d069e300206dc34d06a6300a043c20b0a7203ac1d1930128ea47f42bc92b5263a206c8e48ec91d8e05442b087f5010e4c2c0238045013a036c21e84c90d721ad40ce892281b749e430082b5277218ba043c20b01d64c042bc81510ac21fd409f8539025a041408394e328ea47f495a931d103e206c8e48ec91d8e52ac5b7825d0e62478415a817b25be16c42dc83cb28b645c442e809f177607dc26484890d72021c5b9860b0bb618dc06d8355246e298a1aac3c5072e1c8c1ca8a2b06a90e568078f87204a0c8c2fd821912550976075812b04ba0ff41ca8e1d2052408c154884287fb405480d8e1b0552070c79243979ff20e547fd425da3fa14e4075812d020e15e40a894ab027e04aca3a92b5072e0aa412e83fd1e423ffc0e18e1887fb0ff470e90231087070c79343fd8af205446d2835b06520c7c51f90fd1f810976525825c872f03ac15a901b205240040bd831f04bb293496f420b96ea03442bc8151027e04f45ba80d11d8e329c0388c05010e47f42bc92b5084e0e6492d806f083e0ffc764931d1036402c40f87f70a72472408b858d02a2156c09d94ab01420ff45dd860b04ba082c0ab900f203e3fec81285d1006e550c430884311b622fc1eb834900aa196c5be420b82ae0e5c003812320ae2f8c154820b1f0d097609d855b296252b46d287f7072e048c5f18c270a2a3e1c80787e1204e089c1a0825d1805309e1ca834d202e309c32d8c1e9b4b04ec4f889ef221d182e80a8fff0c16408a6d1c61916a935ee68d83d31a1d336e083896e994f2dd40688ec71d924c7440d900b0a7247242bc803b29b201dc9868087003a007c083805d00b63cbc95a91fd16e20ccc6538cdb2532479c154829f0ab6157c28a87e30fc2479412e84990bd23c64102943f0c6e40547ff9023063e2fc266dcdab205e145431b87e302ae40a2653d1c9194d32ae1a88354994f207c40d8ca7195618dc0ab8cdb1b4635d626f800699b71fdc3f187e104ba409c80f8f87044e137c65a4cab9b4a40b428a84df0fc630bc0ab9022994f206c65386371b4a40b428a84df0fc6304c611834d2045329e0ab841509be368c3f1901e994b49342b14b759d8e03ac5ba803b180b015c2bc807709720544046813b01752f06763805701d615e404d93ab012e01dc25c80ba96eb3b1c764931d1036402c0758ed71af647f42bc92b5103e14e4043803b16ea4eac0a88ed1178201bca558ecf07fa3b4c305c157063e0e5460d43fd9d8e03ac5b883330af2054409e8561012e4eac8fe92b5263a207c29c91c91d920e343f283fd0c1643f40fb81230b62520a5e0cd7b261a01dc31b812300ba055c28a87e31da52eee920931296eb15e401d80eb16ea028409f815096eb3b1c29c931d1d9215e440d80870076402c0758ed71af612fc9868077024601749d585150c6e1f8c0ab8ed296e73f147fe901f05823e225b8c467084e2d6ea5483e48e8f0684091833487fb0e343f282592816066206dc1571f85021e3a3803b0e8e03ac5ad91fd010e35d4763931d0a72036c30586b70d721f841fe85148c1714e498e8ec70c161f8c28a841f2381182e3fa825d0c16500a06dc08701d62d6c1f08e6523fa15e495a931d103e14e48e48ec9022e041408182550b62170c1e582990eb63a247418e910bb6137c01b80db153227ec1698a688e8f021c0758b5b07c2399498e881b0a7247247648de5025a1d1c5b78e8b04aa16c42e183cb28b61d6c7448e9109be50ba12ad31d04aa2d943f28b4096df2f7c2dd8b648e8f03ac0958de5010e2d6c1f0931d103614e48e48ec90e8e3a4493c82a91d16070c73747478a72472404d931d103603ac04e868d1d1a39940438b5b07c2011c7428e890f8a137c64b43e181d614e498e833325a21d1c3f28b4116de04b45b283e107bd2dbe2bc85390eb20ccc5b88ec68e8f15e48dc87470a724b443ac833301d63b1c5b78b7188ce33f25b7c539260204b43fa8255002a396212ac103020e2d9487e817d04a90ff620f805d07f92d962bc8b1e96b7158449d4b4182fa05fc12c40878af24ad48fe931d103e14e42bc8b411d0e53e47428395169e03ac7438d7502a2021c6838e77042e089473f83391d1d2d3e6558c0506b6329a160c329042e0b046524b4196623cbc1c64b31821204141c64b1f820646da321c15b0c850e46318862f0ece0e42585cb0b21ca425c35f90989617426c85186d321512bd68308f53034e3ec2561c6f90a41284629980ed066622dc2bf812b025e0104a8c47798ef21dec3bb90a48ef342cc3bc90a6936706fc0d98f0c93631804320811491c33e9c0d38f48918b4c7c1eb48b38f562f02240c02b0292120244dc3710ede14542ac87ee910f0f4c44346a18d424c1a42bd4e90bc6238a3aac48f017d1a0e2ab92308a93049401e8f148457084c34c4229820a52020c1c7ab0b0a04ec8e488110a02141428387ed290a3cba003c00703062d041b5800703062d040b0854916e60ef41df830704c22c7c3418b0b031a1d5456e950706be22cc44d950d0bfe0014282869116ea08ac11480a5039e2d949e888c50a922dcc3fc87fb16e2449c5b7475582c2001c0c193a716811a0e0c18b4102c23acc1df46718aea215a0b0c00703062d04a7f81610ce22dba0b0c00703062d0456189b3136205ac56e8369028e0582338c183103e) (ReplayFast.packedGroup 6 0x326a68dcba5174220145d14d17993205ac5fd46f18de21662688c141241134165768cfd19e6341464d8d0f943a286c4038d0da0a23262682ccfd19e620244058a23144a414464f4cfd90061ff464d4cf3993a20246514cdf82de3272655c16b17f9234e0b48bfc8ba31784376868882b7174420386c707ae234c30e408d82b60234a8580be994f32e46638809100633349778cce98bb119c3804c598bca4b3a627c2391f29311e28a82d717c531064888698986f1c4c4194c3580760214a6c823f185612cc0504c33806e464246bc6f911ad30be02c812300e530ae11d84fa91af000c12f4289818e0a221f3c04707ce454c8b640cd8e0a033206fc8d701bd30a6346868b0b0a1ebc86d4c2789be00dc4adc0c70e46256a602c2372469300e297807a980300ec03a4a3f947e525a5e0d1ef0ac24afa5ddc80700a92dd694e851496e7178c5b7c8370c650bae186876f05d52d962c2903894e736843e28daa8287015c01d814291ef111447b4a4b8b0a1d5c07a84f31d5e11b43e94a3f91f623c48944a2b8ec64ae2504c7632575281e9cf92d4940b04ac935843305892806293873326ed27e61ba83190a7e37c24aac5850282255441a48d98e9a1eac40688d893eb16143d5818310223af43eb49f181ea4542325c64b089d27be18a853b0ec64cdc3d1874f0e82534487449ed8a761e8a4f5c53b246127a63b1944d114d0b8e0c0817d05c5254e2e894ea9277051c3db8383067924ae28185110a12356c210863091df3f747d482191d4121660ce93e910b1236e1c1921c90c3178434348438a421c52305d0b11fca086c7d845bd871602dc3fa855d0ac2126428881668a97207488943958206038c6fc427b80c2090c0cd420ba96a1fec4028d26810f082c98e881b103e021c29c8ec7108603ac8fe8579025a449413f854b01362f04264815113ae107c938855b17c614543f187e104bd082e764931d1036207c043820b072a14e4763860b108615e495a849b239209ec62e8c29140a31645038c47146216f432d8979295230f44778c4f07a6117213dcec9263a206c40f808704160e5429c8ec7108647f42bc91c9020e144407592b513822cdc5c089c516fa2d8459285bd25e628c42b884c9295209ec4b886b9117a134400343fd803a008c05e4395872a082c043931d103e206c29c91c91d8e182c1fe82d310862d8a1fed1fd0af24ad4130931d0fee0ff44218c49295221843998c4090c3307c6248c45182230dc1a6834105ea18546eb43fd8af2496c4fa89f70b790e561058087263a207c40d87f70a7247242bc8ec70b1a114402a839506664b4407691e112a61cc42f782ef19fa04b408292b529520f7c1fe8a01141227b41a6834128dd0e561ca854b81d6021c98e881f10363b1c892827f0d7224ec2af85610a964c041d187f5047612622a5c0eb1276157c04d8ec709722f04a8f8076872b4c743fb858d00aa1144043881f103614e48e485791d8e13241ca80eb13ae449413f8255141628249794395a63a3b1c76485790a72472440d881f010e082c3fb858d00aa152c1ca875f05ea126c1f0931d1d8e15e440d881f010e1fdc2c6805508a2132407589d7224a09fc12a89fb13f24bca1cac4510992182c1ca454ba63a207c0438ec70a96182e12a91248a974c7440d881f010e114476384c90fee163402a83fd8af247f44f489eb0b790f862b6865b217e1ccc9148960872b0e5450085bc8417021c763849b263a207c40d87f70a7247242bc858d256a47f4075860b10c2026c04f893b2756025c1f0813d224a236c2a58a671a3233cc66f8c2d0b7a00ac3bf875f05f213241fe820b238a1ae41fd84d10ade22f44af454b91b60f8430b826100aa27c461a8c0f0b7a196c3af82f907fa149c2a548db93de01545324861810e4c7440f881b04fd182e8fe8579010e4c7440f881b0a724724764860b1087027c13f460b94e629d42de863504fe345c68794a91a360f4c6928d290cb629d453980eb256a4bcc97e801b1776186486045bd81d6275c979827e87fb343402a8c2a87c3345402a8c32878b2c9c1698ad0872b2ab450182d31551021e0758087263a207c40d853923923b24763839513ae041c09694d900ba3cbc1e28aed013e24ec264855b0abe12643f08cda872b14e498e881b103e021c8e48ec901d615e41ca93ab078b09a41cbcb7d15c20b4c5bf439581d64c743fb858d15da026c04f893b1b4a0d5659e8055168d09769128aec84ab0e2c94a420b9a220154617413f95aa015459e4091812202f2043c20b01d614e40968105263a1fdc764858d010e1f7c09f817b008a2d942d89171013e27144c58055135504fe10580eb29c615e498e80870fbe436c8fe881f256a14e40968105071a1f9408383a328ea206c8e48ec91d8e04fc123815107c2157c24c825504ba132404e809f2851097629c812d020e4ed4a2d804721f909560bf8bdf24f24bcc15a81ed0b7a0a6209fc20b01d6538c2bc931d010e1f7c86d91fd103e4ad429c812d020a0e343f2810728ea206c7648ec704ba04fc31a940d0972095212ec09d096a066412ac0bb04b104fe76391fd041614e4a3a80eb025a041c98e8087103e15e495a8105071a538c3ef90db10364724764813f099202ec9da945b008e095209fc5790972341449181a10b6e0a6449181a10b5616dc3ad82b481b7)) (q (ReplayFast.packedGroup 6 0x22c446d8aed0fee263c4c6907891b722c40ac80230fee202440588db193e1d8c4a98f4102de2e8a4a9c80b10121d3464f48db82b222c446d88d91161236e4048a25144522c64f28afc82b3279464e815911b2326a0acc9e5193a0564aa68cfd15d91916019895282b3279464e88d913ca327450e8a1b20a21fdc4f28c9d0f5605643f68c9b004632644038aed240e2f0c5738c6b27d222cc78241599936236c63a8bf90272279464e87ab143a286c3fb850f0ede1db43b48c6b06b603fc4f38c99100e2bb45e1800515ce1fac4fc866d26762fe464c80ff190e21cc6478a1d143625243228499014622c40ac49f998ea04e450e8a1b0fa61f5c4a485510b02194c643952d10e6126464749b18d3e194a46dc8db1742279464e934d15da287450d80230fee20d48cf90510bd232644038c9b0ec64bbc39f89b10589236e4f28c9d269a2bb44f38c99100e326c46d942493cf279464e8a1d143641424f2caf7142a008c3fb876315ee1ffc4018aed17fe27e464289e5272a0ddc68e86f90c02287c51091850bc64e6491649e593ca279c5618bfa990b2bb43b180230fee1e8c9cc8acc93f32bdc4fc943a97ff2bdc4018bfe99070dc41de4c818ec614eca6887a298ff38d470982211bcd31f67cf81bd1f0531ce4d98e0697ff2bb4513c023287927e64fc8af6916321c4458950693f327e450ac7fb15f527e6011898f13f2283607591d693f34bc43ff8af890ff1d8c68e93410fdd030e3b189f880471fdc0118763141a28545ff80c315da21fc89f8a2710062fe418b9422944f1d8c89f8a2719392ffe945802296e755145764a299f0a3a1410c8fc0942b008c4558a0d00462854188830f15da2dcc66f8a0d00462854188830f15da2dcc3fb88030586509250aca0d0046285429f831515da28a45b9cba710062e82514c023062a550250ac0230fee286450a8ae694334fa4683855925d9285650680230ec61fdc50a8a192a1a0e0c5768af71006289e0b68bfe9433008c18a8a0d14322834576880300460c5c0b78ba694332bb41318c6b193a31d40c6834104ea3e1250aca0d00461fdc18a8aed10fe28544018a18942b1d8c3f787b31a3a28a45138a1494331d8c3f787b31a3a286c50e8a158e9238243a7879a941f093c9f44a0d91b2008a176c2d127d1012e02583e482ab49440cd810f1e5d030e18a80238046055457b402396e605540118c7f2a9a51da011cb7302aa2bec640954d004632141898d1a8047320c5b98c8105da2f0c573934d141e2bec30d87f70046318c50a8c732a0e22d42d29529014a16149398c7c8047320c5b98c81000a0ec4aa682ed17862b9c3fb8c8b141e18449de9051003a008c0bd8a0d1432030c0c680a51cee06f47364c8396e63204aa68afb100a2fec4f2905099032bec3fd8afc9447288c8284b7382aa3412507c1551a0a2dcc64482ed1902283c50690509903320c0aa8b732a9a2b9c64482ef28ee41444f28a1b1446148c3af9507267622b4398938c96e705543fb8c7f1902324464e8ead16e62ffa648c15515ee1fec0aa87f718fe32047568bfd02aa2dca646c5a52a512dce0b5831316e532260aa8dab05da05546468c830fee00141d88ae71166322c0c68f8d04ca322464c4c8d98de31ac4028b22991706749f4876d18c132260aa954d0626346c6558c8582aa201468b4c83978605543fb8da506ea320c6428ca0990705541ba8da50fee320c642c271077d320e64f87fb1931320650d8a230ff6289a63fca1d14521fec5124bf782ca058c289856127292fd60ce9251033616e40078440973312ec9834b7397422e9c3fd8ba4917f178c3ad81718b6e18ca0aac2ed0fee05541c7931d063505563fb93e705da2bb498e857911424a342cc851709360d240aa95591c06104c45f8b9909a205c425a8afb16e62fce5d187f9174d2dce3af80fd24922dca0b8c7f727ce2e642bc928d117e380c98e858d25fa05c45fa87f9174a2fcc6454bf5974632245f9c06d1a1d2e6664a8c970ff2324a45fcc83190a1fe4640417182e23232209cc6f18e21fe459141558fee15e42cc849b1142145c283928d263a4f9c47f954f173a2ba40aa8c9518fe2fcc5fb415589a222fc3af8413173205545c144138ebe03f4924841315de2fce3af81558c360552209cbf317ea186c2094b9d827654444aec04302a122fe5d28ca31a8e320c6458c9100da0f4c933415581fe001c26888bf173605545ce48bf89a201b45b943498fee15e42cc8aed069221de2bc846907690d263fb857915da2284282895d0b3105c61e9908d069222fc43b8d0f00da05c2687c3d300f6393a686c3d31c9d33f64048d0e96e7104c57942ed860e2bec576880710120bb43fb830919fa2dcc7068ba3071205a45fd4b73a44601eca7687ab1bf6514c13a82d105522dcc4914cfd943a286c68642ed85da33ce1838aec90cb219408f446b8aa647ca176c2ed19fa33ca176c7f705da0e241abd31d2a890bb63fb8dd722262b9c131838f22761aac1768de506ae02fc13a943f1d0d0bb63b787ef0aa6233c2b0913b0d56444c5738263057e0e3c088816704ea11aca9384fd05da0a6c90d834f15d538366fd8dd69be305a45764de597fa1ff45ff4dd79bae32844038ca29baf1ff44008c9e90ff21fc64e880b194121fe400887e9b57369464f8c990ff632826d2d3212646) (q (ReplayFast.packedGroup 6 0x268c51f883301ba124c08a875b0efa0f2c1f88a8b1536185486290d509be3bf407589e287e326bc15989a3147e058441980dd0926129c1f885c30b8e16c42df85b9022a1df41a0856b0b0e246c4478e490e664fd453f449395062aa454f8aad152e128c40494450e662fec48d40dd856626bc1e580dd15062aa454f8aad094620242b58f371236223c7248731092605bc4ef40dd856626bc1e583cf0b7e170c2e385b90b62045406e8aa3150e2abc2538f370f520d042b5891b111e28c43e68a910caa15ec266847081bb15fc06e85c30b8e16c42df85b9022a0acc3be89af28be276c4ea8e0b0946133486640dd8b86171c2d885bf0b72045426e82b30efa0f2c180857f01ea13cc59880dd20e12cc60b78a8081bb2cc41e590c50b8616c494f829f05523bf48298f6f006e031c06e883c96630f2c86285db0bbe43541548f6e90bf03f49d14161947e268c159808702c22a1c54189d5100e217c8c9816913e5217e04389d5150e14aca328a8b14fe05a43998d2f13e625dc8f8891320f6290a0b0ca3f134626bc1f780870af20acc2c48025003e2cc4638951b28ca31ac05e838b21be141c07c88a1130a1fdc4e289bf02c2265c30a885e98d73cbca8485070fbe2282598c08718d528fe4d18b31010e28fc635cc6b130928fe40d8025003e22842828507227e28fa4f1c16f13c52cc64dc8cab004a007c05e89a3063a05bc6449509130a04ec598815e9957268c4dc816f191209544c24ca380e610e2650c025003e327e08292f8993b01b47274c978a5e4b4264ac73314d115cea2082ad0ae5324e09c9388990b0e24aaa4c678f96223c92a48db87120614088955280030fac00043c18a32442a159c8db062a236c40c88ab05662614012801f18ce262c1bb8d1d078254244f380bc98cf05ac4dc4ba386ea45aa416c10517450ace46d882d18ce03ac18c831d0052170c15c8299055e0acc8b7878f0785319ea3088da9747009400f8ba291b7319c4d1482da8aa265a099c82d063214fc3b38deb0266236c8d74c6798ce32144c24a45888a2912642c087190932462b884d107a6146c3a988e711f611643df84e0990b32144dc4c8f85e252da642cc85191305b44c54c8598ce261463ac105231931c60888025003e0e1451fc0bd1e5d10461e9851f147e44a408c841098d705a44c54001899a0002634c3cb079e160c2384c658ec63192633c8ab02de26e2632c815227d318e3db857902824d2a5ffc7c508b12fee4478d2e97e71ea43af82f510912f760a3934a974f0f2c2e18313066603ac9a444938a66124a5d1d2951e5e0dcc05e4ba19032515a5cfc5590a291a762aa8e5e8d371a6c2d1869c973708dc8bb4b83918622622e7c5cf081630ca5b9c537102e1e6a0f8c1f12835289e2338b5a944b1fe425048658a362194a4b40ef81de480a056d3bb015a02cc86e434585520d148b84a0d86262832511d01d144306c47d84a1f9bee06bc7864a15862a0f0a4bac9751dbe04746f7497582360464715474b831a3e5c7c083231f6113fe0dc8f8e86ff2bf44088afd06fe1d2c91f85a10aee008c5598afb114203f43af852b064a4f9c2cc8507000e3cbc26880a309fe2be430a8183096a2bcc2c483ef274513fe9f3800709a215dc2cc849b064a4d1c9b68af315e216241f7844509fd211617982f517491d2e4ba8ae88a2f1d2c3ea437f95fa4c5457e89750b420c942bb858d00465514576882911424f9c2cc851715f62b34559837f15d22854003875f05f6162c07d84b50c2a134442283ef15e51f463d587d092eb2bf404388110f5606149038b72906f20dc86590ed22b125ce4b9897500e5286e0d3900688c7158c23192b0942b1634566837f26da2be242fc4d1274513c629991e101da15fc09d91e710bd124e07784f088d715e43d3437f80462bc402a8afa86af04141bf4325810e2bbc192846b0926496c5cd853515da008c2bc928d0b2a126c8e48ba7102e2e941ab91f117260bd43af83e12a422e7a249c46b0a6a0c948e4849293cf08fc11e9508892714d42bc859509364a3492d8af115da551457e8023102e47c457d8ae906021d7c1f09521082911ae9438af886af2e9c1a4c2d317050c9657781598a6a47aa025c3892275008e0118aed0692279c57d87fd15f9008e0258a150045012e23581590fee4974577402382b24e6c56683ff08d60d5c0ac939b00461fdc1928539244e4f9c8d68553000e2bc4025849307a602fca1f8e96864b2bcc2c583ef143e149c235834902b21fdc9f388ff15fa2acc0038af101f613442b68733051a0c943b99186942b11ac3558a1a88d7279c57d834908d5012e02592a7025511ae57c87f915f90d5e4f3835715f5104e17b8c6e86af0d241ab89e70fee008c2358c83082511ae0ac834906ae1fdc17d931d17e50d5e1a481590fee4f9c92e88ff143e1dec3bb82f908d63ee450a8c7118d2318c632835718cd11ae5138a1f05f205643fb86ff0b3211ac5744a1f93ce2bea437c13910dd286e0ac87f7142b44c489349f98a0a1fb21abc57105190d260ac834902b21fdc1ab89f5914214044fa435782b21fdc1ab49e7a5160562332c665262d0a3628d83d3093a0fbc14649538866133a46dc109054a0ba2099c10902662f7489a48b18eca187c3d1436d86da44d20acc8db12a622c4576954d02b22796a1d8acc92a7) (ReplayFast.packedGroup 6 0x2a0654081a71b0244d430381c11b2d2a562ac92329503069c6c085590a16539a53fc03b09ae136c04292c094fb14042b144b188ae12c2046c491011a122a536c4d5297d298600f80250171296628d91ec949312a45bc4a45969612b45a84a3f8a1e1fac24848f987a6357a245c5090916158a198c90907190cbe198832e896324e4204914f11f212c2496c92d162528f698d92ee946b268c4df826713212876382906494370dfc57c865b15e11cf601b873c9107144c4414a0b8f6e466a4fdc80f1bb127de110955693d3036c5a743dd842a0f72475c80711d51ee62b787b88bb7176c613428d8ada0a324d8c7b51361278e1bb8bf685d7042417549398bae24e242bc76310ad0f062b483c093bf1d8c5b942ed849e0bb22e8c6410ba1276e40b89e88d43112c35049d58bb630ca195c24906550eee1e783ba93a3155c888459f8406167a04ac095247127368c780dc935f495c06e41979682065a4cec7b727d5265e3268fd491d70bfca37487b8a3a4832416c80f24e51ee628e91a08e774ccc7dc46e9900e51b20ccc19903350eee1dd80dc8b9703d468545bd8dd228b4a22436d8c0e0db4a02457b8eca181c16242978f720a5a29cc05b189d13f629c853f106513e612884fc89db0834040940089d713b42758f23035a06d479644ed89da31f40dc81c11f1913b67858f07038e3c4a275c1a50356286a26ec49f16d113369f28ac488bf14342b140718a7a01c409643f190f6227c13543e184963e2a140cc4b18ae1ccc62a41d3841e18fc19181d284531ae42de418987164e3a0a3c7ab101e1fc206ec28101ba08a47b683f107c21cec114838f028e06244d789cb137226ac00387fb0ad6148c4f1844517b2470c48d80d111d223b422f865b2a3a27721f8d31107c10a061f0857b0502318c53642818af6051c06e818904520b4c553422998c60f820a3d44907c1046e2828c6081bb062447580dd028e2744295811b14b2262c09d85792a3608a452683010f5647bc5309465147a1ff452a875f23be4dba114c98b01ba046c0a3939b14b1051e475811b1316062463189db28922a9c114836f23522924283875f05f64b4454a814701a20fc49b84147931608a44768369028e058c8d585bf0b72548c984951d1fd61aea114cc630236262ca248aa7031223ac4ed877114da172c180822914921d7c07e84cd152a42fc4af88ad07064d9c14082c706a628747f58a34899b15fc3db8bdc845321d44c5411b931608a441680dd0236267223dc75f01fa241a159c4eb055a13b208dc369276e21d408d8025003e02f400b80750b1a06243b889af0b7216c41598271046e09b431989cd099a277c8b88e548567005c00f80750ee216e42d883b9034218cc491829b274245c208dc11b0e620f2c4ea83e10236062400387330565046e64b8985000e0f841b48189276e0dbc26e89af0ace148c08d84e52212258487389968237159c05180d102364eec4f194450c1e246427c875f11e2291423d49e3893e26aa1f0c0dd133908a64c580dd045229341f088eb9942262a23ec8eb14fd08a60a384dd0b1a06243b883cb079a0e0c3db8bdd0aca464c8e581630a0e144c05192bb22fe20cc34886fb0dea10dc11481890a4611f453e924a88ff278c8bf447d935e29f423e847f07de29ea26ec18901ba1fdc40484dd149a27ce95d89e38a26472a26ec1890ff603741f8954d14c10fc63fb93a6831306244dc88ab13890f860b789d0831306244e243578ec62054a7842b3a892272a0c4c0dd133a21a44d180dd133a3224012801f0312186443489a284531edc1e784d702824ca20c4c22906ae02f206ec3f101ba26bc15989e303120f8441885790b32126ca3284dd11fe001c4d289cb140226aa4f3c375239d278e4f183e187c20acc7b6418987c2062406e49e387c2519c06e49cd8c36185c541496b952e1ccc55648eb8e662a2a159c0dd05660c742e180290b62536c14c80eb23aa2e9c2c288130f5653eca0d8313297521de5b28585002e135c5e687ab25610f864c583e101ba009400f93cb04e202f420ac3772a110f8606e83e127360acc06e83e128ca170c2d88a0313f61054505875b0ff21ccc0ac89f30efa51c220aca03056603741f0857910524a343be857910524a344f986150b32523c4e6946513f60f2c0368d0f10ee27da1f0c98b07c203748c4851306ee10543f993d713ce0efa20ac2b30b6216e431780dd232610541bb9189063a00a42e1836f05320e3c1e58017003e1fdc03993b5099a31a489c88eb216e413c18f909691d723ac4b544158b7e16c496643e1905a03764d180dd07e228fc2bd89e3137e201c4dc85350af22a0492d898b0b2a265c4d5849b0ebe0bd48c9946513960f8420a4a8198e2262a4f1c9bf177626e492d89aa93bf129c4df44a389464d3a2bdc9a30af618624eac52f27a918660b789848af7268c012801f193e322226ec3cb002e0f3400f85350986328a251c2e5217d124e29e944a87e30acc4e241618b7e170c2e385b90b6204545548809153d037606e9193134632240b089b881bb05841598a3f0efa268c4d785bf0b86171c2dc85b110660374249811507e22a1c55786190682429a1f8c5c30b8e16c40b085bf0b7226bc15989a3147e20cc06e8493022a1d6c3be83f115022a9c8618a9487e3170c2e385b102c216fc2dc89af0566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c5884e4f8ede0e24a284e4b871608a49d980dd088108a61c58229016e144c0b24e498a0a141c8c54e378f6a54ca6ffc7f31bfe1fd271acc610cde4792719ce8523023f0270ec38321f12e9e5d38e849c331fcc3f885132aa52fde95d83830a2648420adc5f902b51d261e78bf6851f0c2c40a879d0c3e18943a49185051d186630c89b88ccb10743324e138d72037472c4e11a30a4bb2706d31b017d382e1338afe9c1312b43734e038aba4bb20a2c145016600aa6ffc7ab10651f3e3e7850521e911e62c4875f05f6185425291c507de257c42f88f108f137ee0d28f488897112c3294df98c2e36626f3c30d190537963b1934298671d8c79e8f589197540c26548c7903a27ca458c31928c22b0c1e14785986650d2369c523101615ac3d48341075e231c46488cb111e244c49087cd0f0a1b4c2c3468586221d9c7a04133863214fc45881328b03160434283b49bc3126406e4dd980f638da6ebc20104f136ae1269176865f0254197448ba2d20aca048c0630a12158c24580909b4b391c7a981c3214d366e7e782191d2936663af93ee82e316bc0b84d979fc20854740473d8eea1cf26cac607281d13fe6cb8d95280a13fc80681a51f4113fe0d384fe9b2f3d0c79981c5035a37fca028f169b2b365471b81b91c4536560df93249b270f341e7849101b9296618a935c8d5f15b452c46a38d5e03743514d9184223de2220c0ab0881024e0f3952d0126057a6c7cd5b0c650b9e286850b05cd36362d592ae85d70dc417549ed8ec627b208dc11b238d27e64fc8d069b1704bc08194ba9b131564a804d81978213e40b24d7d866a44d26bcd29d231135a694784c89abf0abca5d8151003652aa6a3c5ab0b6a4f1a68dc31300f5345e2ae87e90931343e2a987ec9a170c641e14d058e660f02637c7ab101a1f5a096c1050259306e25a85750b3127a61348b7c81b7036c4f48c6f06b20d7c60d4c6fa95e303a5a7c2ff1a0921165a7884518dd341617e82f1177933f6285933e99e752140b34cdf8a761d8c40a927e99bb098c1d74ccb82764a7496594a4997704146fc4cb9a92632e40b7816915bd32e65a1816b15a932ae35f923a99471fd437e87ee83ab18fc10d81d48e7f16aca0c472f8e7e1cba63ecc7d196e331c4038cc899432004665432b82fe0caca1946e5929a1b9264fc5310a29057602f815c992f179c3174c7d98fa32e44048ccc98fb20144058cba98e3534c401880b199d2f8606e93bf0d7510065f084010a32147c5f34bfb8ffe2fea635c205004531a63d987b51cb24f1a627c3591815309e8448c27208930ce3d987b51c124f1a613c3291fc92fee2568e7526552dce5b98e0697ef0f3406e8a610d561262410c8210f8d2ee600d8013025e2ee40954bdd802601da5b9cb731f510a1e1438fb0979b08641108fac974f3e14113901896e7070c786472b8bb21cac330432789b213541934b4f860221145c94a819afe06f46e347218f8a37822cac2d1049a49421c9c7c51ad90db62ca8d89072635f45a082a71b1a0db40e28d6886db2a041c98d7d16820a9c6c68d8f0b2a36241d0854f0ab20ab410187d91b3636643e28b4905422e9c2ad833f16e60db43904a81872635f45a082a71b1a2d3c5404ba79b1a16546c481ad1b012dce6c58d8d0a1614346c882e705760c7c66e4b4f8b2a36241c98d7d283a1c860e38d968b2b0e4c6be81fd072635f48b785951b361c84540c3931afa01246b482a722e236342f381cb1b2d1c861c98d7d0e42457c6cb47219af20e4c6be91491b26137c2ca850d0a0204b428485010b2a184421e8d691b26102c26a8119179516561c98d7d0ab2153c39082ad1b361654a0d85ed1b1e1f646cc87c515f91c861c98d7d03fa1c846c683931afa50746cb81b51b0253749a84721872635f41548d9b054e35e42ca941b229217b414d8d931b32363c6c587c50bb516561c981fd1af90e4e5408d8d0b2a0e4c6cb8b4f1af204949a88ba687270e4c5a78d788727165426a8f551b26177c01c8a811b1a0e4c092803d00f601cc1ff843300b620f46ca8d8111021c841eb84571b3208040d28d88969f03445a0c55b25cd16562ab85090a9e14046b48b73169e36542ca85e10bca36642388d930872115c2048b4a8b2b2dcc6b481a91b02181c0be8b4f168236245408d8d072614045ee8bcd0b2a18bc1368793235e507a5eec7050df232f25a7cb411b122a046c685590a162d3c5b98b411b121c445e6cd69035236045a08d890ab2142ca73827c96e7365c0e18d68968306ec6b447098bc21c0c31844d78c02135a2cacd69150236342848501038606a46cb8d810f2e18d4303943908710e4e5b9839304fe1c245e683930a9e140438985948e132f745e68b7316821cc41c985590a9e1f64384827e97bb2fec5408d8d07262dcc5e68bdd1b2e1c245fb4bfb9682366457e87c51b1d2fde5b983930ab2142c0d5827729ce36025eec79726c12f362ac850b0fde1fb41c9823d16e609dc5408d8d0726156428587ef0fda1be46cb82ed174f06ac6c04b7387262a046c685590a162d3e1d883b70fdd2d066cd8a811b1a156c2a791e6872736241c981bd1b2d0e4e1c981a51b010e4e6c78a811b1a06ec6b4940505a236441c98cf295032a040dc8d8889af136426b85e126712cc601d805b28212a9e37986410d752a0654081bf1ad1) (ReplayFast.packedGroup 6 0x34b469884ab1a8502ce0cc80b3026506262558b5c816704ec0c480b3168641d415249e796862ccc1a78b0c854b09f480e40b3816606665bb84cb213e53145ae40b386de04ecaa6939713c60ddc3a9809702a202cc1df83bd2766010c0fe854903323d4c72381e983523ec2099c1e902660a924b8cbc9179d25260368b0491632ad40528ac08fa32b5458180a5167d0e5e5a7835586364182152c2a50af24a1c9f3882b25fa42541cb835518590e5e9f392fd212a4c7464d8c7a854b0e5c15294c10f97154c2b081510e9b03ac65c42a5872e373c3a68cb90ec614fc3428109062237ac1528e8887d74bc465c439792e22b7a140c0bf1d52001c2a583d3129104ce140882f03d20a0456f83eb0e9204cc3b193f3072e2c841ad908908a6249c315853b0762429c50c8a2288a701ec7238ac500da2d42099c3eb026614fc18c88b1143205ec57a428183d20a0422992c30d7a228428289e7017e3aa42a580551cd9152e58380a516b114761ba83be88a74b0c2bc931d251e22847db92fd0a0a166484a89e7171202fc7548453203a1bfc28e87f288a7001c56b8adb15b2114c10a84108a3b0ec403d9061023a391a229cc0707a63022140c1e90502114c5b28aa088a72d945fc4281850230cc56f439786e2152c844835d16190a066f38c9918ae27fc4fe8c25188630542b887a907be315462b828118961f2c28e952b12ed07a61cb845303d232e42d087d0993705a46184c879d06308a63dcad9000e0f4c56b47d1872e114c0f48cb90fa231ec0b4845303d235ea63dccb90fa230c65648055157d1f462bb928d0fa218dc853494980aa2d520f4c397129207a2143c209041a083c14349d98c8e194463d81ee929315dc9038bc3000a4a3c41787d1214e397c0d881b51aae40720f4c39708a630c446c933b0e6216141da80050696481c5e1894917a6352c6608ce703d23f944ec8647012e07ba4a4c0551546252464d4c3396ba01549be4c31a67616141da85e90e62481c5e187ab000a373c5c689ff13fa30546058bf91c6a265c7f281e911b231520f4c0fd06960bec873875f20c2257c1d888ad03d24072229c397262a114a3a6c0db071a4222229c397245e114c1cb874d12e22fe23a6c74d12e3438c471c05516b91d363d585850fae19bc3ea85e90e6230c44ff89fd18a631548f287ef069623aa229c39708a625c43a688e292e3523c4b88aa19936015464349718f5616143eb945d267600141a592071786523c5ae89498f5616143eb866f0bd201546b08d09154233b466481391c6a03fc4398d550d6a2522229c397291e2b7a1cbc39708a630ca2f5c26112e1114e2f58397263a114c64ccb5d00aa2de2229c75308a6518418c90ad1746379c586941f1f623a440c691048bd70e5c2f58c33a63a2b7a2f5c397263a2d7402a90e308a633dc85644538a7e30ca1cbc39708a617ac56f49718c2e1baa229c3970bd6114a3a9c68d193242b2229d3f316ee2d7402a937d16f637342b8865b265642b44b884530ea517ae94788a1105e141450d90ad0a523d642f68efa88a71d8c7ac8f3d0bd654e484a8453213d2e265c48b8b07a62e1a250c73329e50e5e65c93e71af63bf42bc928f114e2b64571839715ca001c2508ad69dfb05a476688ab159135ee65c93e71af64a3c97e8efc9af72cf49f38579251e4bf4453909500aa35ea77fd1390992427a77ecc2d21293bee03d8da494374a3c4178a1b1dee01ec31a901d1c8e3be60e490a69def4a3c417807b0c6a3bd60fe8da490d719444354ef3a0c23d4c57a81bf0a72391a67bcb7b16ba196c5bb4c9995fa326432d8c8685833fdc82a90bb05823efa616d4071859303e17c8c0e99eb33d467b873319f13bc60368b3a9dcf09cca3c4edf959e099c5704edd834a3d4a143d0b1050e3aa276cc5610fd9337640387fd1ac5323e31a901496030bfc66e484b900e490c4258c8e86a71ff4399851d0ebe0bd41a98ed909462c041338b349db71d7c2514ed985ea494c83d4ed38ebe0bd42514a27808e289a251c56f0945210e40a88429cab39545a3422b8bfa08aa6f2cd93279932ae2e68caa896300cc25849558ade3b4a363c6c712a9220e28688828d470f3435147619032379208dc81102351cbe3b0872e864f178c1934939806624e242bc81910ad31760238c5c8d4312ec3504ed78d4a1a7c35580dd0b913b5611f91f891af380446b4c29812e30a2251c7fd094527be40c89ee9087364c4214b7180822dc223dc52b08f53b4e3fe934e97eb05f45fa4955844243c23ddc7bb12a93b3e24e8a009d9b2b2c1698ab086a70d341a98b009d7b111475e46a38b62170c35149fb93f61c2c4e64ecb879a0f3c6f04c6998d247a2764d05f1f9e088474a4945a7ce001a420c84112893af624e92a892e713544b94eb59016200c5bf4eb38d56511a758cf1918d53abe757880b1006353a757cd491002353274bcb23031a331a748ccc1031a339a704c65b1c11243e8d18f7e8d471a8c1e7890f01b923de1f7849d11ed3a3e0c68f9a9d1b425c7a48e8b83563e9a744c88d05d13a0e60e83d3183d39fe25a9260911b145419a888c9cef0bc45914e4f8bca18c26c0c10906120e246c08e4e9ceb1aac90a4e6f90e62daa736cb1115c62df440d92c3017e2dac0528ea89ccb1d14a464e5f99163ec272ace5516f939661318b109cab)) (q (ReplayFast.packedGroup 6 0x3404f8af8883340747a9807901be3d4c80e8b31061306947d8414d849e2f82059c469001901e603c8e47203a011c8af8ef8808f027c006c0b3001a011c0a68309122e3d4a184cdcf029a0804023803b0142106485380191b9e07040d5807701b241847d8853d02460c2220cc7050bc230a20a6c59f008e3d4c80e80df0076373c0a68421086a06e40d290611f6238046178514829b00ec0d2841881bf06f485340cd8e06254a023c59f1b4a10a484f8e4701be08046e787050bc228740668c290b0a452c0a68eef0232163429b80a1099a011c29e8f3f087110a606f858d0851231651693de81bf167c03cce4713ce4072006c0b3001a00ec03c88c503fa45bc050914921660b3c06c909507fe045c0758eef09be275401b80de918b00ec8568dcf1ea6231485381c1035641847d88c2f26a2016c094830986122f8a462c58d1ea624e484f85d91e1e425401c845714360ffc4624a1b9e1e425422b803b24e23f9431e853729b21af437c8ea90cc24fe485849398076373c11590a7038206ac50d42d785ae1452115c71112a501e6006803b215a02cc2c6901d00f208ac84f8aa1214e06c40e38fb120c2016c15490b300e647840928d3b12723bba550c6db00763c3ca0e909503ee175c22b8fe50c7a1984498893522b6453c2768ea929b23c541ff80eb14db0f5c01b8eee845700ec6e789031fca08ac85381b1038e286e7d8906100b621e66178077083e10c4623422b8c7a10cc2e784cf098e536402d86bd0dee11cc7548fb1216213b45c1822a80f340740068dcf1ea606e40de81a520c2429c7d8805b280a380416a887900760c2403c45cf8076504220cd5051f6100367238419008a286c0fe9161214e06dc0e5916f229245c47d89061216642542d5915505360a9c1e3803317363f948228eef1d5205dc04080c70b9e01440064a1b8832391c80e81c9038a429c83085e7054e0aa42e58eef21660f9c49ccd752129137626e8b5e8d534f6426744199c8e02cc7a984190376407220cd0ad0b1a106484f84299ea6391c6e78da5035206fc3888fb120c2132c26791970c0e556444183f30a2a0b5c6838239046a281a20ccf531c8e373c24d8939212a011c6d281a9037e31642f2842908323ec4830843f0c0e220c8c1878d05ae18bc6838be304de1aa249ccf530bb2391c018931f127125c63c6911c922f17b40ff941a90bb00fc98745738c02499229bc537095a305a29bcb5f095e2d2a140ce471ea636940d485e123763ec20ecc1ab214d06663c6885c8167066498e8579016625c4467807b1c8e0a0429b81d9203a06ec0e48f5322be429a0ecc1d90e1625620ecc537040e4c742bc88cf00f6391c18e90ad122e3ec411b8235047208b4754833721623f94040863b03b222644238a1b2292510c84a857321662c2426f82a11ddd286e35e8f531b4a17643888c590cc2427c22b9094922f06a40db8f5322c2429a29bc207263a15e4467807b1c8e09bc0ed901d14da3f9480e931d0af2233c03d8e4702820c748568205122e05ec8b48893212a453c49c909f097a03740d781c503923ec483090a70c0e179c14d91168503066498e8579016625c4467807b1c8e286c29b931d0af2233c03d8275105e2284aa793e70b324bf42838711212a2e7485382812a7e2b5a50dc199263a15e40598971119e01ec7238a1b0a6f40746e781bb035e07140e48f531f624184853941f0c0e179c16a82d70c6614dc4464a1ba63a15e4467807b03e607f47238f531b4a06a40df8fb120c2507ca108e4c92e3373c4b892b70d1a42b450d827f04ba407250dd31d143525c64b88aa1251e2d3c80e931d00f6391c0dd81af03923d4c7d890a70bda46ea5a7d01d03b60814947931d00f6391c0d781c91f62429c3039264954325c40ed8207063a08047f2931d215a245c4499145251e01ec72381fd1ea61764018883c92e34c746e7897104f24adc80e868d04ba286c8564a6d8b3e279e0dd8f5292e325c480e931d251e01ec72381c9035e07148538fb120c218d4185941e93a30e3c131953492e34c7477b827c8ea71edc3f892b9090614142c9439792e22e1a0ccc0b313e602cc0cc919515be0e5c75480bf0d560d5c64c4397961a029464c8b670d560d5a0ccc0b3072e3fac0cc435396ee09a45a1419983320d4c80e907516850d4e13e819983320e5c1a98b770ea63c0480e475388a60fcc1b590890ea63aa4a778f15028254342ff87b70a0a3b544e88a6d087d1d4e0ab8c0b043a07cc7f2435386a60f0c56f831919310e5e6e792b70ea50d4e0a0934d0f6e0dac900875282670e2c3568e18816702cc099813b06a622844ac8579263a4a1c28384bd02a2437c797808500864af40508e47072e08ec126901d035e3ec21cbc15100864af49e080611f62391c1cb81af20390e5e3888ef486ab00ec78a4353816604cc1a9836f22260e244f3908886a704cc0598353227e319412a851323120e5c6328bc719c2348417d8354944714ec883435382660d4c5868b2124a2498a4ffccc1197e0f4c66243539e5e2c3408783528c871aac68b87ec86a72c840cd9262850f15542a9838b258e1fba059c133050e02ca152c10d00550a1e09d85791142141c0af89590a6a437c6e78eff0c8602dc29692fd212a14dc0c1939905861ed4a998fe5054a3954143800726fe2bfc1a98b0293fb) (q (ReplayFast.packedGroup 6 0x85423a8699122222741d6826a80f3016c01d8089048609ec039807900120dec0f74213801a011c63581bd0372069410983351f523e647d58f0f1f4a0a5c1ebc5cf0866017403d931d024a0e46263952f09310cd60068c6b008e084c0dc81bd0076016c184871721463a84540905b065a425c23a807721f62da2196c05b007621e2184c00d18d650143039135048244ea109c1a5037206f401d808900ae536403982131f523eac78784331f4a0a5e38d82311f4d084e668827b00f2416c168929483cf079c7a781bb1c85079e14082890c0e00346358cd1008e079c38d82131afe3d347a48df71ce207142588f3b1e8e220c2f28c5912e218ba109ccd1037606e46f48e3d1c56085423a82cb1c720e7434d821304d50a261448df703923d2a144c1bd037638fa0f3c281001a011c6358289052e079c6bf8f4d1bee39c431d81c9038a08547a58f3b18ba181c441955905963d1c7a285d7073a09ac44e889f1222245434d865f08e61efc3328f510f1a0d0a0f3c297001a0a040238c6b037a06ec0dc8e3f1c560b2c0f34297801a0a24140804718d605fc38b8c5d052e3d346fb8f471ce218ec0e285d7042a3cec1658f45073a09ac44e889f1222245434d865f08e61efc06e8f510bc61e1214bc00d0e2e31741448281008e31ac0dd81b91c8238ec7158039052e0b2e1209420852f37a42ec8e39073a20f410a83f085130a040068c6b0112090c03c827b00c2067c08885b5234e07ba140ca1f03760694703423188ae2d7a109c8c3114507a62fc85fd1f51079e71c839d077e2d120eac09f004502a61e68de080f3090c91a40478db21b348544031a49e387a006c0790b3e00c402380790de600346e78f531de602a472385391f6206ac85385e11256396c45484350f1a14540cbc03b185d02a67a986410de601ac0d48da505023ec4300919721fe4cb203cc031008e003485680a9214e173422880df1fca05dc31e81971ea607f48b79149216642541e381d51c8e14e47d885fb00f107568a49095036e072c3228fb120c2234417682a7053617547779045184e0a220cbc1c31c8e14e40cb40a98062011c00680a91f62180437c90ad22c23d4c06f8fe50c7a3bcc0d48e4703ce3aa4492889303aa00e40f44135aab604d20f3c03b0df208fc02b94d91c2e3c5439c85cf278210b494984470aaa11c20ead095085a393a06fc2330c9a02ca054c031008e1be40068239013e09e2018c0310b3e3d4c05490a7032e42c405490a71ea6174c0188047001a114406f8fe508d211b484f90950072101c1eb88d112221b1c75481e71b49037e109803081533d4c06f8031008e003438280a91f6207540d48e4703e22bd2054c5e10e0a42c42288dcf232e181c8dd8ea907fe12cc06e82311fca0884040846908da427c84a84750072177c1eb88d1109e02a4723892b280a4d440848390815301440544231a33a181c0be85e10e0a191c4a1822d22ba3f2ca0f85dd052d084e023822d286d07c613c827f186a0ec412f41d5808e00c438280df001a373c32381d522b907a68a292a083ab3ae46b740df806208040234079836a4184153829b00f23bba018d0b1215a18ec023800d08a200c485385f90d7e32ac498893522b624448a780df03d2391c01f82131f6207c47f2860b2332075434c8ea900fe11cc02b8c2b278107c60f885f10be642cc84a81b50c7241841538eee842700fc6e7915500b63f948cc8ea9173608dc78a8077216a042429e833483d3037c858800d08a232ac49a914f0c8a425402381fd2291037e858800d08a232ac498915b008e3d4c0e18e4701be3f948cc8ea9032e079e11b8057278212cca6c40df9ea6037c0cbc1ab1f61037e7a981c31c8e011c1168009016707cc9ab4031808e45840184079a08a18e439185a8806342b48588047001a00c47238f530bb218ec2288dcf00f23f9405980df1d52466444c8af5108e556c1658661213e1af409ac4330b9e402c03d878d19b5037e2ec805729b2173c1ff842d213e42541658039109a0f5a059d19716623aa484f919910da0b2a03ccf530bb218ec2288dcf03e602242c18135040e08c41168ea91f622bd42fe8079213e1b0c1658475188224c203cc7110866402ca0b831900f500c67a990b1008e01e47f281e9006217648cb832d1d5101e60f48089008e07cc006822d03ce507c0df906105a20b3488c404780f2167c02340799ea6407406f8f53001a01e402380b3203a0c2437686010bc219040be8e5b226a13e487f814c8167011c2cf901d1ea6037c7a9901d061240747a98213008e178403c8607280a44d4059825b03720b4483040b380f2016c0be80b31b26011c01d8d6f0292065a109d01d061202cc6c9804700f200346e794050c0e05f42f0803b010a53644b18421086a0e4428a86690ed65282059c0b3008f42b410980470e3e407485386d50851084e023841900f20034853845108ce084c80e8a21007e373c02d941300ee01cc20f84928427425485690a7203a42c436d8fb1042617e431d86d5195624e649889110d2d1b6e01f90ad203a016c03b807307fe173465581c7126a41848a7812514d9011e03c8419008e507220ccf53203a037c80e8f53061242b480e8419213e1b6c7a985d900f200342288607226a24e427c82451d523f9431e913d09d924e6856901d0832427c36d871b0853) (ReplayFast.packedGroup 6 0x2a40238031001a01e40ad87d30be2011404f917082b7405c80c86c104620f0c238901522660aca054c00d00f200c402380a92362405ca3e815a873f072c0da8e1b1f0a0dee01f942a82b7056c18a83c302b7406436092ed054a0dec0ad82a90ec6406c3cd87bf0a7e358c5f6816f1a4d056e976855d0ec640640bd8c810f46056c2818f5686f715740bd85e729a246148b4860520223d5c26290131a66115c6a4415ba02a1dc40bd8c81083a45a42628ed12022404c01b845702b50a965388aad10062a7a054c0470062405c00690190d8201e4054901506f64c7412e82a5200624a41cf425da63a44cc80d923d04ba0e7e3bd8d2505fa2faa1bdd01720321b0411882dd068b0a941e142dda26648f480d425d8552400a118cf1103670b742588d611006359a054c04701524a3c31a40a98062011c03c85e7001a406431786071f0a180c80b915f03ee3f0410d80a903330a9c0d982a907ce4042054d01720321b0480183c306f6329c20c8e76808f01e438b84710e2e011c03c871b0062405c006823120061c5c30f862b0bce1c6c0bd8045073e386c2908d1d079e02a46d5819884633174118404780f21c5c23880790e2e1c6c0189017001a011c12e842504610ace154901a84bb00348b48231a02206ce15382311da1011e1e1871700f211c403c87170e3600c480b800d008e179c15381b3054e3b440068425202208c62eb803705520a6c80d82b31ff106ce9b48b6e808f1c5c2f3871b2006011c261931d0c6601ec3038e1b033306cc7c24047a0061c5c2f3871b202e406431d86c102f6011c3de85850fae457c62e87ad0f5e07dc8088199098e3f042eb863308e643cc2fb860712623e14488821b0d31011e38b871b202e198c02385e702f6188421291850fda24243b4823120360ab41cc875a84631ddc3df8d2905e233c2023c7170bce05ec3c2871b0c6649b426386050c0e190c7c2885d0366386a018c031091613b412e8315001a01e4018848b09da160c02388a10a0a0a9c1184047808e011404f8345048513b61e1803109160972258c80919b9097604f825c87d32c4458987fb1619013602684ef07d1122e01880790e2e11c604f915e88530dd468e441d855a1e7220cc38722750fc65a28b7d0ffa2dfa1ebcc2f07850e7e9878ecb00ee01ec02e931d0a7e0c5c2639537121d0e46298857f09150dee63082dc866b2b040368b4c80630cd40188079001a1c5c0238309008a240c1c8839d06f60f0c18c80731e2a502c0b28b0e873b4c74947807a86f701141e18c2f23120dec1df439187224c7412187630a7e1e6c15482c4872301cc78a940b02ca54d21bdc3751c2e05946668cc70ff6333a19ac03100f200340228047066a1c6c184817b1b260dec97687630ab253441c0c07700f614fc66d437b8c6a10d42cd8242866b173c219805d00ae01ec98e80eb07210c2634e87d3055a476a16ec20b1a3d00c601882dd061238fc0d88e06861307240d78fa885bb003403c8031008a011c0198d3b0e02292c277871b12ca090a019c0331c0e38ec0d68e2b05520a9c14d82cb852e39146f785db1c4900ce0d781c51f563e947cc80330bae0aa4153829b1f5e3b047c982b389be1efc4ad42a585521f4a121cb7f16ee1fec5be42319db205420ccc4bb01ba5282018c079008a240c00680470462059401882a90fa6066438b82a5168a090c58742a596fe3ad43fe8b7713be27a20ccc079008a003401882a90462240c0bd86070bce32f415383e70b960664183941f04870dd412d41998fa6090c1ce8007200a0b440cc831b263a09ae1358b8110122dea135c7fd10062de2121c7d304860b440cc831b263a084e5a48b470ff62d0a0cacea31d3a399c7538e9302271efc2ed4031808a240c1188165008e09ec018838f0226456c44e826a8227084c0e2905f1f9e466474a4031875a011c5a28045120608c4121817b1d96181c2f380310e3605ec0228ecb22be025c48181650bce181c65e8113032a50340328c5d008e0a94319842f098610741c08133230a47943b482dd0ca61544159874d26910a9602289030c5613bc1358b3d000e2cec44e83d322b6423c74e84ed1fb10a5e72087bf1c8906560ca82a48227181ca0f819f1322044c170841d0a4218ca121c25b2276507a118c047052e0aa42ca87d304861c5c11883bf059508c61ce823116fd0b2e02382430e2e2d1214bc24304f709ec71f81c520b509ee0e481c71c55090e0308607281a36ac89d4231a10e1efc84141998c0e1e640cc42139c2a39042768de882cb365c107820d1d4901e600681d500f2084c809800d02ca405c80c86c10c763c941188f8519b2405478790110072115c3954231801a059401d8c6b0112084c6c980791b423c940bf805b061201cc03b802b221e405429e80e929be040c0e08be3059a400a109c16500f23c941098f8519b2069c80a90030b9e015c1eb421380f205946d08f2506120cb480a81c12005059603c8e1b001a01e46358f2503523e140e19015037e400c1658cd10c0e220c7428165201e0efc0ab839f15a9079e07492f480f30034011809f001a011c0f382131e9a01e47868cd9035a3d2c79d8f0f1e8e090c1eb823084873c3c7a38f4d00ae173c118c71b04623d2203cc00d03ce084c7a78f4d0c7635fc0238c6b06123d2c2fc81c71e760cb47a480791ce2)))) (q (q (ReplayFast.packedGroup 6 0x11d44fb422d80623d340f992710076390411682710b2209aa116ce411e9a0664116826b83523eaa018c1ed006109762c78b0c806300c49768212849301ec03b878d0f32336a106c2710bfe509a0ccc1f304e900c6388855d006218ac98386270c420664106817d2a7609cc137844907fa02a60548fad1ef2088473d420d9b2646120ccc5610aba154c32781f3096100c63888c59033200740be801500ee26a40188032833306640f6c273004506663888d931586084a054c0a9179a086c752415b91c24162054cfe1044e3a02018c03108ae3d1c0d48e3a806338f40d48f488003013400085771c410006054804d000200340188579114e405c0ad90150da209742bc8da118d619340448199013e02740f68e728333405c0ad90152266406c2bc8da10332083412441999e4a405c2e685791b421ae497f855518f205043db90110ac600e424191672026220422b84072669056e300815b0af23684635864d011213b435c8199013e02740f6c1ed02821f3c3db8462833315e46b490130b2614d489c415b8bce0eb2054c04d104a00c402680a90e3e12f426084c30002405400686ad1b42405c2bc824922d24f9c808819920360aa40ad9002849331ac2aa8141065e252a0ccc7750f7e066447c8d50841b31ac1228cd91f0906663ba87bf1a8102a601880a90099056e0da81cb1f0a083470d404d82b62854026800d00023c440cc83e7202d06660ad800d00620004124804d0ec63c4480b85a90c02179c3188471033214ec277879f1a761d04808826b0996404c36b832a84d71ac498d81150549013600680310002056c16e86ab01ba1d8c352869f202a092480b826b084a013480d879d0f3640443df853f00f6386c153840b0e7a3b4216ec0010062056c00682490c56013480885a908e20e4400386f7139a1a7c3128601084a406c4ab82a120f909261a28c6b05ba09147c28249011219342d48a2b0d6e1ae40f68be1013e132c809913919b218a480a43458d5a0b767928c6b202e155441a82dd10d20afc1a283e7a02a1b4415943459ce6027c9f48f85068a1b5c80984cf0866175a1a2c3f1031a2c8a195cb4508ae3aba16ec55510d215542d486ab141203741f5415b80020034018832b02b6172c1a2815b0b96405c1f382dd2029056e2e58c6b02b613122ebc1a91c35131626285ca8ba7031c41d432b80621ab400680310002174c26290170bae4054788832b20361dd43df8b80865717c419545d7800200c400685d3098a405c1e1819988e2179c0cc45d3801a172e78882128b5305ec0bf8c6a8aab31ac3268eb080033c44000448b891606940d88f4a89173c340de8fa8800300340ea800083cb457c8b883150e9e1e72034cb470ff22d22000c06911560002061c9d1168900ce7d384571f4900060068031006601a43b181e518d605ec2aa86b90d6e1acc06e84cb084a122c061837517c2179c3cd853b00f644e400081c9212d122e24582b283cb0034018803300d2155412486b90996122c0f282b28aab28541a98c7104ca0aca1f8cc71198d0ace5bb8eb5168901a60198031001a15541f382b3048615e4022817b29660fc494788a1073a0efc4ac85010a06141c3f4837106ea283c26484890906158c10480691322443a1f8c3e705660fc22aacc6b0c9a15542d483f118d61b6437082b3213213b48058245050116a62bc83bf0f4e0dd475845558aaa0f0c12186d90dc20acc6e48f4d213204d42bac1bb1c8115561a981b30417202c10545318ff2348a276c57918d61934300911b1d62050427687eb12b2165c28092a489db1edc3a992dd25711316635864d23a23ac2258c08902fe07b4a9e911489171b64370909887cf179c49b43ada51e18b2159c6d90dbe4282019c00d03aa00ca026c5f300990a3e09d8cb884d71d8c66f82a9124d01e65e28bd310062f5a019c079142a00c435580dd00f21a9434f800d075a545438f86250c564b3c135817b084a1e14978828f141e01ec019426b8c56189434f86ad18d63c640bf80891ce609ac50487b70136053c15987930f224c3465c43ad8d560374352869f091605ec25886ad09160f9c0bd86f70d5603743b186a50d3e1a441c8842513be1e6c354853f051e0eb49f48209196632c46578cb508222eaa245c6ab01ba1a9434f8c6b02fe122c258ce5719bd122e37b88251c5110960bd8e56883b4a7479743e783ee39ca1cfd29d02cd09ee1fb916c80f300c40068079013e1ab473986ab04f623fc1e183bf06ee0bb405f820907d109ee9b6821280f300340118079006209ec0c3832b8d5603740bd839f07850ace35580dd0d4a1a7c8f2832b0f0909ee006803100f21ab4023931d0af24a1403d82b30d5603740bd800d04f60aa414d8957030e008a1cfc29b0552255a135c6ab01ba1a94356839e842709ac109439f9dae46143c284d9065e265a184d14f13a9083630491348413083474082091cf508361068d90856718042f3863280f300c40068c6b0c9a01e43568e7323a251620adc249077d01e603c857918d6022432686ad0d5639cca2c864b0f6e050453e859681531bdc4ac40798d5a011e2248263042500c6054815b0aea003403c8031008e4a2418490f7202e4064360825d191d056e05480470062003403c815b28fa405c80c86c108e20acc154901b0f7e2dfa159d0150ec6400c162839e82b7) (ReplayFast.packedGroup 6 0x41fc81e865b0652297a124ceaf14c908be109800c844b00040068d93044a08c431486231c2208b65558a9d100629ba112c22521361b0484c42258d961b5c85440df81be07cc044822f0fe243e478140278002009c11286b922723a32112c001001a013458582250461009e000800d009a316431a8225047e1ae489c8f491f4e42647ed908b1d3e00e40134225840e4bb468e855d0476125489c8fa7213642647ed8e9f0d8217f431f88392331088e000827f0099087618a8078842f0a649a44079854a01e482d81a71e9507567258cb8800300340ea800083db008c00641e992922ad2018c06127810006000800d03da00c20cec1e9211a103471d4195833a06520f4c407081238fa0dacd9b1f3100c60da800103fa00c43568274836b003400081ed001a00040da803083cb3a840d58e70836b06d435693e90a723c4437c81130616084a0e5d0971e92070c71e41b59e2206d437c815d04261d8c66f879b0a7e01ea0dac6ff139a1aac3568f110df2072caa580df042606d47a4817504b906d613a80970076079497481e911de06d4aa341e9961a163c745909683cb01cc65c801d0839072e37c815c836b01e40d587950f16065c7d58d830066145420d8c78833b067473d82171d010676111821d1ef1065674d8fa304323f5a0bacf1b1e1a0864738407980f20a92018cf110061044e0898f4b1bee072c79d4113822606fc0e08e3e8227416c0e18e2a818f428c7ee82211d4101fe3e9869d23cd01e60da81ab1e7500de0ce819b0b56003c8b84031806205ec00081fd008a54f451c80a1221e0084042803704e245c420a85ab0b5e067c7dc85ff053201e403980eb062601f203cc00103fa01140f291d5000207f48a4916f001a45840f482a726fa1de482d80791f3100de0188045000207f4050808500fe008451c953d24e200040fe82750002458400681fd008a05ec35e8207033204cc20c919522de45248b88cb90b5e03ac9788299032a438c01b90a10226423201bc7750c2642bc8498faf1fc6410c8558eed078e05d4029863d018e00dc420869683d30cac16581e9036e4284089d0a51dd2044c81f41e99f563ebc76081131f2505760ae8b7280630034000803104de008a0ccc419046a351c0d0415d868a06ac0db8df680630034018802280fb05449358d0e80f306dc715404f8aa2157c4ae80a080630664006800100621c541398079215242847a68fdf00fa070c72080d7009e06ac7d5407d8892070c1108e4101ae3a8a03cc09b0002066400680310e2a1af403c877100fa013c9768d1d0ec605740f4853b124e107c0cb8b9e83d3131c03b805d1a2d05760548df3068a18ec0f485cd0d2e250449f892f122a0c1430e822d07fe0a5c94d832b081638548cc8de8809f025c04d8273009e42d49229350809f3b2c9768d1d06ae08942b084c7009e14ec0ae838c809f14ec0be839f253a0574027819d033610f42d5876504f505763b382d10f45051670a8e43044237a203ec097013609cc01887150d7a035c54a8d1d0ec609240ae8145065e12ec29d807d27810cbe3b884c708e6121c19783e51be60d14195863b03d2173434a8941125e18742058e150436381a0a2c771132237cc1a2863b03d2173434b8941127e24bc48a861d045a19841ff84c7028a121c195832f13fe0f4c4018cb4868b3d2c71f81a91f510a5e3df82971ea2070c852432f89aa327a195d08d1c7606dc7d2421f8656087c7d682171fc10cae7eb908504363e8a03cc097013600041398199001a00c438a84490cc601e40548225098e0cac54a819d0336341c2d585b70eda01941fb853d0eb653c418d8a12865705f454a804b0ede258c446853d19710896106817d152a0894484876f12c6345c281888c844b013c0ce876d0c85083654a913b0fe614146834079800209cc0068a950cc6112404b809b033200c438a820d044a057403c81450976105c21183fd017e33bc28a813b17821da414c832b0aa2113c0a885ad0f4a27c48b6432b8a2a26c48f285ef2202053c15a4145a59e131c1f28a270b6615fc65c81450276039c0a84079801a0004018871501ae01e42a8855d0abe121404887ed2762131a06bd4d90976552a03cc00104e600340cc80310e2a025c04d8449044a083403c87cb066101e6000800d00621c5404b8273049237cc0f4819901361124112815d041a2a5435e813b178201e40a785630fce035c25d93c100fa14f418d82a504363c6c0d48e14854b3ea478681c11f31035e09d84c7090e440407a80eb0a8101e60068bc1027618ec77281510aa61fb4282850f260210f418d84c712ea11cc03c8695128224fc8a2885b122a08b432e94bb107a031406b8eb6849349440258c04844b44ec928822529b212ec27d42259be6092410fc225043e3de2124d0811f4606dc71c422d8c76197c39685d91e95083654a814121f224eca78815d08c202fc282850f090a440465c814f2601066600081f3041a07cc0448199045e465478187f0806300c48548f4d045a0924139827114723fa47d581a9034e390482e803b062601ca124cfdf1b9209241378a39054a3eac19581a9034e390482e803b00ee108421a819711ae1452195cc3505bb06a472042a5a2265032124c2750e2242646e4809b054a3eac10d84490c5606a40d38e4104924172152d1970c0e44d47518e4100a2)) (q (ReplayFast.packedGroup 6 0x8b61058001008e08b4045876329e235ba116cecb02fe318418587690eda19b4116420b8002082c0008047011223f48ca8544845b35bc323868b0bd2467a111c01926bd087e18a8e6a84371614546420b83f6011a104c08b18c21db43b485ed02f619bc1858161822a058453841f184ba090a0f3c491147e0fe499e4047808e06ce2cf800082b72c0c58688031625051e68e91630115037e36e86cb214502ee5a28b7d10122dda045c20b036501e69378c60808f01e410e803b061a022c023800107ae02ec0a380df02ea08ac6c181a51afd037e186821d0b760d8c80580df0c0a0cbc53f8d771b42372c24b83dc828f011c03c83c28177502c2e780ba81bf0d8c31a84351ab501e60458001040201e42f080df22ba16d42e085bf1c221e1a06fc0010116080413c8bc3008d01e60ae81f100f102a604c81e6811702a4186821d008e08b402380a9043a0c340008703017600ec1eb808b2312385a045c001008e022c054821d061a1c0c05d820907d102ee01d825904ae0dcca05808529b23c5405d842104a615442af833b078502a600080470e0a1c2c138827302ba01e474683b1043e163c519803b1b261e143f986750a0a143c51c888b00ed022e33c86670cf619cc054821d061a54eca9e8a39007616148878077270e1884a50808b249e46f2054c70500f20ec40a340478152011c0ad80850002087418685e10076086c2e78d9329b23c5421a822301be29fc01581031ab638441b14223861a4bbc459415b841209640ad421b80ae502c104815a82eb0c3410e8da11f0a3c941158222808f0004054830d0e06364c2f08281072205d410d8263008e267c290421b9f0a3f0410d901882eb112430f81750a410e4600080a9061a1c0c6c9821d0cf2199c33d803b2a7628e403b94a10ed23182140c0a900020c343818281065f404c6fd8fa6861b122c7c28cd920290a06054821d04b20004a6c830d09361c743158212843b08741408f84861b19ec01140a9800202a40f2430b8d0238d20f2c20104e902a619780a904de00043828c3502b902a6054830b03ca056e6538c7d25de056a0f2c0010e161c141868e8d072211d40f2439180021c143858e8d0b1e28cc66189fb092a380c224430b86160cba1a2c80116f50cbe13f800086571ffc5a4427f840209fa185c0010e0a0c2c0f2c1e51cf50c2e00087050e16057401d8e8d061a11d4137858f136a0c2c5b3430d9f5a428c0d58f4e861737949aa802101410b7669e8d3f0ff634e2165c25b04190aee92893e902c909163038946809b01342ff8fb912790136122804c82cb0594719428985123c9470d81c320290a966688ecb0c0e05f48c2878512120904a0f42978ede322a112c2250d0909ee2c781ca84931ab422442318f564ea202cc05912dd08beaad8c2f1ab508261048a28845b18ac685807a844b1e243c8822484571e343cc8c2f044b23541c04223834e0694801421d8502175c79241ed85760ca466941b58352391a06fc0df04590656977823d243905d62e285c1146e28bc4018a3282b731c46508cb6809b18249fd804d033d00ce019827c80cf181c64b40659f7242d2026c019057e0ce2013cbed17ca1fec5f54001809a009c04f800104f20134033824900ca0c546fe4067849210a4032c027013e088a027c3071905009e026802703fa07b2013c001009e009c032804f009a019c000815b004e09e404b81951196155c2ae8fb913f1019630480670996133c1f9815b27d2067c032801f02fa0dc43b7932711361fbc211842f0aa615841de91e70be9013e02680670002132c26783f302b6009c1368239046e232c881804e80cf0004026800d004e056c14b81750c1213e49f4819f06e21dbc03387ef0aba192451d41759b260134006802702b60a5c0be8001009a09e404b809b02ea4d4402d90b500ee14f4074830d12c604ba0bac17500990656928836f180905d67dc820d283e0ec4089415b8002013413e800d00020894013804d006708e411a8d1c804f00040268027049208bc019815b099e10cc1158e2682b7003418a815b0dae3d347d581a720b900ce11780270492000401984cf08660872019c22f004e013415281f30136025c13d800100662c3c1188194806707cc04b83b104563c3c587803306ee1182019c1b502ea069c7d5803316bd08be013822f04910a9613d800104f2013214bc26d004508be18a822e84f70134013826d03d90926000800d1e22092412ec25d100a1fe45bd425da4422de2124c0011e22090c006423180ae01cc94a846084570ec403c402780020134013827c844b08c4788820b8416089469088011ac90896403853081bf037c400880b1549037e53587ff14ed009e0138001009a133c26583f3044a0924026800104fe026c04b800d01be3c4435c866308322a540ae80790862065c213831b246201bc19981250eda1da411585f5056a06048f29185089508ae3ad829f0b6600ac88780ce844b000426784cb07e60134115822504931ae468e92ed0476345a117c22f18e63e62117c22f035226cc79d422f9bee069c71542258002003411886b9044a1b047a682dd1f5508967d68f4f0352390a013c00d0002009c78882b3044a42643689096844b1b5c36e90a0804f0134006800101be009c78883ed044a08f435c80dd045e18a443f8181045a0924a6290991fb6) (q (ReplayFast.packedGroup 6 0x134409c851b07de23742a6887108ee54a213fcacb02de2d2200ac763062e205449380150a7e09e6075930c802b005400b92f084ef099413ac4a70d2616f208fc11f10ce161a0c7c75f05f2063c1644271800e1cc474c425d95961fe4564425387161ae405b8a06849b1ae420c42498ffa0152122c7f900a908d61618b18844b0e2c1438e490b2d088e17b8b16843f11141f7849d120e239c22c420b82d22b62104c445093a32420ffc0c70ffa01f20fac7a903650796399856f217e0b949e141cb8ade001a00ec0f5000d003e007801f1801003e6008223001e007402b841c8367128404541a1a53a437a0cfc06d10c904fe09f8b4683333d6c9db41958b1237d20bad3b3088105963af927682b71ccc003414d800e044e0899136828f3b34564414586922e92099c13302422e3a099c169158d04860b48ae08227518c233868e81bf1bbc6c940cd82d22b92063cae502d22b2a045c56f20dd01f6564806582d22b8a026cb5500da2b22023cc31156101061698ada806712b459e400d801a000602380410066000411b81e5008e00cc020823709f23ee49284041808e00cc03084f900fa01347f4804100ca0334063808a819b035c38e40c786aa05f453f803b018e04241129244818f0d540be8a7f281e05d42bd407d808e00cc030804d1fd206cc1444065808e00cc02684f903290136023803309f210640238033049a05f4a0785ab0b7231a2020c3c30b2a0efa01bd193199500ce023800100fa00cc02d803700ca14e448b9135216a3fa4306804d04fa09d438581f50082112410580c7041a07041688ec88083491403d804100e5019601b803300fa011c89a90b50c12183402680650892059454a94fd01b2124c1674065808e00cc03e805b1fd20a0485a404d808e00cc03e91350c12019201bc047006601f409091348067000403e80df019a0134023919d1bae00cc10680370425013603e80df00660334023821307d201340b240cd808e00040668133006601f406f835712861c14089827502b607fc0a2820b0386031a089c001041a1c1401bc2731f720ec401b81128267033403e821e819b00cc765804702fa0004066852104f103360198ecb008e0004976825d04f100ce03e8001006603343798dd6819b22a413c403380fa011c304819f003e4fa4000817d019a1bcc553813300650336023807d27d200040a386ed248a033446d8cb8828f01f40238609033e007c9f480010c82037c0be86bb048604ce13b873a81bf011c0be800101be27ec00080df0cf619e403e80470b3e28e47f4828881bf01f40008dd70002037c023824504f1037e03e80470002037c33c867b1472067c090c6090329037e03e8047000205f490e819519161eac32086090d760bb416c819f1cd61cbc00f8a3c80fb011c03e82391d9608d40be80010402037c0cc93e30cea28e206fc07d01be011c11c8235028d037e023807d04723b2c0be80df00b6066206fc07d04e2011c11c81cb0002167c090846d08d210ec06f412180fa072c000859f04e2044c1368047060e1cfc51c81a080fb072c1038047000209fc28e859f05120a9402d803b24fa541429e814d0116092409991130e3a2f8c1968d450242158403e414d839600042cf804702fa09fc28e8289052e011c00082530bda506c337814d04110ace16a82d6854b2a046d042978d5a3b2c03c427f808e072c13f829700b62a5420c876324fa05d4162429780b6504c140d24524f909fe00081cb04f3167c14441cb808e05f400081cb0dda3b2c13f82790396011c0be80010dda3b2c290427f8002072c37687050bc2011c1528375059509ee26e8b7683970004023860706c617840be81cb1d96384213cc0790425072e2f08641029906765aa8a4916c1037e0e5827b01be067469c4277861e39aa12ec17d0c0e1784a68863084a7011c3d58d4504a62a5420c92ef18c222cc282828900b62f8a129c7ab008e0004320824f029a1fbc9ad876f282a0a22105cf4f1ce2088478d4195852e31820bac05b0a7e1d1a0a6c60902fa1ae40a6408f8a06143c79e4047808e000404786ed0de6082a066c30f2a49023e000808f019a09fc10540cd808e03341298000819b023c000859f019a22cc13f830c819b00042cf808f032a0c34000808f032a03342cf821d065e00ec0ba858f06a503362cf8469019a08720cac201032a09da129c64110c2027c2e842438566090c75a834484870cac5a1422d9a6634e46a4849d1aa502ee05d822d100a530a116cb43100e2de2047c08f045a087e6eb8000811f011c000821f048606cc129846d07860c6410e927d0076023c00e84d70455094e454830c8487090c02380011152082a121c0470002094c18687630c8221841218e5a84a719042f6868714b21d8c2b982438a76208a10fc001008e087c105860106c5087e000846904860004023864114b2087c34342438ec608b400080470c82178430086bb09121c2487f842f10461a1a116c001008e19045e183750d721adc116851d04da1744344824303e20004a30896d00f60572121cbc30002147413684690d1908b6320817b0bda2f82105c1b30619058669589fc808314ec0208436811f01ec93e853b00ba10da023c001008e023c2ff8d6e811f0004023864702fe082c0a3822d011e091c47e88e50f6e53c497687690eda022c185868102c1) (ReplayFast.packedGroup 6 0x148c55a8abf156e541c45788ad08aa257c00392590afe03d4398916485832dac5aa819f8412001a076c0ed26ca0da208fc08300220c4c08f8b370fee4fcc2bc954f039a23fc9f3859909362cac5978b2d02eb2804003411f862600449f8881d27e615e4aa781cd11fe4f9c2cc849b166e047c60f8c21183a2804611411f80aa2cb2041c315010503e62b58525023d020e041939b01f22e04041813b06de00440ba87f7052e067c3e087c306ee478c4f1939704da4ecc5fa87b31c6e479c14c8201058105d607c8b7d0106026c189952101f205d41bb809f00220efca84826d1e2a2cdc86f85130a22141ca8493b306de478c3f987b31c6e4e9414c843f033a3fd20bac083013603e41b7801107660edc59b89c1138a2c940ba8b1117ea0b5207cc083273603e20cfc7f7279103e61ad80830276027c17795210626026c16487f706ee478c8c49399272e278c1df87b50f6603e42888513021e05448f3854904da07f410087f32782034435a93a5087e18d497e85f507e22fb46ae8d4f033e0b721f8c805154a0452164c35b013e0e3c1648083013e0d6c30b952106de0bbc1d8cb27000e2dec5b1875f0ace12b49f7435b81064e6c041809f071e0d6c1d687f70ff62a7454f8eac875b27745af435b8106027c00895210396026c3fc835b0f521fe404f81cb05de001c399926912c2223c3e3865b135626a404b8d7886b7185c1b782ef162a2ccc596833b895a3662197c4cd156e0fa45624083860e020a164c9dd1a9d0b1e62b80551a9905664ee8d028107020c7db815906264df20acc0831f6e05645688313075a05660418fb702b22b7c0ac8b7b16ee027c141c24516b905660ac816b045b2b842958805045a247404f8190845b20142958913248506469ef8ad882b30c4c1c7809f02b22fa45f287f903c50566266852302030fa4565408381062df4189808307622de404f800702b2346c026863525fa2d845aa832f1a19034e3fc8b26810704045bf809f06260ec404180d30fee185c5bd85790b2e1664947839d2ab24bf49bf8c9d16ad040604f800701061fe418983b101a61fdc3998b770af21664947849b16be2d4c06ac61b00da08b2069cacb0ff22b1a041c01105de020c59180d31832303460987a90c2e1ccc2b784f712c2027c44790d31821034e04183b100aa027c58d408387620c4c1f8808301a61d7c04f80d518ae314462d8c4909c6056461f40d585de03546268c53188a1ccc9568159187503560e580070f521d7c1778733217e258444787c70cb62b62069c0830ebe0bbc5c68b9117161ee404f881f251e2e22041c3f105de0fdc04f8055000e2d8c268835b01fe04e42c5875f0f524dc4399856f0f7242fc06980d5078e257c4b080c1115a242c4478b5f134e54a408082c9058e1f1c19d808303220a0c32b43f7813e011a1f8c01115a6004402a809f16590ec618983b107db16349be43b186260bbc2c681f12a260ec41f3c36315950ec61d88ae115ba0f5e3af87331176027c56c43b182d6001c1b5c56b0ebe1634399860f013e13321b4c9d7221d0d9e052886e866f0a5c85342e585ca30541ae8ca885cb0d6c62740b5905215dc18a8307062600145e18c8b28a60ec494682a90169066e5898b272a0e2e02008d34d002102ce1728b0c802311ac059801113720cf2059c19b01650c6628f84e481670dac18a830701650b961328b7683c72f9c5c6805517a502ce0f185830aa6004442c82e501660efa172c7f7103a0f9c56f8055053a33041728d48853b33b4673831900a9078e39b88ec802300440cdc36703b64f4419b829d11d900460f1836906de066c008433d813646a4288850d0a0e46ac1b4912b012e2dd2008d1a906d24edc89594910f6e21a499788c707ae004414d809b253a0d545ef892283c70c1c19e81e306c705ac572433d83c607ee1898aca83c70c540fd80b3876205043db833d03c602ca0fdc36303f60fae0b58ad083f70d8c08b937d05de528c04f814106d61edc9978859077e0cf414f881d000e1fec39981fa86c70d8c1898ab686c70d8c04f8273071e0c4c26694a308024df41f4c56b0ff616741f4436386260dac3db8859013e2adc1b5831306c50fa6921839f93ba2f521b1c38f15922ad45588abf0ff60e7c9f689dc83f714643af90bf12be25a4456892103f60d8c58793df160d0d8e0c695071f7e2b6432d8ae08023009400c801100420d8a1f3cd6118aa33b41728cc887af0edc4f942e586be0634172839e86330c6467543adaa1e2c821cfc35f031a54c21c8cad100aa2c6a1b9c1090ede22341754363a25612021a9c01b17b90d265718ad115ca0be485f434595c62014570433b8e6a196218ccb230ffe2014678412b86b23a3a077c0ef02560c6400d94bb2836085e2d7821682eb0dcc0ba432f8c2e368a195c265031a0be47c14319825e14f403b8013007e52ea187c1810b6605ec2e2875b05610c364a78b3e85ff0e0c0cc42ed8b5a061c33b945885cb0edc7da42d786ee522215dc93d05750b5613283592431066623f8199127508b62b68886831f0bfc6074079901e01e2080c101031d059617d816482c305841164031846e00c2167c5c70d450b2e4768d5e858b1b146c5408d811a1252055c0b701ba02aa152c7ff1c11066e928819b021e4842000c00120390a5e3fb8000850f12a459d428181fe))))) (q (q (q (ReplayFast.packedGroup 6 0xee404f86bd0ee20dbc0f184cd0a463cd448f894d0bd6196c55f4027800a009c6368047164620bc06580d31649032e0138047105e2c94013800518da011c59180cb000a31b4417881f251e0c0c30b92e28197009c0238087156d011e013939b000a009c02380cb0fee4c7494783c3077a09b41a58acb16ae2c4c0f5811e8197011c013882f1702011c013858d15ca015404f8b62808f00140138c6d105e1634065809f01aa011c0028c6d105e16340e5881f1d564a3c1a580ed039a07ec08f8b4b16aa09145a940ed85ee18d4002810f20e22d5430b8b5281ab021c013404781aa011a065c00503d6009a026c0ed116d009e0658b21004e032c002881928ae2b7c07f8869000a2064a2b819f03360134586810116a2047e17b806d031a01ec7168e05127a283c9288c7e82032c344da89b9103214ec4f78a19017e2d9c17b818d014a39e207fc8691032013456240cb8196009c40c800528ae2b444348819009a543a065c02710d2001440c9457009a0f9c01380cb01fe1ffc40c800528ae05ac7738ae081ff009c065886910320134277800528ae067c00380ff159e040456b810f800a0bdc0368dd88203262c4c388190ec627b449389ef0c222b8413b8ada81ff05ac065c8691032013406587ff000a3b9c56340cb8ad621a440c804d000a515c0cf8ab51dce0f0c5638261031a032c55e948b0cb6047a065c981130a2ac440c853b13de286405f88b11cf90136002853f01d60f0c0fe82c4804f009ca908163004e5484026815903e101360268adf04e2013606583eb0196013455b40cb819605ac0ac822c8197148c026838f02b2027c9f28100804f001406587f728ae058c0138b7b0196009c3fc815916ed009e065804d0ff60d8c40287f7000a513c01340cb81fe0134002810f154633b45f3816306ee462419e80cb0a0e14346848cc91a0e04aa087c0ff000a0c3c0268273013e0ddc0ba91890136032ca8493b30a0e1434288810f1a0e01cc78493dd099610fc31a81611dc23e7483581b71c5d09ce07f8adf04e3015404f8b5c82c701349be40ff800a0c3c0268401071e03fc04f813b06ee05d48c493b302c6026c06583b90a0e143402f82611a0e01cc1388273000a2c944e28b11067a04ac59b42738276058c04d93b3013e2ef44f084cd1762063419e93dd166e0d642658fb284e30a041388303000e0eb4399914312c225a488489210d924f7c08c8b0724f62c6a138c4cd073e0fa430b89cf17522edc13a93dd176903fe026937d009a0f9c0ac80ff02d60fac0038ae105f60f5a0acc00511e503fe026840101fe2e145c58273009a100407f8b85171600141e1881d04e103fea87800701fe0564139c27304e30be41b54159a7e600141e1881d158e09c408fc09f157d03fe1c7809f023e0cba059c57f28be1dfa026d1d5141a03ac00294ff0196356470b815928e60f0c3f28ecb1422001407591d529fe05641e1881d0fee032c6ac809f01fe01345bc829d216a02cc16382f905910a7614e8c1485933e0c8048e970cb63a420acc00503fa0b14a5d853d06a5013600280cb23aa3564a7f809f1ef60e3ca3983c306961fdc40e87e5216a05645928b37009a2e0207fc20320e50136008800716c22df457184d10a324f7c09c80ff123222f4026415982b20a065938b7f0c2e0be41d8415982b20a04591800715a209c458d42c18cb620849ef42818ebe001c1d6873305020cac58342718a4609c20acc159000e2c5459687330ebe0a0617c88ba84e34f7c22a891a84bb21ac0f741fb95c21fe457141cd961e1fe4588412b85ee04aa0e5c005103e2e8a0cfc00510322e8a0cdc2e5184a0b94656835f19ad05d6002827305ad047e0028bae81ab097456340cb800a0dd406540b585d63aec29e8f951b120dca026cb6116fa39bc5884005809a5534002407f8ad2183a008c567000d00160268585000a209c33d807e800b013446c804d016a0134903801116420044026933b023e16144098bc30e8a0ed4002834b0b020352008c04d240e0c4ca898313009a4cec3ab811f0b0a204c5e1920719160a7c04b8011076a19bc0f787310b020bbc00383ed02ea0d143a58ace82eb53d43af856727fe05ac266411f809a0c4c00880b527e503563408b7715be26e44da8b5d161a04e407f830b10e64c6c5b3408391c62b7a026c08304e64f2c18a804d15ca020c139881d077e0dd4833804d0022066c5938b39116a1694a94892d25862dec0b581fa809b047c041827306260c1c04f804d01aa2b8c5648b6126f615e4aa781cd1f6e0b0206ac7f70ff6035456c8adf0af2553c0e685991f6e2b6c56b849b02e903563fb83bf06ea0d2c3fd87f70f52067c13885792a9e07342cc8fb70936072c003873301aa2c6c58c82091639035626880fb0ebe0a0406a858b169a0d9c58242818272162c5ac854b16960fbc140890c84e31fec14b8b0d16421f04a8388b5115a16944af95291e3a028c0528b511cea2d9a0cfcac5157e15e4aa781cd1f6e2b040cf8abc809b020c139809f060e0c4c08f801105de20741df837505da09c45718ac9162205ac5bc85792a9e07341ce8b6b017e01340528dec84e320741df837506960b245688ab1159e1d7c0c68165115a257c97b90e7069209c456b42c9903a0efc1ba82c9072201543af8b0716ba485c2bc954f116a152c64642c982d6) (ReplayFast.packedGroup 6 0x16c405c802902b2037208ac5b108a2040405c802901ba04bc08a815997be2242097c5b1014216fc34380b90b8600a43ad812b800a285ca344115805229d45348a63144a29c2080c0b901df4b0c06e40b9814200a406e83cf009e198c4dc809f017229e453a8a6914ce1ccc1e08a63129e028402780b914f200a453a8a690e66027c53386630b8616c43ad85bf0d0e20cc8d28a70817303bc4c88101017203bc4c880290142013c06e8833022a2aa416982531405047e014815b1521045605c809f0b6202842df86870b8600a43ad8bdf138a26ac00386170cb61ccc868410193720b3c64440ef8142272c04f89ab022a040406e83cf023e2e640ad80290142013c33189b901de148c6c9849b0b0e2474489891b111e25f483d812b078229541488a46825729441488a42823f045435580dc822b047c2df81150d2200a402780a1106616c404f86871372040429180ef0cc6170c3ad80dd07960b4c0958a9701822a3c50190c921ae115c2c390cf123612244478bf712aa296a095c52304ce26ac46282a4823f045434889b90202148c04f80290142013c3318aad15264f7c256891f129a1ba208ac0a1139600a4050804f0cc626e40778101106616c404f85bf0d0e170c3ad8007040e3b2c53085231b26126c2c3891b111e1ccc4aa90d7022a387452941158cb626fa080c029138903be05085670ad62a6a04fc09f00450306050802912d62aa205cc9cb0143464c05080c10171028605080dd01de1ae408d40ef81ba2044961806f0aee1eac3eb85bf0b62464c023868b015a005c00f931d00ea16e4014862d040608047998e23038640c2023c0dd0b86171c1e685b11cfe44847098046818321dcaa68bc3102600142df85b11e221a2c23483ba815b15dc97f40a190ee0282012c017004a0302050c0ad014226fa06dcc1b01b902862dc85c70b8616c42df811501ba1fdc0508c1b00522a444038a668143037400b8025000a256425a80a0815b005c0128451137e02b44d180c1800a0282056c029100e2712014c8ab015a00a430c89a2815b20bc0148093062a2e82049cf6d131500a606e80ad012614fc33880dd0ec200a405cc0b9134502b606e8017015a364c06084b90a7e0c5c13c40c1804a005c05080051346024c01480b9991226e2055c3a9052d00a600b80290b8e02ac97440ad81261ae406e409381ba0f341e7801f004a31d405c84990e9201bc1dd831728aa03ac0438023013e133c04987e51409024e002874904fa1d8c2dc801f0346024c69b92b903ee0adc3c784ea812716e400f81a3132216fc01281ef01b63f0c7c382191d0d01be51a804f800a008e080804f004601bc049813b11be001c2b3812b06de03bc57d898d131e2ba4aa683771d5a1d7c17d8afd0332207485f873315d62be44af860f095e129c45d80c1015903be559806f81d6057c57694ff025e47541898a0d29b603bc037803b02b214f408f80a1058a008410b917082bf013c0b68afb159a04ec9e991f108de237c57e8ae915d64ff4003873317e503be07594ff23aa0c4ca6d803b02b203bc03b411f8b064bd40a885c329564d22080c04f023e3b140808aed02da2b3208fc04f02be047c576415f862a2e8404941598b0a03ac1da881323aa0c4c8e9891700760b2a0a2c7ab101a145a097c0f50afe14cc1998313141a4c2c1e5812f2a32237a095caed009e047e0b78ab281ff14642b382c0815b26344c78af115e62bbc87f80a32a5202b4566409393ca013e57b804f15da024c40b80ff010e0dfc0a288d306fe0b4c56640ff810e15e417f813b23e2054442280d115f60dfc01180ff0d92139c43e8c5f021f25dc4aa4093809e2bb457b857906fe008c08782ff027622844ac8e49044a0544280850715ce024c021815f2592021423184b5017a1fa49fe80610c15043e087804f15da2bdc1bf8023023e04ac5fe80ff060205645f7875f09ce128c068925f17e105661bf80ff00460afc5f883410f5206cc30d8324825722ac57b411f821e013c6f8410f809e2bb457b810f010e15e41bf88a70289043e043857906fe0bfc1618b9517264f9c4538007174a211476d404f95ee021c5598af7103e013c417810f0606104a087caf7105e2bec57b881f009e2ba457b837f1f6e001c399881f114214142bc802321ce139c4af80d1115a05442b087ef06960dd40b2818d15cd03be08380ee820321a418a80eb23aa14fc42b941b058903fe003832507fe044a076c68f08ce510206ac41b08561452069c16d130d032e03b83a280db1ecc9c040278a6e2d440c48b76800b009c00288130786161410083b4808f531c5308e0c804f00140138f67008e009c002837100d9011e023802706de536c9be40b5aa5e3982036c8190779011e0238005004e1fdc6414047808e009c002836f06ca536ca7b4047804e0dbc04f8047058e1af400287710c2e01b426785370c6a41ac18194db159501b60138371000a0dbc04f8047058e31dc05a83e6808f1af404f80cb099e1dc400286170c6a034c03d8047060641ac718806d1489034ea6d80268197027c013800518ee0dbc3b7837105c602d402380d3019614bc04b92d107a9034e002802706e231dc05a804705c61dbc04f836f0136025c065857f073205441e58fd2819714ac0038733228625a449080cb05062b7a065c16b0321011e0138371000a)) (q (ReplayFast.packedGroup 6 0x37046d687c5039e07dc1b641cf809e156c2ac81cf06460cfc67c834704c620fc45c417996820ab42ac854f0b3e1f62024c1fd16820a84153850b0a1a012417382e902f20db40fc82411b4e36f40e381c51bbe40846b8417996820a9c1508049057207f402782ad02f6156c2ac81cf067e0af40ee8db91b8236f46d6872306460b540bc84d722f236fc44a81d2857b167c6d341dd96820a8402481dd0b3e37220f6c1c71b8d077615c81dd0b3e36d20eec3a10646002c8ba404983fa061c0278b4105420ab4153817b0ab6156426a804906da0cfc2cf8dc91bc6369c6de8db507420c8c0f681c719ea33e46698dd51bbe188c15e8cbd141e0a0a024c1fd030e2d04153804903f2369c6de81dd035a36120eec4d909b6142428081dd283e42d421e42d59b82135428585010f420e9467a42cf804a00aa165c29721650b267dd8006858f24b457242c38936028487d80268477056400f41e784763f320f1c8850ee6079a047ceb30aba205435588430922023c0f140ff8ffe03fa152cf19008d09ee01c92a0846b05f413d41458afa051210fc1810e52036a0f3c589043d078e0f381e283070f4c47388fb17fe1aba052cb6b15c6029458840a390364f9c00382c90af2007c913804f054a034494380a3157a0c041638b570ffa139c11a40a3859213d402782a501460b0c0c18b62858715e49138abf0602007c06887fd09ce0b0c58d40a3859215e42cb85071e5e028c9439227001e13d400f804327ce0f949ba804f054a0344a4b83d311f623c475e82c716da1ff419a8e52859313d4943857910564dd49f385790b2e141c79780a3000e007c0688b5516c223dc5b542c789ea060a152c4f5054a060c5a442a58af220ac5a39287167604ec15282c191be001a152c4f5167a3b3c9618b3e853b034400f42879de22aea142c31b06f23932141cd851b0e1f146c142798ab2155c13c87211b8d0a0687d83531bc9075e07880e50055002e8ad85d5050a05e400585a703ad09ee0428061005509e66ef856284ef178c6c74275800e2cec1e98b3c84e7013c65c40f381e6096a01ec03d00e509c60b78abc84df0a1c5a1403384b200cc0604259968612b45a2403384b203dc25980331a2903de07b8b4484b32ddc68984b301ef2d0c2538b3e81e70b4412c406381e6135407b81cb00c60732136cbdb000d08c614b8dce83c320444fa40b983c2026c05c40e7803e044479780e701e6021489180630055008e11880228347068c0114261a752008a0b2c165004507760ee802284a719bc01141f783ee008a0fec1fd0045080610080228137026c01141f983f2008a0f9c1f30045077e0ef8022845b19ac011422584de008a10cc6810045085e33b8022830f061c01141db83b6008a0f0c1e1004508160c0817b01d60c5c157420382b24eb20fdc087106502a604e80a883d308840f440d981b2072a0a7c297215901360a78ce8800b001402640af800a02ba0f8c00527b907ae002836083cf00140f34079800a01e2054c0050151078e00293e2839b00145ba41cb800a10720dbc0051c21068e002830a8343001494e419f800a2c7a0cdc005141506660028eac828700140a14191800a0f7a0c4c00521d505d6002906c82cb001483b4163800a26720b0c00520a1057e002882c82b3001470740f7800a03da0a4c005294904be00291b48257001498d411f800a4bc208ac005252104060028e5681d3001407440ef800a479206fc005221d0376002911681b700142e4402b800a00aa02fc0050a1a017c0a4912d005503063838b42817300140d040b791d2223c2a387cc814309eca6280a1094e2d72050d4c516b1025e33d802281272d94011406f8f6e4c12023c205004500a63d89304803300140d1801900c21072012c0970045007e2bc93aa802f3fac0114005802e0014a3289b8802f005c00283cb066616340494017aa42001601480050202005c00f88010ffa2aa200fc017020200140508029155e201c5564017802e028402389ca802f037405c8025263a005c00f857925fe01d42d885b9020200a431685c301421d6c1e590d51cc6432420589a4804b02e406e806f004a12f406f402580de00942d880a10b7e4aca037c0b9005226bc080806f025e1df2037c005014200a408080b9135e170c2d8875b01ba224403780b715062a1c545865b08fa318c855834114a102de05c89af020202840378c631396001401483cb016e0d04060865b239a423c1e98a988183170c01485b101421d6c1e58a97018240ca05bc02914b629745128a5480df16c405c80dd112200142e1802901421d6c549811f15222a3c53d8615214a0d046318a52808f00a40ad89c4804b01bca9e40058142011c53c8005004a01be05c80a10b7e16c44d780b70d11009602380a1004a29e2023c04700de00142df85b101421a2405c89af004901be02380b9106201ba023c0470052325453a406f8172484c06e404781720454023806f016f26bc33e802280df013c53340478172170c01485b101421d6c06e85bf079a03bc02389af1cfe448406d80b727361a24a1b87e500de080449d901b20523f1c1908a4c81df03bc08a80b90b8600a42d880a10eb616fc5338687025503be08a80b900521fdc07780db15221fe454740db81b602e208ac0b901ba4b0c08a802902b229d43fc8a7082b30014228953c825f) (q (ReplayFast.packedGroup 6 0x32e405c8b2917f60a82010cb4309de001c28c8297133e00845948bfb167a160c04e93bb02a232e42b0819f1d8500862b5802111da160c59e93df016e246a010c65b054100160108b29162e1d7c14b8b43000a04bc65c82fb0276079416040058f52148c58b875f0ad6267c05e91e1000a1cc459d861b18cd02f658b875f000e0be40f240218f7a2c5c3af8297168615ac4cf81410172528c65c800700421ccc17c860e805b1904077402181660a745a181510aa2160c59e849f04de2cfc4eb94091f9a4aaa00dc2ad0165004e010801b0276267c0a4813b01ca05443a880130036267c0168e4b017900b65a48583167a15fc0038b430aa604ec08580e5019e057c59d826f005a2d1c1098d04805b004c00d8ec51d6604bc03a8243099e00b408c80b082bf043408584db057a2d1c09d815f167a160c7b2920f0f5602ca0afcb170216136c15e8b470276057c14e80b325f605420afc75109b6006c09d899f0b0a057c0a881cf01d204ba15ec76313d50ab62c2809b197204ec097899f03f2392c3d58b17004a027c04981cb167a096404881cf0a02136c26a8a7f03e2487c2658ddb087209d20e7cb430ad209645a287ab0a4a158c0e78443168e02ec3af82fb27fe4f7c398891b0fb223a497240c980be03248e5429d853a007202fc7b70706472c02f9508853b03443b8821316921ccc364910912c203ac0978cb921ce04ec8f78b1681672d1414e80b30543027c59e429d8ee220cc5a2821316860a744f98cb8853b148c14e93df26222cf214ec91d12260afc9218b1681672d242b8865b08a21fe459487a90d7a267c14e80871686096429185871236223c04d87c70166056a14ecb490ae2196c3fc8b290f521af4097852b053a2d0c12c93df123623a444787c70e621ccc003857f01ea47fc279429d9692196c22887f90ee22ca42c6813f053a007400f429d8f520a747dd428790223882039d40b00e50a0e07581d4815f02bc6f2427982de2d42130c041093e020c5bc404196da01045b542418a761e6c1fa810084470a5c7a487131ea5074e111812e833304bc07d80fd15a1056603d80bf0fa20a1c6f4406d93b604bc036816905e605641a68ae515c60d043fe875f03ca001ca3180f51dc604643478113084e38e20acc13b0146007c0688159138e26ec4e088df10020626273800680db04bc036899302d208ec568406d8af204bc1c2814715ca2b8c4c387a906820c043fe92e1033214b407a875900da4dac0c4419995c22b8c57280070c2e06ca0a3c169025f013c55d81451596066456487fd02aa26040a391f107162adc09790df05ea1d7c00385130ade1ccc7de84a301a22ae400f94d68333013c4558155130232e404d8e4a82ab26040e9824102aa066455d4155848205544558ac482ab0514565826115720d0455a834f048213bc00381d31006146413c881521120e2455b8ab50482098455c81451596200c0e984ef000e146413c8815068206340aa8fb084f305145658ab906822b1c5fd938484c3074c4c080b8848309040278aba84832b240e98981048202e649d8383017109060e98ab9013e2afc0a28acb0f5204ec3fe8241158a028c00f8ac701a203d432d82c8848316341c78145159607e446f8ab703db3b4c00341d3828a013c55d8147115609ca0a2c04f157626040498ac703a632e404f809b1c9639440f68093158e1eac2c289810fae0514129821901dd07b60e98ac5101a2b24291804f1576202c3d58585157e4f7c48e891303da1f64398907b156e07e68f88cb883db074c562880d1592148c0278abb10162afc9ef891f129a1af49f28e51156a195437386931582013c4c08cb9004a026c01b4145809e2aec0e98ac510161eac2c286bd0fae09846308655157e4f9434886e712a224849ef94450a46001c0a28ac883a71eac0278abb0b1a07844088ab104c22afc5dd85a11591073e3d5880d18de1d8c2329548830f015c01540e78ab6016406f404981ce0124027816d1341039e4c480e71386061c02789a0830f012409d8809030e260c23791f11336265417a875f27a627241a081e5116e001a073c98901ce26844bf8199903206620c3c16f0091039e4c480491d8a05bc4c140498092270c45589b68093061c4c1852b009e268402489c90ffa0f1c0e9875f132a039c003856f0e66138443e89771a5e266c43a81ce81cf074c3af89950eba061c4c1804f134226dc4bf80e7039d074e02789a1030e260c180804913921ff44db83c70f72001c0e9898903bb03d400f41d3809e268402482d31391061e04389b6809301244ca804f134226dc0439453030e260a0e7c1691311061e29587310ebe25fc1e384d307921d5c0b08007137a201c3c0895f12c211ec884854309c1012602789a1136e49d4043898902d2260a005c049001505e69b98b488093135404f8d3a8017156c2ac8b41054e0ab4150804f03fa05e402481d3030e36846ce8a7303ee0db419f832319f20d1c178800b1171061e5a082a7055a0a840fe81790092074c32a818702f6156c26c854f039e071c0e281ad04f20a0c30380db03da44d40ee81df197907b61c98d7283bb181ca029135049e0b9a0e7c09f16820a9c15682a103fa05e402481d303ee0db402781c7038a0eac68c81dd039e36bc6d98d6b08ae10cc6d841dd9b8607b46b68457086637120e9cdb91b3e) (ReplayFast.packedGroup 6 0x23d45cb86910e2e1844146814c80a721f4357894480a308940ac4049915601f201fc81b1e22021c05188ab03fd00e62bc8286805f013c5a44003807222ac01c804f010e04bc02882fd20ba012400190a9063600bc5be8269202e09f411e8233050a0e148418b3706a22b8a017c04f0072021c097805105fa417418d85790092000c854803f050e2dfc3fe8169215a00bc57040518072013c2bc8049000642a45a288ab050e2d1c5a48617214218041a18635215614d44f8815a807f09a480b80032152013c024827d047a420c403803f2159012601c881b215a000c85486ad258622ac02780870af2028c7889285017e05640528ea28073013c00190a9029e00e40cd803f800642a41cd90170dfa09f41cd9017000642a4103823f047208cc7518fab1fbe055c0298081014e214c4288889060a24940e885a3069a064a01cc14f000642a46e4899f0fca1f748418039252a2b540ab8ea3007e16143ec817515aa2c0c05f835d091a086c594403f8fca4a543f087dd16920014084803f04a241a418884e8807f1f8405f87550d5613f428a4039933e32e40fc8203000a057a01ac6fb274900be3f28ebe800700bc0fe8002805f00d47518003007241740398e4100a201240fb82a71fbe0a6c775817701024664820802f007d01ce0018045202e00d4751817b0d2201d41bd807b1f5606c485081f7086601cc84c828107b901d600181f7007241740948003008a30bc80b80350d2237247ef8075214206c47d5805b1afa03cc5f14075807241740928eeb0252000c0228c2f055242ac01a8ea31b92179c117822b2332116c6c78893211e0ffc18440398006011480b80350d2237240e381c5035a42847208fab03ee0deca0286072a0a44d412d853d021210841708514806b000c01a80391c8100fe2e98892807300e40fe9016807301140e481af21423eac030940d021a08d201ac00303fa405c042817b026e00fc85081f71fbe083c0278691007200d201fc03f1e2a040c02b80770a7a37240e381b120ba3eac2ca8be327660acc1f98f7c8073000c0fe803f1e2a05ec09b810300ae01dc29e8dc9084214543488087021a053c6ca87e304ad00d60bd813700ae00fc03b8f152a6a385caa58b990aa2038c9d540039e9a000c01a80391c82015c6e485cf214206ac0e080751f5500e60e181bb035202a201ac003007239040588f4d006a405c02381bd034a42846688faa806b3d342a48035214206ac7d5817d046e49441668142806b3d342a48eeb006a3724aad8187211e177c01d94d9045e08ac1ff81cf215a1c3c1a190ab263e2752058c0031e9a41740dc81c1034e02a680b90a1232e3eaa01ccf4d0072070c85040398072405c0018f4d232e09aa01cc1bb1e99000e7a68003202e15d400190171e9a02c401c80030b9e428480b81bd1e9901d6196905c807301d40018047202e00847a686910e3200e406280a924f90316001901701623d3201cc0891e1e00e4058c05b023900e684785df007200ec01580c524fa045c07490d91dd501d601d8003202e3a8c34880b1213211d43678b6921f6125ca4c802707f63b1c03a40b18006405c7a680b1023b06947d540b18006405c7a68b31037a4282001cf4d1b9204747208003213202c409a8fab16620cb485081c120b904d66e481a70356417409a90a081631c4c0a784c3010e01ea001cea303e63f7c8cc88991186088431f811d1c8211d436390a100061af41128699204217f47d54003823a39040f98fdf1d46466444c88c30d8e42844499145009e00ec7a6827d03ae1b2c85680032a0a10b413d908e80071a446e48fab04be069c82e81972ab602c400188d483af3a8c23a81f31fbe466444c88c3044218fc34886990bfa3eac04f9351010e0b0a08ec06b009e39047a68ea300a2075c08e81f3013e3f7c4fb847308ea426438984ca823b1fdc028858d010e04bc0f9809f1fbe02041109199112e215408e81c3014e4174850815302d21e5c09f41d79d46075c112814f00a207cc04f8fdf13ee11cc23a8d692131075e0a78579010e09f40f988cf03d23f7a0c3c42d1eaa02c40c341cf8fee166c14b419b8fca420a0c3c965029d059e0bf87b70aee204472e82870bd2066ca1b40a5858e1ff4052415f84fe2dea0a4c225272504de01d8085030d047e110919908ea2e0c34d41198276117c0b3410b8b661704343802081b31fbc630824f1f29033e0f78339080902f630a8527081d02de5a48b2903ea2d1a058c70f0f2e18d204ec247049637fa010c17b02fe011a009c09f000a1ef45a1899f167a004c5a38213053a00840038191051e237a010c523162e1d7c268873307822cec0108551129e2cfc24f82f907b100864768151165204dc2af87a91cd20c32009cb3d1686267c3b184ef023e001c65c809b002600843e087c30b1e02c405b8559004a075c431809c816f267c08f812f1d66511c59f86910d4a1a7c208810119be2cea058c13b0ec6267c0a880250a9e218c015809d94462cea010c99f002604ec2778007102a1d8c59e8b43013a0544012854f0aa600ac7598a2304ea09bc26387da800b2d0c4cf8297000a2d1c27780070042205408f812f1972026c0ea813b013e2cf404e8eef02a204642a98e471d66552c06c409d902a1d8c06880b11676337c155892680432d0c27780070a32267c5a2802101d6)))) (q (q (ReplayFast.packedGroup 6 0x13c18d403d843e0372018ccdf0d4a1a7c080402b809e438a006c04f0176236400640218dca2402006c04f04850026027881b006219540108579119e021c09780a309ea163496188ab007a4f9c00383e30a3e00fc88991950d5a0664004804b00562d8c5ab8ae51702003402a402b800e22ac2bc88cf014613d401587fd15c62d845aa8209166d00ae00388ab0af2233c05184f50b1a0124399802a8097295c3938725272100fe455803f0f6e01bc688822d042e0a4c077875b02c500fe27a88ab0af2233c051807d000e031c39987fd07c616340158a570e4e1c942bc86f0805742cc86483410056321a01ec8ab258600c432a8579119e021c09780a309ea163459e8b47167e2b5409f8b3b0a5603ec01e4031804215e44678087025e028c27a858d258622ac01f8031167a2d245a38b3f15aa04fc59d852b01f61f0c01ec00d128900c69f38030805700ac5964031810e04bc05184f50416001c268803f11564b0c0108579119e021c09780a309ea16342b6805315c62b6c56b8ae50ffa162422283ef093a060c1a0847b15a642e41c8402b849201f2010c579012e0a1a006c49d088a0fbc268856d07a6078a004c4f5009e16345b589ad16b22cfc051807915b609245b64001807e00c40008009001a203c40e802100561bd4144402b807e00c40008009001a203c40e8021005600f40258e85037637a2025c03f005600c40008009001a203c40e8021007a012c72181bb2031012e01f802b00620004004800d101e207401080470512203c40e8021007a1c340258e1b1c7a0f7424b821d07f63fa2025c089037606fc10e9003283e50843b78291019d00f67928e711e9e08545898b1116060a2410e82d3283e321456740218d7a4d8437e8c3700ba01440e18e431bd238f408f80a4801b00fc0064009807e20540064001805600fc14b8001007a008440a8fb1009a42d400494bd054900f63d5880f1cbe3ec43b7805b01b10086015802100b600f47ca804a80430004018802b007e0a5c7d88f0d1cf620740308f85037a3ea437a870d00423eb41ee8fa680c30a5c7d886bd0dfa30dc7d68fa7023e07cc7bc403da16a44d43b785ab0b6e18340308ca30aa6156401e8d7d0566512c16d82b112e61d6a01ec05b007a01cc6c6920a80e714cc601406180b60b7c16882d9055e0ac48d991830eb5013614b82311f6214e485a805b226a08343b7860d05be0b4416c8515055e00f6093803c809742d400482910549000601f82970002012c02686fd007e0a5c025804d102a203c01886bd009e30dc02881ab00bb088c7388f4f023e02a2028cea12146425c08f81f31fb901360ec8f52809700c401f82970d7a1c3c38886f921623aa484f811f0101000601f804b00021bd4025803f00021c34015818b00621af4001802100a23c945d3901920261764026845108ae3c3c8084051834a39c47a783dd1e91000614b8edd0001008601f802b008e022401d802100620a5c9a98281242a01ec03b8a2729ca041c02e9537093207bc2ab835702621c3427f955b04ee029a025ccd9202a06947a54031805600fc025818b00c200c4023808500a20872018c03f0056012c03082970d7a000c02780752a9611cc018818b1ea642c457a80730a9225040b98eee80eb062c0ae870f036a3d4a030c18b052e1aac03086fd0df23d4c0d58336809700ac01f829700961aac27c8fb10dfa0186aa5821c809700ac0258047010a014410e8cd10511012e015803f052e012c0278031a24a1c3c03a815d010a49445cd8c0500621a9c2ae92be80973ec49288061041a012c0f340a983e63c6a052c1f31c2902060f98fe480e718ec0394075aa96385ca6c83550a7a253c1f98437020a155c06a87e3252901ce2fe869480a3008406b954b08c2536438c86a10c4e01ca015c2250056158401f80212502010c0278282809b18ec2fe89390cc100ae35691f5288e089402381db03be013c0448021007e024c04f809b00ea014438c80811c9632e40c880a5012a0134054802b13ae22fc0b8867e81531ab48fa8cb903221844a238297027a4e2ca6f8565225e0adc1778007016e438caa38083078a09846cc40a58d5a02bc09e80e102a21544975930701490206a438327056a0ac4075831a80eb089401f8075046236843868a8080eb089404d80211c96089404d809f008e077c0278089004200fc65c819100ea020425d853d012a013415a82b713ae04540158b710246107c2e782950a2a17d43b680da81031ab401f804f1972089404d809f008e077c01084c716b6029c0a485f501de1fd412380eb010202d2053c2970e1a4254165800709be03ac7774075807e013c65c82250136027c049804703b61ab4a2380eb044a011c044802100ea131c04088bf029202d4052d4d9048e40aa040c3fb019501d6075853d13ae0b1406f802b053e537a039c1ef01de45fa028c6ad044a1c6a01fc0a3010e01440248051103600fc6e88dcd0af24a1404380a32586013c27a812f060241840298ad915b62b5c24e83ef213e01cc03a81492226184442f8ad080eb2b4c05f8acf1d520d3c844838d05a23ec41088227203a1bfc8584073810e22ac02790b90635014e043814680a300fc05188ab009e13d42c6813e807f013c96180a3010e15e4942803f0006206c7888b4909ea2cf402887bf167e2cec24e83ef00a6) (ReplayFast.packedGroup 6 0x324c04084b5088e013460d4039810e04bc04b80fb001202342bc82b905f61d7c03b81410f6e00ac04084b5088e013453e93f6804300240468087025e1634000838b070e031c0cc80a905f61d7c010925b001e00ac4b380808057065425283ef000e4b4c05e4021870e02a4004808d0d221f9435c90f7010211e400740178042021c09781e10056025c07d8009011a005ca2980390bd21eac408834b0af21634000803d00f2021405180c70dbe01f40538065010202b4095804909b21d0c39489d9175a03548468fed0646413203ec009011a514c01c85e90e6243bc05487831cca257c09588f1206a0202015c01703c2204401c94530012014c5708267034605d45674017802e0086a2981750235005ea2980390bd2195439881e110220d2c043812f0012000401e86910056023404b807901f6005c0538065010202b40958089001e1d0c0518615000e12ac01086ae80cb04e4004808d192621cc00790f70145005e0008087025e002487780a905f6005a01ec7ab0fda2a5405f87bb01dd00ae04381e1001204cc043812f00020c0401c865528a61cc40f088110af20024403816902364a344ac86370d22126c3714001815e0004043802b007a0e2403e403d8002021c09789c1015e08ec032402b8002270406580e10055005e01c88110346094c10c9453010a005c0a08579004a059c1009379007a0a7c35a8d9f01c503861c1823a80db00b403640cb964a2cdc01580af069a0004043812f05e6002407089c1047607841c5809f17022c445b0880100e500ae00080af010e01f2000c02b16f202bc0b7800101962df4057812f012611bc0748b808003032c5be800101262e02000cb79015e0004592816f1b0204ba000c04b166e1ea40578b79052e032c5be89c102de04bc2788105013e001c5b085190002000ca4f8217045a25e40778921288a2f640ce8b6b0a7a1a0c4a7400196f202bc0b7812f04aa2c4418e82b901962df432a800103fa396415d818d1f0903b60b7812e81971af406540e986822cda065cb7916fa02bc870816f027604bc45b846f000e2cdc28c80cb17020d045fd809f16c1032e0578b7921c205bc9e9812e8187032c05140bb8176099406140e38d0e113c10d40318c56205466f87630a762864018874f048216d40db402d8072514c2f4881123b200b48b140e191562df2034c0c921fe0302027c04f00d1037602781d281b7013c0ea409d809e027206cc04f02f1035e02781f88037013c00d4013809e004a002c04f000902ce02780b281ab013c13a40cf809e09ba065c04f04b1032602780f68067013c01940c1809e0302063c04f027d030e02780c2818b013c10940bf809e0cc205dc04f2a6902e60279546816f013c82440b5809e267a058c04f04f902be0278b468153013c58b40a7809e2ca2052c04f1685028e0278b3c812f013c56a408d809e2d12040c04f167d01ee027883280f3013c5814077809e0e3203ac04f02bd017628c92a280b7160c4604051809e03ac29e816d0d8a063ca66800715a23b6c569404d8fca1f7c04640498f5620da00cc12b0345003e00c8abd012e003c03a80a304f100660288ad7001e005400c809709e236049e980491a02016c67f4049801e4f4c5ab8d8109e2005404b8b5503da2c62007c00f16a5006602480a90092003c04b80190b1a021c56388ab012613d45e78bd10ffa0e5a024c383225608ec00cc081012d003e04b804904f201240078019070602a200cc049003208ec054404980ea003c1c192951579003e0078b2a8033003c0378a4e801f003c03a807916a207844558087012e2a244e98a8502260132007c05d00f22d4404388ab003201d40f08097001e0d045ab4019812e0bd403b400f809e003c03a807916a2007c0218e4b015e00942bc813b063a1af413e8da1200609741538046801f027c03a807916a20784043800f003e010c45580490d7a14a414582010b3e042c7258019124501e603a809700f202bc12a827080f301e404b805d069a01ec5ab8b5505ea1d7c369407b80ea4f4c04b816f028901e604b807502de3b1455e407580a22b5a02ec0491631014604b816d16a2021c04b81691579012604b807b00ba0b4c03d809700ba1dc440086bd23e201245c38301014e2d4403a9331183a1ea40898051187101d604b834126623072024c04f23e201ec04b805d00921dc43de86bd010e07ec9028075049a30e460e8c070e660d041a788ea80bb01e405291f1187a025c5a8946b00b9029645591f1187901e603c88ab010e029203cc079012d02be04b8267160901ee5ab807b24ea53b456b809702d2021c0aa407ba3e201ec04b40a5814a2f3a054c0a515ad029e0b78096814b05a404bc04f1675022625a9296810b20440114081809601ee56b807982da2d4203bc2f3179d01d602782bf026220ca039c3411462099c81d406181360b3a024c04915ad01760b78b86809301242788d8108de016e58c81ed16550126024805b23e233940b78bb280b704ec17a875f0096016c25188df1a6a05bc5e5405b99f605bc5df404b80de02e2024c0490096013456b40518c6e06ca026c01f01a2010c2bc91f1009a338c52086c9019221f40878cd4809b007c06883010ffa0622025c087273a1ff45e58b870e66007c06886c9221247c44b0907b1765012607a868f27ce03b440d84c8807f)) (q (ReplayFast.packedGroup 6 0x5c016401d814e021c599800302da4f4c569401591b2000a009c16f161900160b78b328007004c00a81690006001400a811704e622ac00980630001000e00a8013000a05bc56f88ab00050056097801d002a000200ec01f0026001401582d3003a018c569401d803a0014009802b05a62b443af82f50f520d04251826d109100561028014803f021c00f80010ec614fc07592d7072a00ec010401f800a021c56f801305a600aa00ec01d000a51ac00f8272804326d407381510a9e0164030401f915600760098005005600043fe803905a616342b5806315a6035c90291fb000e014428189550e66003c4bc83c1124202e48df8f3915c212dc02040038012004c01580050242014c00180208027027c0028097016a00ac051801d0936004c05788ab014a030c24f808f0101004e051802f0b1a127c06180cf0102004c1f9894f0aae124c02a401d8146001404b802b003a000400f802f814a0914004808c803f0004291802b0ff64f8448d858d0166004c00280972662029c22a8007240a015200ec8ab014a001404b80b502d604bc00acec3072a041c03040058056005415c801d016a00bc009809f018600ac00e8015057202d40178013011a028c32d80a5016602bc2778007001a511448d88e91d8a04bc07e8005003e151c07f401f89be1172002c09b0ec602d40178013000a00cc06180c9018201a400f8099091e14ec26d81cc800b13bc00380b5005e0294762812f002600342b58005288a246c88483190f8a03740528007001a511448f894d0ad601741e8812f011a02d407c806b01b6027c03c80d50a764b6c30882650dd5007e06180c903e201a200ec02b003a22ac026401d8056005402b804b003e2ccc00e8341052e0d344da80d1057203ac078812f05e6139c00080db161a00c45bb8073270500c614b89b50061007e00f8b3300b604bc2788cbb000e3b4c000405b869a0ae409d811705e6016c000875f09460b0202dc01f06820a5c4da805b18ca00c640a803108a5016e1a08297136a2ddc02d897b119a0ebc83a809b01b5016e14b932b2705015e0768015005611bc278800701d64eac9dd85511976000417a875f0e6607b41ec8b2d095212b40a5800f129e2cd2026c13b02a6237c0104015a3e202a44c98015025e05bc590802f9156013200ac0a9005e2c5409d8087252a02ac1a5825515fe005402d8b1a802b021c59088b7000e1464054802b06821ea45fd8b23002a0004045897b119a2c02017c875015200bc0b7846f025d00be43a899301c22c82015c02f005602ac03a806f025e00ac4e3802f299e015c974810501d62ee409b405780ea01bc097802b005e533c9748057020a4a540368b1300ca2c9c4e3812502524eacaa58a7f279e154403b94d9031a098c4a7807b07b63e3a03bc03b25d2552c0828763057a0e0203ac06f025e4b5c0328b2700562dec01780010ebe0bd4a67813b01d6230409693bb0aca14f45b1800f0952186c1d3406f805e00ac0b78b7a80db00ac03a802b005e0954a674065a3e200bca67802b915600aa01cc03916f60b4c8f88ade8073021c097816923e2261c01c406380c604bc0b7806f00722dec169804b15bd00e63b8802b009a00e4169802080c705043b8808708de22dc062800711824c44998855101060f143af82f502da533c3dc8ad90e660f4c45d807f04c2003c4a78ae080ab05ac097404f95a22b8456c86170675012606980b48057271c015403d82de2c8201cc00900722b8404b94a3000500e634793e70fee00042c6805505a6028c25f8112804300040038021003e0344364887d12ee013403780b512aa2662010c087025e000404b830100122b843fc8987000e008401c9331007900e609780970602002457087f9130e2b4c0368acf069e013a001c053009200e4001865b009a027c56c404d804208ea01cc34103ba2b4a001c52d09aa1ef42bc800900064f1401c8ad30276027c8ab4039807201260ee8986807300043fe8087025e0c040048021047601b45678edf069e52743e4402b804200b411d8087025e03340174021810e04bc00b8021005603340108001005600e44038087025e0c041a5800900921dbc1be8387009a001c0b4804f95a63b7c1a0903b12a901360008807010e04bc180800902d22b4c5678edf068201cc1d78ad9119207ac4898637293a13da024c0390696021c097804902d2021c097852b15a62b441a0884a8093528c0038087100e04bc1808169007b2b44a6a84e68073021c0978009024100ae043812f00020084180801700120e241c1803d000e00ac5918b351db62dfa015c03d000e007c068838b07060e24043812f000200841808017069615e4403803900564a34007887b013e2d8a015c01f00020d2c0108087025e0c041c483830716034401e80070072005c4038b3916262c9c07280fd0ebe002406c80430fca1f7c3f1802b0a1a521c79781f116da1a4c6d48dcb1b6e24cc191836c8057007c0728043027615e486d81cb034207c40488b6d0a2a00ac29a800e807b007c2bc84d50a5a4f9c3ef87e321b6018a01cc8070d92139c4828e0b162a23341a083ae8043005c043812f00120004046804f005e008400f813b0712034405482fb09ce0b02010c009011a005c027802100021634063925b010e04bc04b80fb00f200240468579001e00e4054837d014e) (q (ReplayFast.packedGroup 5 0x54000858501260034041800700920042003c00f0006024c00a80010c6a186c04f8009000600140978093099e009c0078585229a1eac90f800727a642f41e980b8802305444eb807101bd002e04f8005025e040c0758109001652ec1778003229a00240828513016e003400a800101060044009816d009d004e002812f000645340048015000204142898109016e00340418011020603ac00594bb05de023405480c31bf1002e002812f00061eac0bd80450b0a067a002c009000a000c3d585850032203c00e813b013e00840bd8023003e002c0098563008a068422680a109960092009c023022e005401f802d022e0054000800900060064407801b0046007404f80a10452008418080b10176004c01e818d02de3e0c033802a805b000c3d5801d0276161400280090032203c04f80210046002c2b180252632132a015c0030012006440780b1004600540008b77161a100c59040258012000c00c880f00460054000811700360c04012803f20b100960118021002a000408b800900060064407801b060200143d58025007e40dc2cf82a311490096191803f1fa1002e005836d290e009c2678db106463712011c021013e007409d80030012006440780050f5616141c48111258a4afc67983e1006a002c01380228043007409d802d004a0074010802b0006010c01b402da3b6000a010c117002a000400480030032203c010801a8057007c04f801d0276000c0048019101e00143d585850142132c015804704a632941b68dc500460c8c1c494871b6100ae00180090032203c01580b08027005400081170012000c00c880f0026006a015c01f013e007400a8001022e00240018019101e006c18080050b0a08a41c580a1099600b483f90631fce0c8c0159046805b000c00e8585000a007c1c580090032203c04f82290142132c00a8001022e006c180802d1fb60ca481e8181040500b6190831f1fa23f24015c18102ca00fa011c36d1ba60c846e2401f813e007409d80030012006440780150f56161400f82290716025408c85630a16027200fc0030f56007409d85850ca2158c0bf809f002a000408b80090032203c00d83011ade2294012809b02a200dc15580a1099636ea00ec11704e6002600a80010006163400481e1002e02d44c3809f13762eec4d44019822e09cc00185850f561f543a28117003a38842f480210032000c2c280230276007c3d58185012600347108253000a0284265938b1bba0a644ec8ff4804305bc4da401f8f560e2ca538cfd22c500760018015000202d40b0801a800b029c00e812f003e00044558004803f00740978999014e000c3b88005002f) (ReplayFast.packedGroup 1 0x18001005200142d08016800b000c00081410b0a0544021802923ba039402f82728003001409780eb00064f4c04f800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35573 : (runProg 6 (evenMask 217) (s35573,get4 s35573 0) p35573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h70 h72 h78 h84 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3279,Z7641,(R u1 Z3 1)⟩,⟨(R u70 Z1137 70),Z4238,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1840,Z5223,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6794,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,(R Z7771 u94 94),(R u1 Z206 1)⟩,⟨Z1254,Z4604,Z1254,Z1254⟩,⟨Z2022,(R Z5477 u22 22),Z2022,Z2022⟩,⟨Z2778,(R Z7098 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u43 Z532 43),Z3712,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1432,(R (R Z4815 u8 8) u72 72),Z1432,Z1432⟩,⟨(R u107 Z2226 107),Z5723,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2877,Z7289,Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z3974 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1613 127),(R (R Z4901 u8 8) u72 72),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u109 Z2363 109),Z6350,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3075,Z7500,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3302,Z7661,(R u65 Z28 65)⟩,⟨Z1164,(R Z4356 u22 22),Z1164,Z1164⟩,⟨Z1873,Z5261,Z1873,Z1873⟩,⟨Z2660,Z6824,Z2660,Z2660⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3547,(R Z7787 u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1341 90),Z4698,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2052,(R Z5504 u22 22),Z2052,Z2052⟩,⟨Z2816,(R Z7140 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z593,Z3762,Z593,Z593⟩,⟨Z1468,(R (R Z4844 u8 8) u72 72),Z1468,Z1468⟩,⟨(R u43 Z2247 43),Z5780,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2893,Z7423,Z2893,Z2893⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4011 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1636,(R Z4961 u22 22),Z1636,Z1636⟩,⟨(R u49 Z2492 49),(R Z6458 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3102,Z7530,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R Z7701 u94 94),(R u65 Z65 65)⟩,⟨Z1185,Z4478,Z1185,Z1185⟩,⟨Z1889,Z5286,Z1889,Z1889⟩,⟨(R u113 Z2708 113),(R Z6852 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3608,Z7823,(R Z351 u72 72)⟩,⟨Z1371,(R (R Z4744 u8 8) u72 72),Z1371,Z1371⟩,⟨Z2089,Z5561,Z2089,Z2089⟩,⟨Z2842,(R Z7206 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3821,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(R (R Z4862 u8 8) u72 72),Z1523,Z1523⟩,⟨Z2294,Z5814,Z2294,Z2294⟩,⟨(R u90 Z2976 90),Z7448,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4038 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1676 u80 80),Z5007,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2517 113),Z6562,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3171,(R Z7569 u94 94),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,(R Z7740 u94 94),(R u65 Z126 65)⟩,⟨Z1201,Z4548,Z1201,Z1201⟩,⟨(R Z1969 u6 6),(R Z5444 u22 22),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2757 u22 22),Z6877,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z486 78),Z3653,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1404,(R (R Z4780 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2176,Z5667,Z2176,Z2176⟩,⟨Z2860,Z7253,Z2860,Z2860⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3859,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1593,(R (R Z4880 u8 8) u72 72),Z1593,Z1593⟩,⟨(R u109 Z2327 109),Z5863,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3028 107),Z7471,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1076,Z4112,Z1076,Z1076⟩,⟨Z1775,Z5044,Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z6682,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u127 Z3242 127),(R Z7602 u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3283,Z7648,(R u1 Z8 1)⟩,⟨Z1149,Z4246,Z1149,Z1149⟩,⟨Z1850,Z5229,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3501,(R Z7775 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1279 u26 26),Z4614,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2032,(R Z5484 u22 22),Z2032,Z2032⟩,⟨Z2782,Z7111,Z2782,Z2782⟩⟩,⟨⟨(R u107 Z548 107),Z3719,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1442 90),(R (R Z4819 u8 8) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2232 107),Z5744,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2881,Z7400,Z2881,Z2881⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z3983 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u127 Z1617 127),Z4929,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6402,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3080,Z7505,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3306,Z7665,(R u65 Z32 65)⟩,⟨Z1170,(R Z4364 u22 22),Z1170,Z1170⟩,⟨Z1877,Z5265,Z1877,Z1877⟩,⟨Z2668,Z6834,Z2668,Z2668⟩⟩,⟨⟨(R Z323 u8 8),Z3557,(R Z7791 u94 94),(R Z323 u8 8)⟩,⟨(R u90 Z1348 90),Z4712,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2060,Z5527,Z2060,Z2060⟩,⟨Z2820,(R Z7144 u94 94),Z2820,Z2820⟩⟩,⟨⟨Z611,Z3773,Z611,Z611⟩,⟨Z1477,(R (R Z4849 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z5786,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2928 113),Z7427,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4018 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u16 Z1641 16),Z4967,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2505 49),Z6482,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3115 45),(R Z7534 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,Z7707,(R u65 Z69 65)⟩,⟨Z1189,Z4496,Z1189,Z1189⟩,⟨(R u109 Z1924 109),Z5290,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z6857,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3616,Z7832,(R u65 Z434 65)⟩,⟨Z1385,(R (R Z4748 u8 8) u72 72),Z1385,Z1385⟩,⟨(R Z2098 u72 72),Z5578,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2847,Z7214,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z663 109),Z3827,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z4866 u8 8) u72 72),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2306 45),Z5828,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,(R Z7455 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u20 Z1008 20),(R (R Z4043 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5021,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6586 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3180,Z7582,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z139,Z3437,Z7753,Z139⟩,⟨(R u20 Z1219 20),Z4568,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u70 Z1985 70),(R Z5448 u22 22),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2763,Z7046,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z496 78),Z3672,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1410,Z1410⟩,⟨Z2201,Z5694,Z2201,Z2201⟩,⟨Z2865,(R Z7260 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z783 16),Z3863,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1601,(R (R Z4885 u8 8) u72 72),Z1601,Z1601⟩,⟨(R u45 Z2331 45),Z5978,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7477,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z1090,Z4206,Z1090,Z1090⟩,⟨Z1781,Z5049,Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z6739 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 Z3252 127),Z7607,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3293 127),(R Z7653 u94 94),(R u65 Z20 65)⟩,⟨Z1154,(R Z4326 u22 22),Z1154,Z1154⟩,⟨Z1859,Z5250,Z1859,Z1859⟩,⟨Z2628,Z6805,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R Z7779 u94 94),(R u65 Z233 65)⟩,⟨(R u90 Z1286 90),Z4640,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2043 u111 111),(R Z5491 u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2787,Z7116,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),Z3735,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1449,(R (R Z4823 u8 8) u72 72),Z1449,Z1449⟩,⟨(R u107 Z2239 107),Z5762,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2885,Z7404,Z2885,Z2885⟩⟩,⟨⟨(R u20 Z945 20),(R (R Z3996 u8 8) u72 72),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1626,Z4935,Z1626,Z1626⟩,⟨Z2456,Z6418,Z2456,Z2456⟩,⟨Z3092,Z7512,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3310,Z7681,(R u1 Z38 1)⟩,⟨Z1177,Z4384,Z1177,Z1177⟩,⟨Z1881,Z5272,Z1881,Z1881⟩,⟨(R Z2677 u84 84),Z6843,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z343,Z3575,(R Z7795 u94 94),Z343⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4734 u8 8) u72 72),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2072 u8 8),Z5543,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u127 Z2827 127),Z7172,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z615,Z3810,Z615,Z615⟩,⟨Z1507,(R (R Z4853 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u107 Z2271 107),Z5797,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2946,Z7432,Z2946,Z2946⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4026 u8 8) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1656,Z4976,Z1656,Z1656⟩,⟨(R u113 Z2509 113),Z6510,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3141 109),(R Z7538 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,Z7722,(R u1 Z89 1)⟩,⟨Z1193,Z4520,Z1193,Z1193⟩,⟨Z1943,Z5301,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z6867,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z3632,Z7844,Z459⟩,⟨Z1391,(R (R Z4772 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5584,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2851,(R Z7229 u94 94),Z2851,Z2851⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3831,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1575,(R (R Z4871 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z5835,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2988 90),(R Z7459 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z1063 u22 22),Z4080,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1731,Z5027,Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z6599 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3205,Z7591,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z182,Z3463,Z7762,Z182⟩,⟨Z1236,Z4576,Z1236,Z1236⟩,⟨Z1990,(R Z5452 u22 22),Z1990,Z1990⟩,⟨Z2770,(R Z7073 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3680,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u20 Z1418 20),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2205,Z5705,Z2205,Z2205⟩,⟨Z2869,Z7272,Z2869,Z2869⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z3873,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u127 Z1605 127),(R (R Z4890 u8 8) u72 72),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2337 45),Z6014,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,Z7484,Z3052,Z3052⟩⟩,⟨⟨Z1122,Z4216,Z1122,Z1122⟩,⟨Z1807,(R Z5211 u22 22),Z1807,Z1807⟩,⟨(R u113 Z2557 113),Z6758,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7615,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3297 127),(R Z7657 u94 94),(R u65 Z24 65)⟩,⟨Z1160,(R Z4342 u22 22),Z1160,Z1160⟩,⟨Z1866,Z5256,Z1866,Z1866⟩,⟨(R u20 Z2647 20),Z6818,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3525,(R Z7783 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1306,Z4684,Z1306,Z1306⟩,⟨(R Z2048 u111 111),(R Z5499 u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2810,Z7136,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z576 16),Z3758,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1458,(R (R Z4840 u8 8) u72 72),Z1458,Z1458⟩,⟨(R u43 Z2243 43),Z5766,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2889,Z7412,Z2889,Z2889⟩⟩,⟨⟨Z981,(R (R Z4006 u8 8) u72 72),Z981,Z981⟩,⟨Z1632,(R Z4957 u22 22),Z1632,Z1632⟩,⟨(R (R Z2485 u80 80) u111 111),Z6434,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3098,(R Z7522 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,Z7693,(R u1 Z45 1)⟩,⟨Z1181,Z4416,Z1181,Z1181⟩,⟨Z1885,Z5279,Z1885,Z1885⟩,⟨Z2681,(R Z6848 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z347 u72 72),Z3598,Z7804,(R Z347 u72 72)⟩,⟨Z1360,(R (R Z4740 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2080,Z5547,Z2080,Z2080⟩,⟨(R u127 Z2833 127),Z7196,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u45 Z634 45),Z3816,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),(R (R Z4857 u8 8) u72 72),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2275 107),Z5807,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2970 u26 26),Z7439,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4032 u8 8) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1672 u80 80) u94 94),Z4997,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2513 113),(R Z6534 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 Z3150 109),Z7552,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,(R Z7735 u94 94),(R u65 Z116 65)⟩,⟨Z1197,Z4536,Z1197,Z1197⟩,⟨Z1964,Z5307,Z1964,Z1964⟩,⟨Z2745,Z6871,Z2745,Z2745⟩⟩,⟨⟨(R Z481 u14 14),Z3639,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1397,(R (R Z4776 u8 8) u72 72),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5659,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2855,Z7234,Z2855,Z2855⟩⟩,⟨⟨Z750,Z3847,Z750,Z750⟩,⟨Z1583,(R (R Z4876 u8 8) u72 72),Z1583,Z1583⟩,⟨(R u109 Z2323 109),Z5853,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2992 90),Z7463,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z1068,Z4102,Z1068,Z1068⟩,⟨Z1755,Z5037,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6626,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3209 u94 94),(R Z7598 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3488,Z7766,(R Z191 u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4584,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2017,(R Z5461 u22 22),Z2017,Z2017⟩,⟨Z2774,Z7085,Z2774,Z2774⟩⟩,⟨⟨Z512,Z3691,Z512,Z512⟩,⟨(R u20 Z1422 20),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u43 Z2222 43),Z5715,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,Z7280,Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3878,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1609,(R (R Z4895 u8 8) u72 72),Z1609,Z1609⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6182,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3067,(R Z7492 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z1128,Z4230,Z1128,Z1128⟩,⟨(R u107 Z1827 107),(R Z5217 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z6787,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3275,(R Z7634 u94 94),Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3280,(R Z7643 u94 94),(R u1 Z4 1)⟩,⟨(R u70 Z1140 70),Z4240,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1841,Z5224,Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z6795,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3496,(R Z7772 u94 94),(R u1 Z207 1)⟩,⟨Z1267,Z4608,Z1267,Z1267⟩,⟨Z2025,(R Z5478 u22 22),Z2025,Z2025⟩,⟨Z2779,Z7107,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z542 107),Z3713,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u20 Z1433 20),(R (R Z4816 u8 8) u72 72),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u107 Z2228 107),Z5728,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,Z7292,Z2878,Z2878⟩⟩,⟨⟨Z883,(R (R Z3975 u8 8) u72 72),Z883,Z883⟩,⟨(R u127 Z1614 127),(R Z4922 u22 22),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6366 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3076,Z7502,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3303,Z7662,(R u65 Z29 65)⟩,⟨Z1165,(R Z4358 u22 22),Z1165,Z1165⟩,⟨Z1874,Z5262,Z1874,Z1874⟩,⟨Z2662,Z6828,Z2662,Z2662⟩⟩,⟨⟨Z300,Z3551,(R Z7788 u94 94),Z300⟩,⟨(R u90 Z1342 90),Z4700,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2054,(R Z5506 u22 22),Z2054,Z2054⟩,⟨Z2817,(R Z7141 u94 94),Z2817,Z2817⟩⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,⟨Z1471,(R (R Z4845 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u43 Z2248 43),Z5781,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u49 Z2902 49),Z7424,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z988,(R (R Z4012 u8 8) u72 72),Z988,Z988⟩,⟨(R u16 Z1637 16),(R Z4962 u22 22),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2495 49),Z6466,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3103,(R Z7531 u94 94),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3326,(R Z7703 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1186,Z4480,Z1186,Z1186⟩,⟨Z1890,Z5287,Z1890,Z1890⟩,⟨(R u113 Z2712 113),(R Z6853 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z352,Z3613,Z7825,Z352⟩,⟨Z1381,(R (R Z4745 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2092,Z5567,Z2092,Z2092⟩,⟨Z2843,Z7208,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z657 109),Z3823,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z4863 u8 8) u72 72),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2297 45),Z5818,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,Z7452,Z2978,Z2978⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4039 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5008,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2518 113),(R Z6574 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3173,Z7570,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,Z7742,(R u65 Z127 65)⟩,⟨(R u20 Z1206 20),Z4556,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u70 Z1973 70),(R Z5445 u22 22),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2759 u22 22),Z6883,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u90 Z488 90),Z3654,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1407,(R (R Z4781 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2177,Z5674,Z2177,Z2177⟩,⟨Z2861,(R Z7257 u94 94),Z2861,Z2861⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3860,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1594 u63 63),(R (R Z4881 u8 8) u72 72),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5864,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7473,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z1077,Z4116,Z1077,Z1077⟩,⟨Z1778,Z5045,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z6694,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u127 Z3244 127),(R Z7603 u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3284,Z7650,(R u1 Z12 1)⟩,⟨Z1150,Z4248,Z1150,Z1150⟩,⟨Z1853,Z5230,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3503,(R Z7776 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1281 90),Z4616,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2035,(R Z5485 u22 22),Z2035,Z2035⟩,⟨Z2783,Z7113,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z551 107),Z3721,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1443 90),(R (R Z4820 u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2233 107),Z5745,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2882,Z7401,Z2882,Z2882⟩⟩,⟨⟨Z936,(R (R Z3984 u8 8) u72 72),Z936,Z936⟩,⟨(R u127 Z1618 127),Z4931,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6406,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3082,Z7506,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3307,Z7666,(R u65 Z34 65)⟩,⟨Z1173,Z4376,Z1173,Z1173⟩,⟨Z1878,Z5268,Z1878,Z1878⟩,⟨Z2671,(R Z6839 u94 94),Z2671,Z2671⟩⟩,⟨⟨Z340,Z3559,(R Z7792 u94 94),Z340⟩,⟨(R u90 Z1349 90),Z4714,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2061,Z5532,Z2061,Z2061⟩,⟨(R u127 Z2821 127),Z7151,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z612 u80 80),Z3774,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1503,(R (R Z4850 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u43 Z2252 43),Z5789,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2934 113),Z7428,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4020 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u16 Z1642 16),Z4969,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2506 113),Z6486,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7535 u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,Z7708,(R u65 Z70 65)⟩,⟨Z1190,Z4514,Z1190,Z1190⟩,⟨(R u109 Z1930 109),Z5298,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6858,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3618,Z7833,(R u65 Z440 65)⟩,⟨Z1387,(R (R Z4749 u8 8) u72 72),Z1387,Z1387⟩,⟨(R Z2099 u72 72),Z5579,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2848,Z7220,Z2848,Z2848⟩⟩,⟨⟨(R u109 Z664 109),Z3828,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,(R (R Z4868 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z5829,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2984,(R Z7456 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z4044 u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5023,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z6590 u94 94),Z2522,Z2522⟩,⟨Z3181,Z7583,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,Z3439,Z7754,Z141⟩,⟨(R (R Z1225 u8 8) u22 22),Z4570,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u70 Z1987 70),(R Z5449 u22 22),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2764,Z7049,Z2764,Z2764⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3674,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1411,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1411,Z1411⟩,⟨Z2202,Z5698,Z2202,Z2202⟩,⟨Z2866,(R Z7261 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z784 16),Z3864,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 Z1602 127),(R (R Z4886 u8 8) u72 72),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2332 45),Z5986,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3041 107),Z7478,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1091,Z4208,Z1091,Z1091⟩,⟨Z1782,Z5051,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z6742,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 Z3255 127),Z7608,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3294 127),(R Z7654 u94 94),(R u65 Z21 65)⟩,⟨Z1155,(R Z4328 u22 22),Z1155,Z1155⟩,⟨Z1862,Z5252,Z1862,Z1862⟩,⟨(R u20 Z2637 20),Z6808,(R u20 Z2637 20),(R u20 Z2637 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R Z7780 u94 94),(R u65 Z237 65)⟩,⟨(R u90 Z1287 90),Z4644,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2044 u111 111),(R Z5495 u22 22),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2797,(R Z7119 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u107 Z558 107),Z3737,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1451 90),(R (R Z4824 u8 8) u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2240 107),Z5763,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2886,Z7406,Z2886,Z2886⟩⟩,⟨⟨Z962,(R (R Z4002 u8 8) u72 72),Z962,Z962⟩,⟨Z1627,(R Z4954 u22 22),Z1627,Z1627⟩,⟨(R Z2482 u111 111),Z6422,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3093,(R Z7513 u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3316,Z7683,(R u1 Z39 1)⟩,⟨Z1178,Z4402,Z1178,Z1178⟩,⟨Z1882,Z5273,Z1882,Z1882⟩,⟨(R Z2678 u84 84),Z6844,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z344,Z3577,(R Z7796 u94 94),Z344⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R Z4736 u8 8) u22 22) u72 72),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2076,Z5544,Z2076,Z2076⟩,⟨(R u127 Z2828 127),Z7189,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z616 u80 80),Z3811,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1509,(R (R Z4854 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u107 Z2272 107),Z5798,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2958,Z7433,Z2958,Z2958⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4028 u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1658,Z4993,Z1658,Z1658⟩,⟨(R u113 Z2510 113),Z6514,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7540,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,Z7726,(R u1 Z100 1)⟩,⟨Z1194,Z4524,Z1194,Z1194⟩,⟨Z1944,Z5303,Z1944,Z1944⟩,⟨Z2731,Z6868,Z2731,Z2731⟩⟩,⟨⟨Z463,Z3633,Z7845,Z463⟩,⟨Z1393,(R (R Z4773 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5653,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2852,Z7230,Z2852,Z2852⟩⟩,⟨⟨Z724,Z3842,Z724,Z724⟩,⟨Z1577,(R (R Z4872 u8 8) u72 72),Z1577,Z1577⟩,⟨(R u109 Z2316 109),Z5843,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,(R Z7460 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z1064 u22 22),Z4086,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1742,Z5031,Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z6606,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3206 u94 94),Z7593,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3464,Z7763,(R (R Z188 u72 72) u84 84)⟩,⟨Z1242,Z4578,Z1242,Z1242⟩,⟨Z1996,(R Z5455 u22 22),Z1996,Z1996⟩,⟨Z2771,Z7074,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z503 78),Z3682,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1419,Z1419⟩,⟨Z2206,Z5709,Z2206,Z2206⟩,⟨Z2870,Z7274,Z2870,Z2870⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3874,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z4891 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u109 Z2356 109),Z6022,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3057,Z7485,Z3057,Z3057⟩⟩,⟨⟨(R u70 Z1124 70),Z4220,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u107 Z1815 107),(R Z5213 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6779,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7617,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3298 127),(R Z7658 u94 94),(R u65 Z25 65)⟩,⟨Z1161,(R Z4350 u22 22),Z1161,Z1161⟩,⟨Z1867,Z5258,Z1867,Z1867⟩,⟨(R u20 Z2648 20),(R Z6820 u94 94),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3540,(R Z7784 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1335 90),Z4688,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2049,(R Z5500 u22 22),Z2049,Z2049⟩,⟨(R Z2811 u63 63),(R Z7137 u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u16 Z577 16),Z3759,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1464 u84 84),(R (R Z4841 u8 8) u72 72),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2244 43),Z5776,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2890,(R Z7414 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4007 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u16 Z1633 16),(R Z4958 u22 22),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6442,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3099,Z7523,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,Z7696,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1182,Z4470,Z1182,Z1182⟩,⟨Z1886,Z5281,Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z6849 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3601,Z7813,(R Z348 u72 72)⟩,⟨Z1361,(R (R Z4741 u8 8) u72 72),Z1361,Z1361⟩,⟨Z2081,Z5548,Z2081,Z2081⟩,⟨Z2836,Z7198,Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3817,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1515 u94 94),(R (R Z4859 u8 8) u72 72),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2276 107),Z5809,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2971 u26 26),(R Z7444 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4034 u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1673 u94 94),Z4998,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2514 113),Z6546,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 Z3151 109),Z7558,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,(R Z7736 u94 94),(R u65 Z117 65)⟩,⟨Z1198,Z4540,Z1198,Z1198⟩,⟨(R Z1965 u6 6),Z5308,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2748,Z6872,Z2748,Z2748⟩⟩,⟨⟨(R Z483 u26 26),Z3641,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,(R (R Z4777 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5660,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7235,Z2856,Z2856⟩⟩,⟨⟨Z764,Z3848,Z764,Z764⟩,⟨Z1584,(R (R Z4877 u8 8) u72 72),Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z5854,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2993,Z7467,Z2993,Z2993⟩⟩,⟨⟨Z1070,Z4104,Z1070,Z1070⟩,⟨Z1756,Z5038,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6630,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3210 u94 94),(R Z7599 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3489,Z7768,(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1251 u72 72),Z4592,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2018,(R Z5470 u22 22),Z2018,Z2018⟩,⟨Z2775,(R Z7086 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u43 Z519 43),Z3707,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1423,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1423,Z1423⟩,⟨(R u43 Z2223 43),Z5720,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2874,Z7282,Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3879,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,(R (R Z4896 u8 8) u72 72),Z1610,Z1610⟩,⟨(R u109 Z2360 109),Z6186,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3070,Z7493,Z3070,Z3070⟩⟩,⟨⟨(R u70 Z1131 70),Z4232,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u107 Z1828 107),(R Z5218 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z6788,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3276,Z7635,Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3281,Z7644,(R u1 Z5 1)⟩,⟨(R Z1143 u94 94),Z4242,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1847,Z5225,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6796,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3498,(R Z7773 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1275 u26 26),Z4610,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2026,(R Z5479 u22 22),Z2026,Z2026⟩,⟨Z2780,(R Z7109 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z545 107),Z3715,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1436 u26 26),(R (R Z4817 u8 8) u72 72),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u107 Z2229 107),Z5738,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,Z7398,Z2879,Z2879⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z3976 u8 8) u72 72),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1615,Z4925,Z1615,Z1615⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6386,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3077,(R Z7503 u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3304,Z7663,(R u65 Z30 65)⟩,⟨Z1166,(R Z4360 u22 22),Z1166,Z1166⟩,⟨Z1875,Z5263,Z1875,Z1875⟩,⟨Z2665,(R Z6830 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z320,Z3553,(R Z7789 u94 94),Z320⟩,⟨(R u90 Z1343 90),Z4702,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2055,Z5521,Z2055,Z2055⟩,⟨(R u127 Z2818 127),(R Z7142 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z605,Z3765,Z605,Z605⟩,⟨Z1472,(R (R Z4846 u8 8) u72 72),Z1472,Z1472⟩,⟨(R u43 Z2249 43),Z5783,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2921 113),(R Z7425 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4016 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u16 Z1639 16),(R Z4963 u22 22),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2496 49),Z6474,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3104,(R Z7532 u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R Z7704 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1187,Z4484,Z1187,Z1187⟩,⟨(R u45 Z1892 45),Z5288,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R Z6854 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3614,Z7826,Z406⟩,⟨Z1382,(R (R Z4746 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2096,Z5572,Z2096,Z2096⟩,⟨Z2844,Z7211,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z659 109),Z3824,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z4864 u8 8) u72 72),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2299 45),Z5819,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2979 90),(R Z7453 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u20 Z1006 20),(R (R Z4040 u8 8) u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1678,Z5013,Z1678,Z1678⟩,⟨(R u113 Z2519 113),(R Z6578 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3176,Z7571,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,Z7744,(R u65 Z128 65)⟩,⟨(R u20 Z1208 20),Z4558,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u70 Z1979 70),(R Z5446 u22 22),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2760 u22 22),Z7041,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3656,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1408,(R (R Z4782 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2178,Z5675,Z2178,Z2178⟩,⟨Z2863,(R Z7258 u94 94),Z2863,Z2863⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3861,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1599,(R (R Z4883 u8 8) u72 72),Z1599,Z1599⟩,⟨Z2329,Z5866,Z2329,Z2329⟩,⟨(R u107 Z3033 107),Z7474,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1083,(R Z4194 u22 22),Z1083,Z1083⟩,⟨Z1779,Z5047,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6736,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 Z3246 127),(R Z7604 u94 94),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3291 127),Z7651,(R u1 Z18 1)⟩,⟨Z1151,(R Z4322 u22 22),Z1151,Z1151⟩,⟨Z1856,Z5247,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6802,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3510,(R Z7777 u94 94),(R u65 Z231 65)⟩,⟨(R u90 Z1283 90),Z4624,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2038,(R Z5486 u22 22),Z2038,Z2038⟩,⟨Z2784,Z7114,Z2784,Z2784⟩⟩,⟨⟨(R u107 Z554 107),Z3722,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1445,(R (R Z4821 u8 8) u72 72),Z1445,Z1445⟩,⟨(R u107 Z2234 107),Z5753,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2883,(R Z7402 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u20 Z941 20),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1619,Z4932,Z1619,Z1619⟩,⟨Z2435,Z6410,Z2435,Z2435⟩,⟨Z3087,Z7507,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z35,Z3308,Z7668,Z35⟩,⟨Z1175,Z4378,Z1175,Z1175⟩,⟨Z1879,Z5269,Z1879,Z1879⟩,⟨Z2675,Z6840,Z2675,Z2675⟩⟩,⟨⟨Z341,Z3572,(R Z7793 u94 94),Z341⟩,⟨(R u90 Z1353 90),Z4716,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2063,Z5537,Z2063,Z2063⟩,⟨(R u127 Z2822 127),Z7154,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z613 u80 80),Z3794,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1505,(R (R Z4851 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u107 Z2269 107),Z5791,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2937 113),Z7429,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4022 u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u16 Z1645 16),Z4974,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2507 113),Z6494,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3137 109),(R Z7536 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,Z7713,(R u65 Z71 65)⟩,⟨Z1191,Z4516,Z1191,Z1191⟩,⟨(R u109 Z1931 109),Z5299,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6863,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3619,Z7836,(R u65 Z449 65)⟩,⟨Z1388,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1388,Z1388⟩,⟨(R Z2100 u72 72),Z5581,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2849,Z7223,Z2849,Z2849⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3829,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1573,(R (R Z4869 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u45 Z2312 45),Z5830,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2985 90),(R Z7457 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u20 Z1010 20),Z4056,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5025,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6597 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3182,Z7584,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3460,Z7759,(R u20 Z161 20)⟩,⟨Z1229,Z4572,Z1229,Z1229⟩,⟨(R u70 Z1988 70),(R Z5450 u22 22),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2768,Z7068,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z498 78),Z3675,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1412,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1412,Z1412⟩,⟨Z2203,Z5699,Z2203,Z2203⟩,⟨Z2867,(R Z7263 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z787 16),Z3866,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1603,(R (R Z4887 u8 8) u72 72),Z1603,Z1603⟩,⟨(R u45 Z2334 45),(R Z5994 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7480,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z1093,Z4210,Z1093,Z1093⟩,⟨Z1784,Z5052,Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6747,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7613,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3295 127),(R Z7655 u94 94),(R u65 Z22 65)⟩,⟨Z1158,(R Z4334 u22 22),Z1158,Z1158⟩,⟨Z1863,Z5253,Z1863,Z1863⟩,⟨Z2645,(R Z6809 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3522,(R Z7781 u94 94),(R u65 Z239 65)⟩,⟨(R u90 Z1290 90),Z4676,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z2046 u111 111),(R Z5496 u22 22),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2808 u63 63),(R Z7128 u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z559,Z3739,Z559,Z559⟩,⟨(R u90 Z1452 90),(R (R Z4838 u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5764,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2887,Z7408,Z2887,Z2887⟩⟩,⟨⟨Z979,(R (R Z4003 u8 8) u72 72),Z979,Z979⟩,⟨(R u16 Z1628 16),(R Z4955 u22 22),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6426,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3094,Z7517,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,Z7687,(R u1 Z43 1)⟩,⟨Z1179,Z4404,Z1179,Z1179⟩,⟨Z1883,Z5275,Z1883,Z1883⟩,⟨(R Z2679 u84 84),Z6845,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z345,Z3578,Z7798,Z345⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4737 u8 8) u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2077,Z5545,Z2077,Z2077⟩,⟨(R u127 Z2830 127),Z7190,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z617 u80 80),Z3813,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1510,(R (R Z4855 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z5802,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2963,(R Z7435 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4030 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1660,Z4995,Z1660,Z1660⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7545,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3388,Z7728,(R u1 Z104 1)⟩,⟨Z1195,Z4532,Z1195,Z1195⟩,⟨Z1949,Z5304,Z1949,Z1949⟩,⟨Z2734,Z6869,Z2734,Z2734⟩⟩,⟨⟨Z474,Z3635,Z7848,Z474⟩,⟨Z1394,(R (R Z4774 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5654,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z7231,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z729 16),Z3843,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1578,(R (R Z4873 u8 8) u72 72),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z5844,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2990 90),Z7461,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z1065 u22 22),Z4088,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1749,Z5032,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6614,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3207 u94 94),Z7596,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3465,Z7764,(R Z189 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4580,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2006,(R Z5459 u22 22),Z2006,Z2006⟩,⟨Z2772,Z7075,Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3683,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1420,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1420,Z1420⟩,⟨(R u43 Z2211 43),Z5711,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2871,Z7275,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3875,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1607 127),(R (R Z4892 u8 8) u72 72),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u109 Z2357 109),Z6122,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3063,Z7486,Z3063,Z3063⟩⟩,⟨⟨Z1125,Z4222,Z1125,Z1125⟩,⟨(R u107 Z1818 107),(R Z5215 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,Z6781,Z2574,Z2574⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7622,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3299 127),(R Z7659 u94 94),(R u65 Z26 65)⟩,⟨Z1162,(R Z4352 u22 22),Z1162,Z1162⟩,⟨Z1869,Z5259,Z1869,Z1869⟩,⟨Z2649,Z6821,Z2649,Z2649⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3545,(R Z7785 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1336 90),Z4694,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2050,(R Z5501 u22 22),Z2050,Z2050⟩,⟨(R Z2812 u63 63),(R Z7138 u94 94),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u16 Z582 16),Z3760,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1466,(R (R Z4842 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u43 Z2245 43),Z5777,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2891,Z7415,Z2891,Z2891⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4008 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1634,(R Z4959 u22 22),Z1634,Z1634⟩,⟨(R u49 Z2490 49),Z6450,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3100,Z7525,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,(R Z7699 u94 94),(R u65 Z63 65)⟩,⟨Z1183,Z4472,Z1183,Z1183⟩,⟨Z1887,Z5282,Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R Z6850 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3602,Z7818,(R Z349 u72 72)⟩,⟨Z1362,(R (R Z4742 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2083,Z5549,Z2083,Z2083⟩,⟨Z2840,Z7199,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3818,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1516 u94 94),(R (R Z4860 u8 8) u72 72),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2277 107),Z5811,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2972 u26 26),Z7445,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4035 u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1674 u80 80) u94 94),Z4999,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2515 113),Z6554,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,Z7560,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R Z7737 u94 94),(R u65 Z118 65)⟩,⟨Z1199,Z4544,Z1199,Z1199⟩,⟨(R Z1966 u6 6),Z5310,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2751,Z6873,Z2751,Z2751⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3644,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1401,(R (R Z4778 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2155,Z5661,Z2155,Z2155⟩,⟨Z2857,Z7237,Z2857,Z2857⟩⟩,⟨⟨Z767,Z3854,Z767,Z767⟩,⟨Z1586,(R (R Z4878 u8 8) u72 72),Z1586,Z1586⟩,⟨(R u109 Z2325 109),Z5858,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,Z7468,Z2999,Z2999⟩⟩,⟨⟨Z1071,Z4106,Z1071,Z1071⟩,⟨Z1768,Z5042,Z1768,Z1768⟩,⟨(R u49 Z2531 49),Z6670,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u127 Z3239 127),(R Z7600 u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3491,(R Z7769 u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4596,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2020,(R Z5474 u22 22),Z2020,Z2020⟩,⟨Z2776,Z7094,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z522 43),Z3708,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u20 Z1430 20),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u43 Z2224 43),Z5721,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2875,Z7286,Z2875,Z2875⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3881,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1611 127),(R (R Z4898 u8 8) u72 72),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2361 109),Z6298,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3073,Z7494,Z3073,Z3073⟩⟩,⟨⟨(R u70 Z1133 70),Z4234,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1833,(R Z5219 u22 22),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6790,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3277,Z7636,Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3282,Z7647,(R u1 Z7 1)⟩,⟨Z1148,Z4244,Z1148,Z1148⟩,⟨Z1849,Z5226,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R Z6797 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3500,(R Z7774 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1276 u26 26),Z4612,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2029,(R Z5483 u22 22),Z2029,Z2029⟩,⟨Z2781,Z7110,Z2781,Z2781⟩⟩,⟨⟨(R u107 Z547 107),Z3716,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1440 90),(R (R Z4818 u8 8) u72 72),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2230 107),Z5743,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2880,Z7399,Z2880,Z2880⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z3982 u8 8) u72 72),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u127 Z1616 127),Z4928,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6394,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3078,Z7504,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3305,Z7664,(R u65 Z31 65)⟩,⟨Z1167,(R Z4362 u22 22),Z1167,Z1167⟩,⟨Z1876,Z5264,Z1876,Z1876⟩,⟨Z2666,Z6833,Z2666,Z2666⟩⟩,⟨⟨(R Z321 u8 8),Z3555,(R Z7790 u94 94),(R Z321 u8 8)⟩,⟨(R u90 Z1347 90),Z4704,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2057,Z5522,Z2057,Z2057⟩,⟨Z2819,(R Z7143 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z606,Z3769,Z606,Z606⟩,⟨Z1473,(R (R Z4847 u8 8) u72 72),Z1473,Z1473⟩,⟨(R u43 Z2250 43),Z5784,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2924 113),Z7426,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4017 u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1640,(R Z4964 u22 22),Z1640,Z1640⟩,⟨(R u49 Z2499 49),Z6478,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3105,(R Z7533 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,Z7706,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1188,Z4492,Z1188,Z1188⟩,⟨(R u109 Z1918 109),Z5289,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z6855 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3615,Z7827,(R u1 Z414 1)⟩,⟨Z1383,(R (R Z4747 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2097 u72 72),Z5577,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2846,Z7212,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z660 109),Z3825,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z4865 u8 8) u72 72),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2300 45),Z5825,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2982 90),(R Z7454 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z4042 u8 8) u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5016,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6582 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3179,Z7576,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,Z7747,(R u65 Z130 65)⟩,⟨Z1210,Z4560,Z1210,Z1210⟩,⟨(R u70 Z1982 70),(R Z5447 u22 22),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2762,(R Z7044 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z492 78),Z3671,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1409,Z1409⟩,⟨Z2179,Z5682,Z2179,Z2179⟩,⟨Z2864,(R Z7259 u94 94),Z2864,Z2864⟩⟩,⟨⟨(R Z776 u111 111),Z3862,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1600,(R (R Z4884 u8 8) u72 72),Z1600,Z1600⟩,⟨(R u45 Z2330 45),Z5869,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3035 107),Z7475,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1089,(R Z4196 u22 22),Z1089,Z1089⟩,⟨Z1780,Z5048,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6738,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 Z3250 127),Z7606,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3292 127),(R Z7652 u94 94),(R u65 Z19 65)⟩,⟨Z1152,(R Z4324 u22 22),Z1152,Z1152⟩,⟨Z1858,Z5248,Z1858,Z1858⟩,⟨Z2626,Z6803,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3517,(R Z7778 u94 94),(R u65 Z232 65)⟩,⟨(R u90 Z1284 90),Z4636,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2041,(R Z5489 u22 22),Z2041,Z2041⟩,⟨Z2786,Z7115,Z2786,Z2786⟩⟩,⟨⟨(R u107 Z556 107),Z3733,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1446,(R (R Z4822 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u107 Z2238 107),Z5758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2884,Z7403,Z2884,Z2884⟩⟩,⟨⟨(R u20 Z944 20),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1625,Z4933,Z1625,Z1625⟩,⟨(R u16 Z2455 16),(R Z6414 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3089,Z7511,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3309,Z7680,(R u1 Z37 1)⟩,⟨Z1176,Z4382,Z1176,Z1176⟩,⟨Z1880,Z5271,Z1880,Z1880⟩,⟨(R Z2676 u84 84),Z6842,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z342,Z3574,(R Z7794 u94 94),Z342⟩,⟨(R (R u90 Z1354 90) u94 94),Z4724,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2066,Z5542,Z2066,Z2066⟩,⟨Z2823,Z7159,Z2823,Z2823⟩⟩,⟨⟨(R Z614 u80 80),Z3795,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1506,(R (R Z4852 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z5792,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2942,Z7430,Z2942,Z2942⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4024 u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1647,Z4975,Z1647,Z1647⟩,⟨(R u113 Z2508 113),Z6506,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3139 109),(R Z7537 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z7718,Z88⟩,⟨Z1192,Z4518,Z1192,Z1192⟩,⟨Z1939,Z5300,Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z6864,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,Z3620,Z7842,Z455⟩,⟨Z1390,(R (R Z4770 u8 8) u72 72),Z1390,Z1390⟩,⟨(R Z2101 u72 72),Z5582,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2850,Z7227,Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3830,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1574,(R (R Z4870 u8 8) u72 72),Z1574,Z1574⟩,⟨(R u109 Z2314 109),Z5833,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2987 90),(R Z7458 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1042,Z4076,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5026,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6598 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3184,(R Z7588 u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z176,Z3462,Z7761,Z176⟩,⟨Z1231,Z4574,Z1231,Z1231⟩,⟨(R u70 Z1989 70),(R Z5451 u22 22),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2769,Z7070,Z2769,Z2769⟩⟩,⟨⟨(R u90 Z501 90),Z3677,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1413,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1413,Z1413⟩,⟨Z2204,Z5700,Z2204,Z2204⟩,⟨Z2868,(R Z7264 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z796 16),Z3868,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1604,(R (R Z4889 u8 8) u72 72),Z1604,Z1604⟩,⟨(R u45 Z2335 45),Z6006,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7482,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z1094,Z4214,Z1094,Z1094⟩,⟨(R u43 Z1789 43),(R Z5210 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z6755 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7614,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3296 127),(R Z7656 u94 94),(R u65 Z23 65)⟩,⟨Z1159,(R Z4340 u22 22),Z1159,Z1159⟩,⟨Z1864,Z5254,Z1864,Z1864⟩,⟨(R u20 Z2646 20),Z6812,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3524,(R Z7782 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1293,Z4680,Z1293,Z1293⟩,⟨(R Z2047 u111 111),(R Z5497 u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2809 u63 63),Z7130,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,⟨(R u90 Z1455 90),(R (R Z4839 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2242,Z5765,Z2242,Z2242⟩,⟨Z2888,Z7410,Z2888,Z2888⟩⟩,⟨⟨Z980,(R (R Z4004 u8 8) u72 72),Z980,Z980⟩,⟨(R u16 Z1631 16),(R Z4956 u22 22),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6430,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3096,Z7521,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z7691,(R u1 Z44 1)⟩,⟨Z1180,Z4414,Z1180,Z1180⟩,⟨Z1884,Z5277,Z1884,Z1884⟩,⟨(R Z2680 u84 84),Z6847,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z346,Z3582,Z7803,Z346⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4739 u8 8) u72 72),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2078,Z5546,Z2078,Z2078⟩,⟨(R u127 Z2831 127),(R Z7193 u94 94),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z618,Z3814,Z618,Z618⟩,⟨(R Z1513 u94 94),(R (R Z4856 u8 8) u72 72),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2274 107),Z5803,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2968 u26 26),Z7436,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4031 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1669,Z4996,Z1669,Z1669⟩,⟨(R u113 Z2512 113),Z6522,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7547,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3412,(R Z7733 u94 94),(R u65 Z115 65)⟩,⟨Z1196,Z4534,Z1196,Z1196⟩,⟨Z1955,Z5305,Z1955,Z1955⟩,⟨Z2736,Z6870,Z2736,Z2736⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3637,Z7851,(R (R Z480 u14 14) u26 26)⟩,⟨Z1395,(R (R Z4775 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5658,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2854,Z7233,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z732 16),Z3845,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1580,(R (R Z4874 u8 8) u72 72),Z1580,Z1580⟩,⟨(R u109 Z2322 109),Z5845,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2991 90),Z7462,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z1067 u22 22),Z4100,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1754,Z5034,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6625,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3208 u94 94),(R Z7597 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3473,Z7765,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1249 u84 84),Z4582,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2012,(R Z5460 u22 22),Z2012,Z2012⟩,⟨Z2773,Z7083,Z2773,Z2773⟩⟩,⟨⟨(R u90 Z505 90),Z3684,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u20 Z1421 20),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u43 Z2213 43),Z5714,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,Z7277,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3876,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1608 127),(R (R Z4894 u8 8) u72 72),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2358 109),(R Z6134 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3065,Z7488,Z3065,Z3065⟩⟩,⟨⟨(R u70 Z1127 70),Z4224,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u107 Z1819 107),(R Z5216 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R Z6784 u94 94),Z2575,Z2575⟩,⟨Z3264,Z7628,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3300 127),Z7660,(R u65 Z27 65)⟩,⟨Z1163,(R Z4354 u22 22),Z1163,Z1163⟩,⟨Z1870,Z5260,Z1870,Z1870⟩,⟨Z2659,Z6823,Z2659,Z2659⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3546,(R Z7786 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1337 90),Z4696,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2051,(R Z5503 u22 22),Z2051,Z2051⟩,⟨(R u127 Z2815 127),(R Z7139 u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z589,Z3761,Z589,Z589⟩,⟨Z1467,(R (R Z4843 u8 8) u72 72),Z1467,Z1467⟩,⟨(R u43 Z2246 43),Z5779,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2892,Z7416,Z2892,Z2892⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4010 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u16 Z1635 16),(R Z4960 u22 22),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2491 49),Z6454,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3101,Z7526,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3324,(R Z7700 u94 94),(R u65 Z64 65)⟩,⟨Z1184,Z4476,Z1184,Z1184⟩,⟨Z1888,Z5283,Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R Z6851 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3603,Z7822,(R Z350 u72 72)⟩,⟨Z1365,(R (R Z4743 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2086,Z5554,Z2086,Z2086⟩,⟨Z2841,Z7201,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3820,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1517 u94 94),(R (R Z4861 u8 8) u72 72),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2278 107),Z5812,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2973,Z7447,Z2973,Z2973⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4036 u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5003,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2516 113),Z6558,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3169,Z7562,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3418,(R Z7738 u94 94),(R u65 Z125 65)⟩,⟨Z1200,Z4546,Z1200,Z1200⟩,⟨(R Z1967 u6 6),(R Z5443 u22 22),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2756 u22 22),Z6875,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3652,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1403,(R (R Z4779 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2175,Z5664,Z2175,Z2175⟩,⟨Z2858,(R Z7248 u94 94),Z2858,Z2858⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3858,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1589,(R (R Z4879 u8 8) u72 72),Z1589,Z1589⟩,⟨(R u109 Z2326 109),Z5860,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3009 43),Z7470,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1072,Z4108,Z1072,Z1072⟩,⟨Z1772,Z5043,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6674,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u127 Z3241 127),(R Z7601 u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨Z194,Z3493,(R Z7770 u94 94),Z194⟩,⟨(R (R Z1253 u72 72) u84 84),Z4600,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2021,(R Z5475 u22 22),Z2021,Z2021⟩,⟨Z2777,Z7095,Z2777,Z2777⟩⟩,⟨⟨(R u43 Z531 43),Z3710,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u20 Z1431 20),(R (R Z4814 u8 8) u72 72),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u43 Z2225 43),Z5722,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2876,Z7287,Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3895 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1612,(R (R Z4899 u8 8) u72 72),Z1612,Z1612⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6314 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3074,Z7496,Z3074,Z3074⟩⟩,⟨⟨Z1134,Z4236,Z1134,Z1134⟩,⟨Z1837,(R Z5220 u22 22),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6792,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3278,Z7638,Z3278,Z3278⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35573 ok35573)
