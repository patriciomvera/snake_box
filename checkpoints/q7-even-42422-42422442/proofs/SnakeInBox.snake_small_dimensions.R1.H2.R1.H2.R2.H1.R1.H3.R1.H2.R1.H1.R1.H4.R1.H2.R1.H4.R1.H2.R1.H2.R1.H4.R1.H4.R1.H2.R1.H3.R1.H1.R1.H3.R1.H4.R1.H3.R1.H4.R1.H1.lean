import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s36654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13724904574675183108148) (lf 882802294725836848) (lf 57349)) (node (lf 3959676955) (lf 3408255) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 918844286689706056) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777865) (lf 1071984268823871592) (lf 1777865) (lf 1777865))) (node (node (lf 40133852209157) (lf 17248919773) (lf 1153035864822644772) (lf 40133852209157)) (node (lf 10847144904496058220550) (lf 878304192522305566) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 950357387305697292) (lf 13893165191) (lf 13893165191)) (node (lf 827459) (lf 7674593206973476683784) (lf 827459) (lf 827459))) (node (node (lf 918828891447050372) (lf 3178773) (lf 1153052359242137662) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 8855247882485865283600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 116010289201200) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 7010510422517748121612) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7674638256168252850316) (lf 3424585) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8929061900174174208146) (lf 123157382692916) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132506252353681) (lf 1004417077522071594) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735783) (lf 792721505279934484) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1204359) (lf 16443547829) (lf 1071961175657136190) (lf 1204359)) (node (lf 105014166282391) (lf 878304191582781456) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672799) (lf 8265069198701746569292) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 6493884492663606050824) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432581) (lf 141304358985919) (lf 8707800042780114944038) (lf 84122371432581)) (node (lf 57727112241161) (lf 131954482970736) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 122606285078542) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 9002812823478508863496) (lf 1925315) (lf 1925315))) (node (node (lf 10671497359) (lf 3195173) (lf 1153052362329145452) (lf 10671497359)) (node (lf 16040419495) (lf 109961363914776) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644899552838074382) (lf 134155385176180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638012073) (lf 1153029266142167052) (lf 15638012073) (lf 15638012073))) (node (node (lf 10182981059645083369476) (lf 3424599) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322573477) (lf 131953878499386) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 1004410480854859824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 7674638249566820237332) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630618117) (lf 16577896681) (lf 140753327358060) (lf 4630618117)) (node (lf 123156108083344) (lf 1080971123154092056) (lf 123156108083344) (lf 123156108083344)) (node (lf 581699) (lf 950352988990685192) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 720657313366704136) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885787659) (lf 2105569) (lf 9002812845468741419056) (lf 2885787659)) (node (lf 15637749925) (lf 954875284275494988) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443753096) (lf 1062972117136277518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 8781713103371979554824) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898505) (lf 3326251) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703081) (lf 113260301500446) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 1062965521542905892) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 1071944681774759950) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 3228003) (lf 3691192343) (lf 3691192343)) (node (lf 12282388631) (lf 139651802185806) (lf 12282388631) (lf 12282388631)) (node (lf 581655) (lf 1044951123972915250) (lf 581655) (lf 581655)) (node (lf 132507192107185) (lf 747687708834709540) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1006706695) (lf 8523833459) (lf 8707655926492527198244) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 13691543628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 1098994316682887176) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 1098966279136378888) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1206973497100812292) (lf 3211529) (lf 9003056039848619868208) (lf 1206973497100812292)) (node (lf 129205167038635) (lf 113259361976336) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551661581) (lf 950367283447365652) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 792721504743063564) (lf 7449927719) (lf 7449927719))) (node (node (lf 97317584773263) (lf 3244349) (lf 97317584773263) (lf 97317584773263)) (node (lf 32439284441139) (lf 12081004596) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858316945) (lf 1044957720237375526) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057627309) (lf 7674647253467540111374) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261056275853262856) (lf 3375473) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1499289) (lf 9371765731446508404766) (lf 1499289) (lf 1499289)) (node (lf 2023575) (lf 140752455188542) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014896) (lf 882796797167697958) (lf 9445818464107210014896) (lf 9445818464107210014896))))) (node (node (node (node (lf 90119) (lf 16443662549) (lf 1071953479075741744) (lf 90119)) (node (lf 12550627475) (lf 3539327) (lf 12550627475) (lf 12550627475)) (node (lf 483381) (lf 1144027566593523790) (lf 483381) (lf 483381)) (node (lf 761931) (lf 140753059340392) (lf 761931) (lf 761931))) (node (node (lf 40134926082057) (lf 140754267570396) (lf 8781713118765142343716) (lf 40134926082057)) (node (lf 11342766215) (lf 1080971123556745246) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 950367282910494732) (lf 57729796874309) (lf 57729796874309)) (node (lf 876611) (lf 1153012773199069192) (lf 876611) (lf 876611))) (node (node (lf 43432789794827) (lf 3375385) (lf 8781713136357328388164) (lf 43432789794827)) (node (lf 11879669927) (lf 7600977371862391160848) (lf 11879669927) (lf 11879669927)) (node (lf 8707800064226900869260) (lf 116011228725310) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145191) (lf 7010555458514021908492) (lf 16175145191) (lf 16175145191))) (node (node (lf 1543675923) (lf 3375437) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 109963377180726) (lf 3557187605) (lf 3557187605)) (node (lf 8855446076609906966672) (lf 1062972119015325738) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114734831) (lf 936836693356052500) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1335435) (lf 8523800679) (lf 1044942876427747396) (lf 1335435)) (node (lf 8191210140627843104910) (lf 1080971122617221136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 8855446074954330406990) (lf 12819325087) (lf 12819325087)) (node (lf 1826971) (lf 8781280757807751200776) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111941) (lf 9445881521099734106334) (lf 1153049059096592422) (lf 110512261111941)) (node (lf 57727649128457) (lf 954870335600754742) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 1004393985898496014) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 1153025967338799112) (lf 1597603) (lf 1597603))) (node (node (lf 113810124955787) (lf 3326245) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819161231) (lf 123155503644696) (lf 12819161231) (lf 12819161231)) (node (lf 8191291231262545068174) (lf 1004393987374891044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315742763) (lf 1153052355886694412) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136283283) (lf 3391835) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154581) (lf 116561655005256) (lf 16443154581) (lf 16443154581)) (node (lf 134704470204565) (lf 1062965522348212272) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 9002812830075578630164) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 9463472261) (lf 2023657) (lf 6494001601647080685604) (lf 9463472261)) (node (lf 417827) (lf 11275624488) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 950357387037261832) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 1153002877594271752) (lf 1810645) (lf 1810645))) (node (node (lf 5033517067) (lf 3187075) (lf 7674728336952530599984) (lf 5033517067)) (node (lf 15637749897) (lf 1144030866671910996) (lf 15637749897) (lf 15637749897)) (node (lf 15772262603) (lf 140751649488910) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 6051171644292049518604) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398541) (lf 3309873) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686313) (lf 139648580960286) (lf 11879686313) (lf 11879686313)) (node (lf 62127843418185) (lf 140752454975524) (lf 62127843418185) (lf 62127843418185)) (node (lf 1639370194860933196) (lf 6493992582353198022670) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10268893319) (lf 3211625) (lf 10268893319) (lf 10268893319)) (node (lf 16577454263) (lf 131956428636256) (lf 16577454263) (lf 16577454263)) (node (lf 1827033) (lf 140751649783858) (lf 1827033) (lf 1827033)) (node (lf 141303419363537) (lf 855774099891798052) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 9597689991) (lf 2056427) (lf 7010564478907416199204) (lf 9597689991)) (node (lf 99517145063557) (lf 14228676692) (lf 99517145063557) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 1004380791624548364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457315920) (lf 6493992579054663139336) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1207006482650996740) (lf 3178765) (lf 1153051258790969392) (lf 1207006482650996740)) (node (lf 97318390292645) (lf 139647641436176) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1044957719029415956) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 1044923083876270092) (lf 15638257863) (lf 15638257863))) (node (node (lf 97316510998665) (lf 3440961) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031319405306755432466) (lf 13691617356) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353743) (lf 1071979318001647654) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906480301) (lf 7674728318260832927758) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268893333) (lf 3506545) (lf 10268893333) (lf 10268893333)) (node (lf 1384601) (lf 7822230227550390878248) (lf 1384601) (lf 1384601)) (node (lf 5973385289) (lf 1062972120760156228) (lf 5973385289) (lf 5973385289)) (node (lf 9445818463007429755056) (lf 1071947981517602854) (lf 9445818463007429755056) (lf 9445818463007429755056))))) (node (node (node (node (lf 548883) (lf 134706483601589) (lf 936846589766008882) (lf 548883)) (node (lf 10551960965571011592206) (lf 10939924496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228341791) (lf 9371783759039157452854) (lf 4228341791) (lf 4228341791)) (node (lf 679963) (lf 1099008065611399276) (lf 679963) (lf 679963))) (node (node (lf 79791760605869319544422404) (lf 2089087) (lf 8560054953404329705510) (lf 79791760605869319544422404)) (node (lf 15503515783) (lf 878304193193394216) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877828) (lf 1071979316256817164) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 7010555456314998652936) (lf 1990885) (lf 1990885))) (node (node (lf 9961593097067841052682) (lf 3490073) (lf 9003056057440805912656) (lf 9961593097067841052682)) (node (lf 12819243175) (lf 8855364976076177129488) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 116012436684880) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 8781442889593360089100) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403094675) (lf 3408207) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 123157516910646) (lf 3557072917) (lf 3557072917)) (node (lf 1745107) (lf 1099000916034355242) (lf 1745107) (lf 1745107)) (node (lf 16040943823) (lf 6493992585651732906004) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 7158066364012550996100) (lf 2023655) (lf 1071971071261786192) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 878288798956634136) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325175) (lf 950340894362599432) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 6124958618387998687240) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 9408965512754617893054) (lf 8560226092389193351210) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 954865386523361338) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311039013001) (lf 950357387439915022) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892706439) (lf 3260711) (lf 13892706439) (lf 13892706439)) (node (lf 855780697633505422) (lf 8855355973274968883224) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 1004399484933111844) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 738678309348737038) (lf 15906726091) (lf 15906726091))) (node (node (lf 810731505810817156) (lf 3408225) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680295) (lf 113263388508236) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 1099000916437008432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 8781587009179482718228) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 10000375941) (lf 16443580633) (lf 8781397866791225835556) (lf 10000375941)) (node (lf 1466531) (lf 12080930868) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 936823494854443016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778319) (lf 792721504474628104) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3252619) (lf 1153029268558086192) (lf 13624254603)) (node (lf 1342130966965346338) (lf 86871082516496) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15772246155) (lf 950349691261059092) (lf 15772246155) (lf 15772246155)) (node (lf 16443547845) (lf 7010402336126691033100) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605734408) (lf 3277107) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16174686377) (lf 102265856147496) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418129) (lf 1004399485067329574) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906726093) (lf 1153011674090078222) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671546503) (lf 3244397) (lf 10671546503) (lf 10671546503)) (node (lf 100617327796375) (lf 6862945487022662680606) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728711) (lf 1044951124778221630) (lf 1728711) (lf 1728711)) (node (lf 132507057856689) (lf 1062939682751217700) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 10134610055) (lf 17114816699) (lf 9002866882067200196644) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 16107724912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 122606285062156) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191888) (lf 7674584199774221926408) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 95117487743109) (lf 3293453) (lf 8781713126461723738162) (lf 95117487743109)) (node (lf 130303739125925) (lf 7527028265980833103888) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 1098994317488193556) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911015) (lf 140748226920460) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559501) (lf 3178821) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213615283) (lf 16107536496) (lf 133603213615283) (lf 133603213615283)) (node (lf 132505178579145) (lf 950356289807319082) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438324303) (lf 9002947934765865107470) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805780629) (lf 3309941) (lf 10805780629) (lf 10805780629)) (node (lf 4228341803) (lf 9371783751342576058408) (lf 4228341803) (lf 4228341803)) (node (lf 5973286937) (lf 1044951125986181200) (lf 5973286937) (lf 5973286937)) (node (lf 16577896691) (lf 801734202898137130) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204357) (lf 16443547861) (lf 140749435043890) (lf 1204357)) (node (lf 88521357615255) (lf 878294295977984016) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 8265096210403906191418) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608356753915930) (lf 140753462091886) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92918464454791) (lf 14093884494345342271550) (lf 9002803832771928522790) (lf 92918464454791)) (node (lf 22542605918217) (lf 109964250415176) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 950340894765252622) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 8781442887394336833544) (lf 1990887) (lf 1990887))) (node (node (lf 9731956875) (lf 3473695) (lf 8781713156148537688168) (lf 9731956875)) (node (lf 16040583345) (lf 11543969816) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465414) (lf 129756533358700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108474212521) (lf 7674701295563557027852) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170917) (lf 112162668904506) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 1004400585250062384) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 9002749779680795328532) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 2483101701) (lf 17114783975) (lf 1071984265401319528) (lf 2483101701)) (node (lf 1008894837821472912) (lf 878301993096364056) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 516145) (lf 950349690455752712) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 7674485120582419595272) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399558) (lf 17249067249) (lf 1153051258388316202) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 927851487487967304) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 1004410478573158414) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693637) (lf 1153035862943596552) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 3195179) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176731336846) (lf 100066161770526) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523155985) (lf 950367284521107492) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943787) (lf 855771899660582926) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087049461892) (lf 3514795) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512780695877238806) (lf 139651667968076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729111) (lf 1004407182454145074) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 8781713109969049321492) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 13221666949) (lf 2105561) (lf 6567833613938326896676) (lf 13221666949)) (node (lf 10773132748219717271556) (lf 12483584058) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125907840344261) (lf 1044951121154342920) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 936836692550746120) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3350935) (lf 9002947953457562779696) (lf 11476885643)) (node (lf 12550774955) (lf 100065222246416) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 950356288330924052) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 9002677717688710758412) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059469) (lf 3506487) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030833297) (lf 116559507521576) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192721) (lf 950367284655325222) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823949) (lf 7231916388498450808846) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (node (lf 12282405017) (lf 918828892587393054) (lf 12282405017) (lf 12282405017)) (node (lf 2023647) (lf 1071972722542493758) (lf 2023647) (lf 2023647)) (node (lf 141303419314385) (lf 765703206855852070) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 13356032135) (lf 17249034477) (lf 1153029267752779812) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 107213927727134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 950352989259120652) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397715736690848) (lf 1153011673687425032) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 774698310208405636) (lf 3293455) (lf 8707800055974254477374) (lf 774698310208405636)) (node (lf 130304007577741) (lf 810742500590780432) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 116009618112550) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908841) (lf 7674584201973245181964) (lf 1908841) (lf 1908841))) (node (node (lf 114910844690577) (lf 3342661) (lf 114910844690577) (lf 114910844690577)) (node (lf 133603213598867) (lf 109963242962996) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178579089) (lf 1004407181917274154) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503584177088541573198) (lf 8781713106670514438158) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14563942553) (lf 3219847) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 1080962878159061044) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 140751650029648) (lf 14564368537) (lf 14564368537)) (node (lf 16846315699) (lf 1071950180540858410) (lf 16846315699) (lf 16846315699)))))) (node (node (node (node (node (lf 90117) (lf 13724904574675183108148) (lf 936845490254381104) (lf 90117)) (node (lf 10671579283) (lf 3441023) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078618) (lf 1144024268058640456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 1071984269629177960) (lf 14564270233) (lf 14564270233))) (node (node (lf 22541666230281) (lf 16443613405) (lf 8781695104366632828964) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 900827138461597726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 1004400582834143244) (lf 15503777927) (lf 15503777927)) (node (lf 876647) (lf 8560036922513145774088) (lf 876647) (lf 876647))) (node (node (lf 918828891648401540) (lf 3227925) (lf 1153055657777070142) (lf 918828891648401540)) (node (lf 1062946280693907596) (lf 6863008529720864587792) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306960629901) (lf 122607358967856) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282128667113555558440) (lf 8707610877302113878028) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7674638256168252850312) (lf 3457353) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8929061901273685835922) (lf 131953475846196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609906966728) (lf 1044951123436044330) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058063) (lf 801728704534691860) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 1335431) (lf 16443416757) (lf 1098982773421408318) (lf 1335431)) (node (lf 105014166282383) (lf 900827137522073616) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325111) (lf 8855365009061525962828) (lf 12819325111) (lf 12819325111)) (node (lf 1810587) (lf 7010393326728413020168) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454789) (lf 141304358953199) (lf 8781587019075087368230) (lf 92918464454789)) (node (lf 26940786647049) (lf 1080962874132160564) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 950349690858405902) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925283) (lf 1153019370268934152) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3227941) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819193999) (lf 112160387203096) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967751) (lf 17181597856) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855486620552901755048) (lf 8781587004781436207116) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981059645284720644) (lf 3473751) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702322573461) (lf 139650460008506) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 1004417077924724784) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 8560081965106489327636) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2483200005) (lf 2023669) (lf 140753461575790) (lf 2483200005)) (node (lf 303139) (lf 1144021517937393688) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1004396184519131144) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 6493920521460625080328) (lf 15101305037) (lf 15101305037))) (node (node (lf 5033271307) (lf 17248952545) (lf 1153019372953288752) (lf 5033271307)) (node (lf 128104447385737) (lf 1080976073842098252) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 1071972719321268238) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 1153051256106614792) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398543) (lf 3178801) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695639569) (lf 116558836432926) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412305) (lf 1071972720797663268) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429734148749317144652) (lf 1098966279539032078) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3691241495) (lf 3309923) (lf 3691241495) (lf 3691241495)) (node (lf 16577388723) (lf 123159530176596) (lf 16577388723) (lf 16577388723)) (node (lf 974871) (lf 1062965522482430002) (lf 974871) (lf 974871)) (node (lf 141303419363561) (lf 765702107344224292) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2617319431) (lf 8523833403) (lf 8781442902787499622436) (lf 2617319431)) (node (lf 99517413531813) (lf 13691805772) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 1099000913752653832) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 140748226887688) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887797105876965343236) (lf 3227913) (lf 1153049059767681072) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 116557896908816) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 1004410478975811604) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 801728703997820940) (lf 6912794663) (lf 6912794663))) (node (node (lf 114909770817679) (lf 3277117) (lf 114909770817679) (lf 114909770817679)) (node (lf 63225610018867) (lf 12215222326) (lf 63225610018867) (lf 63225610018867)) (node (lf 123709085573321) (lf 1062965521677123622) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676941) (lf 9002812826777043746830) (lf 15906676941) (lf 15906676941))) (node (node (lf 1261056275853246472) (lf 3441009) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12148088985) (lf 9371783745845017919518) (lf 12148088985) (lf 12148088985)) (node (lf 9076798002143725928598) (lf 950373883738456132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8892402629997261095088) (lf 936839992696242214) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 155655) (lf 16443662517) (lf 1098975076840013872) (lf 155655)) (node (lf 12550627467) (lf 107212584542232) (lf 12550627467) (lf 12550627467)) (node (lf 21206876212) (lf 8855274923874838855732) (lf 21206876212) (lf 21206876212)) (node (lf 1007709) (lf 140753059438696) (lf 1007709) (lf 1007709))) (node (node (lf 79790579942186610048679940) (lf 140754267504860) (lf 1153051257985663012) (lf 79790579942186610048679940)) (node (lf 15503532199) (lf 1144021518340046878) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 1004410478438940684) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 7674611221371986198536) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794823) (lf 3408153) (lf 1153051260133146692) (lf 43432789794823)) (node (lf 12819243179) (lf 8265060158517142978576) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898132620) (lf 122608298491966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 7231916387398939181068) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812111379) (lf 3391821) (lf 1812111379) (lf 1812111379)) (node (lf 7852171315) (lf 112162400469046) (lf 7852171315) (lf 7852171315)) (node (lf 8855446076609906933904) (lf 1071972721200316458) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194319) (lf 1044923084413141012) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1597579) (lf 8523800631) (lf 140750643003460) (lf 1597579)) (node (lf 8191210140627843072142) (lf 1144021517400522768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 950336496316022792) (lf 17114325179) (lf 17114325179)) (node (lf 1728715) (lf 1152998479547695112) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 9445881521099733975230) (lf 1153019372550635562) (lf 110511187435657)) (node (lf 11342766245) (lf 1144021519950659638) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906181) (lf 950352989393338382) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 7674728314962298044424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892706443) (lf 3162407) (lf 13892706443) (lf 13892706443)) (node (lf 16040583335) (lf 131951596797976) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297806) (lf 950352990869733412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960491) (lf 720657313769357326) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 3539291) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 1062972119417978928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 1153019371074240532) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 10000343173) (lf 17248985321) (lf 7010510435711887654948) (lf 10000343173)) (node (lf 1351843) (lf 13087604776) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 950363984107126792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810637) (lf 738678308946083848) (lf 1810637) (lf 1810637))) (node (node (lf 9597722763) (lf 3195139) (lf 8560172052492199690288) (lf 9597722763)) (node (lf 8560081976655523119240) (lf 1144037463741677664) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 140752454795278) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 6124958620587021942796) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398537) (lf 3162419) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686289) (lf 11544100904) (lf 11879686289) (lf 11879686289)) (node (lf 44535388905489) (lf 950352991003951142) (lf 44535388905489) (lf 44535388905489)) (node (lf 1639371844329701452) (lf 7231862345302922264590) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 12282175639) (lf 3342697) (lf 12282175639) (lf 12282175639)) (node (lf 12282290327) (lf 139653010145376) (lf 12282290327) (lf 12282290327)) (node (lf 1777863) (lf 140752455090226) (lf 1777863) (lf 1777863)) (node (lf 141303419363505) (lf 882795697656070180) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 10134560903) (lf 2056379) (lf 9002812838871671652388) (lf 10134560903)) (node (lf 99517413499013) (lf 15033720928) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 950340894631034892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474257) (lf 6567779555349635563528) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95117487743115) (lf 3195149) (lf 1153052358302613552) (lf 95117487743115)) (node (lf 97318390292621) (lf 6862900443329807499280) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 1062965520469164052) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257831) (lf 1062937482385784844) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697043081) (lf 3506497) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619602099) (lf 13825835086) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573265) (lf 1098994318696153126) (lf 123709085573265) (lf 123709085573265)) (node (lf 8855504637150434525356) (lf 8781532962685419290638) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805780631) (lf 3178869) (lf 10805780631) (lf 10805780631)) (node (lf 100067639099544) (lf 8855247895680004816936) (lf 100067639099544) (lf 100067639099544)) (node (lf 5973385241) (lf 1071972722945146948) (lf 5973385241) (lf 5973385241)) (node (lf 1990771) (lf 1098969579281874982) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2007269) (lf 1044932980823097394) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 9664225296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341883) (lf 9371873831031705026614) (lf 8523341883) (lf 8523341883)) (node (lf 1007691) (lf 1099008066416705644) (lf 1007691) (lf 1007691))) (node (node (lf 79791760605869320014209030) (lf 14093884496544902529118) (lf 7674638259462424887334) (lf 79791760605869320014209030)) (node (lf 8486322021408760414342) (lf 900827139132686376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 1098994316951322636) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 7231916385199915925512) (lf 1876163) (lf 1876163))) (node (node (lf 9961593097067841052678) (lf 3522841) (lf 8781713142954398154832) (lf 9961593097067841052678)) (node (lf 11879637135) (lf 8855446040869469945872) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806735) (lf 122609506451536) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789388457) (lf 9002803818478277361676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013707411) (lf 3440975) (lf 12013707411) (lf 12013707411)) (node (lf 7852171301) (lf 131953610063926) (lf 7852171301) (lf 7852171301)) (node (lf 1728707) (lf 140751649718314) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 6567779561946705330196) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1089541) (lf 2023607) (lf 1098992669026058320) (lf 1089541)) (node (lf 123705863954577) (lf 878294296514854936) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551833759) (lf 1004384089891045384) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 6493893499862860808200) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 2105599) (lf 8707800044979138199594) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 1080971125435793466) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 1004400582968360974) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258181) (lf 8707800026287440527368) (lf 7047258181) (lf 7047258181))) (node (node (lf 13892837519) (lf 3309863) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731369638) (lf 92369580261406) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 950357388916310052) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726059) (lf 765699907113009166) (lf 15906726059) (lf 15906726059))) (node (node (lf 954846693886673028) (lf 3440993) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437260579116744491030) (lf 116561923440716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 140751649767472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 1153035863748902932) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 11074117765) (lf 2007273) (lf 1153012775078117412) (lf 11074117765)) (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 950373879711924232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1040479) (lf 801728703729385480) (lf 1040479) (lf 1040479))) (node (node (lf 10403045515) (lf 3285391) (lf 8560226095687728234544) (lf 10403045515)) (node (lf 1342130965958639626) (lf 92368640737296) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8634004080183119200394) (lf 950350790772703252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547813) (lf 7674485122781442850828) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724190736521) (lf 3309875) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686353) (lf 109962437656616) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 950357389050527782) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 7231871352502177021966) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282224791) (lf 3260781) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418983) (lf 9371702681051725103134) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023635) (lf 1044957721847988286) (lf 2023635) (lf 2023635)) (node (lf 141303419347153) (lf 1071946882005975076) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11208351879) (lf 16846315707) (lf 1153025969217847332) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 17046986878) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302198343) (lf 1004392886252634124) (lf 5302198343) (lf 5302198343)) (node (lf 8302034753247350751392) (lf 8560027915313891016712) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112709673787525) (lf 3326221) (lf 1153055656971763762) (lf 112709673787525)) (node (lf 130303739125901) (lf 7600815242275805528080) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301381) (lf 140751649538068) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781927) (lf 6125057699778824273932) (lf 16577781927) (lf 16577781927))) (node (node (lf 97317584773257) (lf 3227973) (lf 97317584773257) (lf 97317584773257)) (node (lf 133602810945683) (lf 17047060606) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912724066449) (lf 1004399485335765034) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438291535) (lf 1153035863346249742) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268876937) (lf 3252619) (lf 10268876937) (lf 10268876937)) (node (lf 3959840811) (lf 8265060171711282511912) (lf 3959840811) (lf 3959840811)) (node (lf 15101272277) (lf 1062965524495695952) (lf 15101272277) (lf 15101272277)) (node (lf 16846332147) (lf 855777398426681386) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1335429) (lf 16443547829) (lf 936853186835775550) (lf 1335429)) (node (lf 88521357615247) (lf 94567664214032) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148511) (lf 7600977402648716738632) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 5239505895649074839560) (lf 1827037) (lf 1827037))) (node (node (lf 110510650499207) (lf 115457101795695841518534718) (lf 1153018272770555942) (lf 110510650499207)) (node (lf 57727112241189) (lf 112161730093132) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1004384090293698574) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 9002803816279254106120) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431691) (lf 3490079) (lf 1153051262549065832) (lf 113809185431691)) (node (lf 16040468623) (lf 98966247473176) (lf 16040468623) (lf 16040468623)) (node (lf 100948774286038799349235726) (lf 129757338665068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145161) (lf 9002866868873060663308) (lf 16175145161) (lf 16175145161))) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 12148170901) (lf 113262180548666) (lf 12148170901) (lf 12148170901)) (node (lf 64327135043605) (lf 950363986791481392) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 1153011674492731412) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 4630585349) (lf 17114783927) (lf 1099005863165591656) (lf 4630585349)) (node (lf 123156108132504) (lf 900827138058944536) (lf 123156108132504) (lf 123156108132504)) (node (lf 21475344432) (lf 1004392885984198664) (lf 21475344432) (lf 21475344432)) (node (lf 6510321749) (lf 8781289765007005958152) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793767399556) (lf 17249067233) (lf 1153052357899960362) (lf 7379454317793767399556)) (node (lf 11879653541) (lf 954873085252239432) (lf 11879653541) (lf 11879653541)) (node (lf 8560226109437932765320) (lf 1004417075643023374) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693605) (lf 8781695088973470040072) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854093) (lf 3244331) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176328683662) (lf 102265185058846) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412361) (lf 950373881590972452) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846250155) (lf 882793497424855054) (lf 16846250155) (lf 16846250155))) (node (node (lf 954862087250813060) (lf 3539297) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544503480342) (lf 116562057658446) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974931) (lf 950367285460631602) (lf 974931) (lf 974931)) (node (lf 132507192107241) (lf 1153051256911921172) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221798021) (lf 1908953) (lf 7231916400593078714404) (lf 13221798021)) (node (lf 10773348927599102173218) (lf 13087752250) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 112713432342661) (lf 1044957718224109576) (lf 112713432342661) (lf 112713432342661)) (node (lf 2089183) (lf 1044923083607834632) (lf 2089183) (lf 2089183))) (node (node (lf 13624500363) (lf 3449251) (lf 1153035865627951152) (lf 13624500363)) (node (lf 11611234443) (lf 102264245534736) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1004399483859370004) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 738678309214519308) (lf 7449944167) (lf 7449944167))) (node (node (lf 88520417992841) (lf 3522871) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030800529) (lf 123156577386536) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858317001) (lf 1004410480183771174) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057823917) (lf 7674638246268285353998) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261021641035644936) (lf 3211631) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499317) (lf 1144008873956327454) (lf 1499317) (lf 1499317)) (node (lf 1826967) (lf 1071979319612260414) (lf 1826967) (lf 1826967)) (node (lf 141303419314353) (lf 792724804620124198) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 7305658333200028598407) (lf 16846332141) (lf 8560226089090658467876) (lf 7305658333200028598407)) (node (lf 1368103) (lf 878300893987373086) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1004396184787566604) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 6272640657369000624136) (lf 843877) (lf 843877))) (node (node (lf 918813498284261508) (lf 3375377) (lf 8781587032269226901566) (lf 918813498284261508)) (node (lf 130303739076749) (lf 918828891647868944) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 122606687879206) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454227497) (lf 8560027917512914272268) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 6493974569610265067656) (lf 3342663) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 6863008549520194945170) (lf 112162266251316) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353737) (lf 950367284923760682) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735787) (lf 1153051256509267982) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 102816351084699) (lf 1144013272942362676) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 140752455336016) (lf 15101272265) (lf 15101272265)) (node (lf 9224480056519836713138) (lf 140748898172970) (lf 9224480056519836713138) (lf 9224480056519836713138)))))) (node (node (node (node (node (lf 155653) (lf 1675403389523623988) (lf 1044931881311469616) (lf 155653)) (node (lf 10671579275) (lf 3473791) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998013082) (lf 1080976072298594380) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777817) (lf 1099005866588143720) (lf 1777817) (lf 1777817))) (node (node (lf 40133852274697) (lf 1153058959936815324) (lf 9003056033251550101540) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 918841536971112478) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 950363984375562252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942183) (lf 8707610875103090622472) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3277077) (lf 8781587035567761784900) (lf 1171471)) (node (lf 1062944631225090188) (lf 9371765723749927010320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 116010423418930) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960348811304) (lf 1153012773467504652) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7674638256168252833928) (lf 3490121) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1044957720505810986) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194343) (lf 855771900063236116) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1597575) (lf 2023543) (lf 140750240350270) (lf 1597575)) (node (lf 8191075032088930599054) (lf 918841536031588368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309471) (lf 8855446073854818779212) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827019) (lf 7231754255613330292744) (lf 1827019) (lf 1827019))) (node (node (lf 110510650499205) (lf 141304358953151) (lf 1153035864956862502) (lf 110510650499205)) (node (lf 57727649128485) (lf 1144021519816441908) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311039013061) (lf 1004392886386851854) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990851) (lf 7674701293364533772296) (lf 1990851) (lf 1990851))) (node (node (lf 13892722831) (lf 3260709) (lf 13892722831) (lf 13892722831)) (node (lf 16040583339) (lf 113259898847256) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 17181696160) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 1153035863212032012) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148056213) (lf 112163608428616) (lf 12148056213) (lf 12148056213)) (node (lf 134704738771093) (lf 1044951123838697520) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913489) (lf 1153018271562596372) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630683653) (lf 17249001705) (lf 140753864228980) (lf 4630683653)) (node (lf 319523) (lf 10940039198) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 950356287525617672) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 7674512142180183867400) (lf 1843421) (lf 1843421))) (node (node (lf 2885804043) (lf 17248952545) (lf 7674701315354766327856) (lf 2885804043)) (node (lf 11879653513) (lf 1144026468625399884) (lf 11879653513) (lf 11879653513)) (node (lf 5302231115) (lf 1071979316391034894) (lf 5302231115) (lf 5302231115)) (node (lf 16443580645) (lf 1153052355618258952) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 3211569) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583703057) (lf 123155906297886) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 1071979317867429924) (lf 62127843434513) (lf 62127843434513)) (node (lf 1639371844329750628) (lf 140748226936846) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10268893331) (lf 3342691) (lf 10268893331) (lf 10268893331)) (node (lf 12819292327) (lf 131955623329876) (lf 12819292327) (lf 12819292327)) (node (lf 103367511432038938879508502) (lf 1071972721737187378) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 792723705108496420) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2617368583) (lf 2089211) (lf 9002803831672416895012) (lf 2617368583)) (node (lf 95119098552453) (lf 13826023502) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311429) (lf 140751649439752) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348696) (lf 6125057697579801018376) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1207006482650996746) (lf 3260681) (lf 8781713125362212110384) (lf 1207006482650996746)) (node (lf 15772115115) (lf 123154966773776) (lf 15772115115) (lf 15772115115)) (node (lf 100344237589254090412032012) (lf 950373880517230612) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 855771899526365196) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559503) (lf 3350935) (lf 114910844559503) (lf 114910844559503)) (node (lf 92484965266054652776169490) (lf 12483657786) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132505178595529) (lf 1062972118746890278) (lf 132505178595529) (lf 132505178595529)) (node (lf 15906676909) (lf 7674701296663068655630) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954929301) (lf 3457393) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482921) (lf 9371873817837565493278) (lf 1482921) (lf 1482921)) (node (lf 1777753) (lf 1044951125180874820) (lf 1777753) (lf 1777753)) (node (lf 9445818464107209818288) (lf 1044926383753330726) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 548871) (lf 16443662549) (lf 140749300826160) (lf 548871)) (node (lf 837756402512576650) (lf 107212987195422) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 8855337974269622157364) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 1071986467847127148) (lf 761883) (lf 761883))) (node (node (lf 79791760533807327459983364) (lf 137455329968348) (lf 1153052357497307172) (lf 79791760533807327459983364)) (node (lf 12282290311) (lf 878300894658461736) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 1044957718492545036) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 8560054936911655288840) (lf 1892581) (lf 1892581))) (node (node (lf 9961376916589078724614) (lf 3424537) (lf 8707908152260916215888) (lf 9961376916589078724614)) (node (lf 11879669903) (lf 8855355968876922372112) (lf 11879669903) (lf 11879669903)) (node (lf 8707854107422429315212) (lf 116011631378500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257833) (lf 7674638245168773726220) (lf 15638257833) (lf 15638257833))) (node (node (lf 3422724115) (lf 3457357) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 113261912113206) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855446076609772716176) (lf 1071979318270083114) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773485263) (lf 1098966279941685268) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1335443) (lf 2023667) (lf 1044949473497514064) (lf 1335443)) (node (lf 8191210140077751713934) (lf 10939990040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 1004379691844468744) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 720654014831771656) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 9445881521099197104318) (lf 1153025969620500522) (lf 110512261177481)) (node (lf 128104447402149) (lf 900827140340645946) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 1004396184921784334) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 9002893888271801679880) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 3211559) (lf 10671480967) (lf 10671480967)) (node (lf 16040386703) (lf 139648178307096) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 1004396186398179364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960235) (lf 7674512145478718750734) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 131954818023496) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8117540287063797563540) (lf 1071979318672736304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 1153025968144105492) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11074084997) (lf 17248985305) (lf 7674593222366639472676) (lf 11074084997)) (node (lf 1368227) (lf 1409187) (lf 1368227) (lf 1368227)) (node (lf 55530505183301) (lf 1004407179635572744) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 747685508200841224) (lf 1826911) (lf 1826911))) (node (node (lf 10403029131) (lf 3219847) (lf 8707746005082144538672) (lf 10403029131)) (node (lf 1400875) (lf 1144046259834699888) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 116009215361044) (lf 15772278987) (lf 15772278987)) (node (lf 15906676933) (lf 6272532573176966791180) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605750796) (lf 3195187) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16174686381) (lf 98967321215016) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 1004396186532397094) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177963) (lf 7674584203072756809742) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671546515) (lf 3178861) (lf 10671546515) (lf 10671546515)) (node (lf 16577388711) (lf 139654083887216) (lf 16577388711) (lf 16577388711)) (node (lf 2023641) (lf 1004410481794383934) (lf 2023641) (lf 2023641)) (node (lf 141303419347177) (lf 936838893184614436) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 11208302727) (lf 17114816755) (lf 1153019372147982372) (lf 11208302727)) (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 1004384090159480844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890896033) (lf 7010501413119470108680) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112709673787531) (lf 3244301) (lf 9002866889763781591090) (lf 112709673787531)) (node (lf 130304007577771) (lf 9371657637358869921808) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1062972117538930708) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 1071944681640542220) (lf 16577847527) (lf 16577847527))) (node (node (lf 97317584773261) (lf 3522881) (lf 97317584773261) (lf 97317584773261)) (node (lf 133602945179827) (lf 14228488276) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178595473) (lf 140751649685542) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 1153029266276384782) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 3228021) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 6863008542915004121128) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1099000917779185732) (lf 6510288969) (lf 6510288969)) (node (lf 8255348851) (lf 140748629737510) (lf 8255348851) (lf 8255348851))))) (node (node (node (node (lf 1106053) (lf 2007253) (lf 1071954578587369522) (lf 1106053)) (node (lf 10551960982613777399822) (lf 13087408144) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 8265069188806141919290) (lf 4228309023) (lf 4228309023)) (node (lf 614427) (lf 140753327775852) (lf 614427) (lf 614427))) (node (node (lf 79791760605869320014209028) (lf 14093884496544902398014) (lf 8560081975002093977638) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 918841537642201128) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 1099000914021089292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 7674638242969750470664) (lf 1876131) (lf 1876131))) (node (node (lf 9961593097067773902854) (lf 3359007) (lf 1153051260938453072) (lf 9961593097067773902854)) (node (lf 16040468647) (lf 86871619387416) (lf 16040468647) (lf 16040468647)) (node (lf 61028197556239) (lf 127557510103144) (lf 61028197556239) (lf 61028197556239)) (node (lf 15638241481) (lf 1153018271025725452) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3457359) (lf 12013723795) (lf 12013723795)) (node (lf 7852171285) (lf 139650191573046) (lf 7852171285) (lf 7852171285)) (node (lf 1990867) (lf 140752455024682) (lf 1990867) (lf 1990867)) (node (lf 17114718439) (lf 7010501419716539875348) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 872488965) (lf 17114783987) (lf 140751448309840) (lf 872488965)) (node (lf 123705863905425) (lf 107213927677976) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325151) (lf 116009215262728) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 7010402333927667777544) (lf 2056347) (lf 2056347))) (node (node (lf 7379454313395251101828) (lf 17249067249) (lf 8781587021274110623786) (lf 7379454313395251101828)) (node (lf 11342766217) (lf 1144021520219095098) (lf 11342766217) (lf 11342766217)) (node (lf 128107668906121) (lf 950363984509779982) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258149) (lf 8781587002582412951560) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600770206283894702214) (lf 3326247) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071953479747289230) (lf 11544018974) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 950363985986175012) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846282987) (lf 792721504877281294) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087250813074) (lf 3473761) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578662) (lf 123158993305676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729159) (lf 140752455073840) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 9003056024455457079316) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 13221601413) (lf 2007257) (lf 8560054952304818077732) (lf 13221601413)) (node (lf 55528894308389) (lf 12215148598) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943859833552900) (lf 936823495659749384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778271) (lf 855771899257929736) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3293443) (lf 8707800048277673082928) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 11543904272) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 950352989795991572) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 8781289767206029213708) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417992845) (lf 3359031) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318390276241) (lf 112161460944936) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750363153) (lf 950363986120392742) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307900154029) (lf 7674611224670521081870) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159239) (lf 3309933) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 810742501530304542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 1062965523287736382) (lf 1728663) (lf 1728663)) (node (lf 141303419347121) (lf 1098968479770247204) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13355835527) (lf 16846250171) (lf 7674728330355460833316) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 17047249022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302181895) (lf 950350790235832332) (lf 5302181895) (lf 5302181895)) (node (lf 9445746397716005191840) (lf 8781388844198808289288) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 112711552868493) (lf 3162383) (lf 1153029269497610302) (lf 112711552868493)) (node (lf 97318390243469) (lf 8264898028930557345808) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 116009483894820) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 6493992581253686394892) (lf 15503777959) (lf 15503777959))) (node (node (lf 114909770817673) (lf 3260741) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816619585683) (lf 100067638165556) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353741) (lf 950357389318963242) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584177088541573222) (lf 8781695092272004923406) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14563877013) (lf 3449251) (lf 14563877013) (lf 14563877013)) (node (lf 8254873643) (lf 8265069178910537269288) (lf 8254873643) (lf 8254873643)) (node (lf 14564368585) (lf 1062972121565462608) (lf 14564368585) (lf 14564368585)) (node (lf 16443662515) (lf 936842191719497770) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597573) (lf 16443416757) (lf 1044939577892864062) (lf 1597573)) (node (lf 105014166282395) (lf 878300893047848976) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705591) (lf 8265060189303468556360) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 720652915320127496) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370119) (lf 141304358985975) (lf 8560145025396877279270) (lf 110511187370119)) (node (lf 26940786663433) (lf 112163273670732) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 87970460360718) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 1153018270757289992) (lf 1892515) (lf 1892515))) (node (node (lf 9731956871) (lf 3522847) (lf 1153052362060709992) (lf 9731956871)) (node (lf 12819194023) (lf 100065759117336) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465358) (lf 130856044986478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145129) (lf 1153025967607234572) (lf 16175145129) (lf 16175145129))) (node (node (lf 46732801155093) (lf 3473749) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154611) (lf 116560715481146) (lf 16443154611) (lf 16443154611)) (node (lf 102762974726248130400632900) (lf 1004407182319927344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 1153012774004375572) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1409392645) (lf 16577781943) (lf 140753058922600) (lf 1409392645)) (node (lf 123156108132496) (lf 918841536568459288) (lf 123156108132496) (lf 123156108132496)) (node (lf 1597507) (lf 950350789967396872) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 9002650693891923230728) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 141304358904033) (lf 7674647272159237783600) (lf 1138699)) (node (lf 97318121808009) (lf 1144024269602144328) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262138234951729288) (lf 1044951121556996110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564549) (lf 9003056017858387312648) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 3260715) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 109961766567966) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1044951123033391140) (lf 62127843434569) (lf 62127843434569)) (node (lf 15772246187) (lf 936836692953399310) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 3162467) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 123159127523406) (lf 12819292339) (lf 12819292339)) (node (lf 778263) (lf 1004410480989077554) (lf 778263) (lf 778263)) (node (lf 141303419363565) (lf 1153052356423565332) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 7231862348606289805445) (lf 1153056760913527000) (lf 7674638258362913259556) (lf 7231862348606289805445)) (node (lf 10773348921001831055364) (lf 13423108168) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377215173) (lf 1062972116733624328) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 1062937482117349384) (lf 1826975) (lf 1826975))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 8707908134668730171440) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 109960827043856) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 950357387842568212) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274535) (lf 747685508469276684) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316511015049) (lf 3178813) (lf 97316511015049) (lf 97316511015049)) (node (lf 1080961228892078224) (lf 131952670539816) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709085573325) (lf 1004417077253636134) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177933) (lf 8560081961807954444302) (lf 16175177933) (lf 16175177933))) (node (node (lf 10330573011789929414664) (lf 3285391) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282306713) (lf 6863008537417445982238) (lf 12282306713) (lf 12282306713)) (node (lf 2023623) (lf 1099000917376532542) (lf 2023623) (lf 2023623)) (node (lf 132506789224625) (lf 801732003874881574) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1122313) (lf 17248985325) (lf 8707800041680603316260) (lf 1122313)) (node (lf 10846928731713944436742) (lf 819744752982736926) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512007) (lf 950356287794053132) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 6494001586253917896712) (lf 876645) (lf 876645))) (node (node (lf 7527046280383705464964) (lf 3457297) (lf 1153049060707205182) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1080958478233501712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306960629957) (lf 116009886548010) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129453998121) (lf 8707601870102859120652) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674566190327676371080) (lf 3375433) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929061901273753084066) (lf 113261777895476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085524113) (lf 1004410480452206634) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192090831) (lf 738678309751390228) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 918836590108311610) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843417) (lf 1062977069569114216) (lf 1843417) (lf 1843417)) (node (lf 2007157) (lf 801737501433020464) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 548869) (lf 2007283) (lf 1062946279820984368) (lf 548869)) (node (lf 12550660251) (lf 3506559) (lf 12550660251) (lf 12550660251)) (node (lf 1126002723126591642) (lf 1144026467081896012) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761939) (lf 1099005867393450088) (lf 761939) (lf 761939))) (node (node (lf 40134926016521) (lf 140754267570412) (lf 1153049058962374692) (lf 40134926016521)) (node (lf 12282306727) (lf 954870333990141982) (lf 12282306727) (lf 12282306727)) (node (lf 1646665) (lf 1004407179904008204) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 8781397851398063046664) (lf 942187) (lf 942187))) (node (node (lf 43432789811215) (lf 3293461) (lf 1153035866970128452) (lf 43432789811215)) (node (lf 1062946280693858444) (lf 9371783738148436525072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8117504253868195217548) (lf 122607493185586) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282160193960214593576) (lf 7674611223571009454092) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1204243) (lf 3539273) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 102266795671606) (lf 3557187621) (lf 3557187621)) (node (lf 8855378520966094717072) (lf 1062965521945559082) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735759) (lf 882793497827508244) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 1204363) (lf 8523800691) (lf 936856485370658884) (lf 1204363)) (node (lf 8191210140627843104918) (lf 1008913528579162128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866551) (lf 8265096221399022469198) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056415) (lf 7674476113383164837896) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370117) (lf 141304358887615) (lf 8781695105466144456742) (lf 110511187370117)) (node (lf 57727112224777) (lf 900827140072210486) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 950350790370050062) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 8560145008904202862600) (lf 1990819) (lf 1990819))) (node (node (lf 10671480971) (lf 3309861) (lf 10671480971) (lf 10671480971)) (node (lf 16040419471) (lf 116558433779736) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 950350791846445092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976939) (lf 8781713105571002810380) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443154597) (lf 113263120072776) (lf 16443154597) (lf 16443154597)) (node (lf 121510330671253) (lf 1044957720908464176) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 7010564470111323176980) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4630814725) (lf 2105591) (lf 6272640672762163413028) (lf 4630814725)) (node (lf 352291) (lf 13087522846) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1004399483054063624) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 8559955857719852957704) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885902347) (lf 3162371) (lf 1153025970023153712) (lf 2885902347)) (node (lf 15637815465) (lf 1080980471888609364) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1099000914155307022) (lf 13893214411) (lf 13893214411)) (node (lf 15638241477) (lf 720654015100207116) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3244337) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369155862660448272) (lf 131951999451166) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750395977) (lf 140751649669156) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148749317144652) (lf 6125057700878335901710) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671562903) (lf 3178857) (lf 10671562903) (lf 10671562903)) (node (lf 12819292311) (lf 139652204838996) (lf 12819292311) (lf 12819292311)) (node (lf 1777875) (lf 1071979318806954034) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 801730904363253796) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4765048839) (lf 2056435) (lf 1153018272636338212) (lf 4765048839)) (node (lf 125905692598437) (lf 14228414548) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 140752454746120) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348688) (lf 6272631650169745866760) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1207006482449645572) (lf 3293449) (lf 9003074054247129382960) (lf 1207006482449645572)) (node (lf 8633913990596238000266) (lf 131951059927056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947084) (lf 1044951121959649300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 936836692819181580) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520417976457) (lf 3375425) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031319406406334308386) (lf 13423181896) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858284177) (lf 1071972720931880998) (lf 114912858284177) (lf 114912858284177)) (node (lf 130307497500845) (lf 1153025967741452302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482905) (lf 8265096195010743402526) (lf 1482905) (lf 1482905)) (node (lf 6510288981) (lf 1062965523690389572) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464106941382832) (lf 1062940782262845478) (lf 9445818464106941382832) (lf 9445818464106941382832))))) (node (node (node (node (lf 155659) (lf 16443662517) (lf 855781796473192498) (lf 155659)) (node (lf 1302559) (lf 107213658325027) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 7600896327959819272246) (lf 4228341815) (lf 4228341815)) (node (lf 1007699) (lf 1071986468652433516) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605864921497911300) (lf 140753864851676) (lf 1153055656032239652) (lf 79791760605864921497911300)) (node (lf 15503646887) (lf 837761900606865448) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 1071972719187050508) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 6567833598545164107784) (lf 1925349) (lf 1925349))) (node (node (lf 9961593089371192508422) (lf 3473689) (lf 8781695128555888640080) (lf 9961593089371192508422)) (node (lf 16040468651) (lf 8265069165716397735952) (lf 16040468651) (lf 16040468651)) (node (lf 8707854109071898083468) (lf 122608701145156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608430249) (lf 8707655913298387664908) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 3359055) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 116560447045686) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 1098994318964588586) (lf 696403) (lf 696403)) (node (lf 17114718443) (lf 140748226986004) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1597587) (lf 2089207) (lf 1062963872007028816) (lf 1597587)) (node (lf 88521357598865) (lf 13087473688) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819292319) (lf 1004380791356112904) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 6051171642093026263048) (lf 1728667) (lf 1728667))) (node (node (lf 110512261243017) (lf 9445881518900173848766) (lf 1153029268155433002) (lf 110512261243017)) (node (lf 11879653543) (lf 918841538850160698) (lf 11879653543) (lf 11879653543)) (node (lf 128106595131529) (lf 1004399483456716814) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 1153029265873731592) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955783) (lf 3227943) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040583311) (lf 819749700382408728) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 950356289404665892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846266603) (lf 9002677718788222386190) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283269) (lf 3375457) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 139651399532616) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1098994319367241776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 1153029266679037972) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13221568645) (lf 2105589) (lf 8560036937906308562980) (lf 13221568645)) (node (lf 1400995) (lf 1597612) (lf 1400995) (lf 1400995)) (node (lf 55531042054213) (lf 950367282642059272) (lf 55531042054213) (lf 55531042054213)) (node (lf 794719) (lf 765699906710355976) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3227907) (lf 9002893910262034235440) (lf 11476770955)) (node (lf 1342104577679573002) (lf 83572547584016) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13893197963) (lf 122606285127700) (lf 13893197963) (lf 13893197963)) (node (lf 15906676901) (lf 6493893502061884063756) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605750792) (lf 3227955) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879653521) (lf 100066832859176) (lf 11879653521) (lf 11879653521)) (node (lf 53331750395921) (lf 950356289538883622) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873069) (lf 8781388847497343172622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282159251) (lf 3195245) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 6715371534432717832222) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 1004417078864248894) (lf 1777815) (lf 1777815)) (node (lf 132507057856721) (lf 1044925284241702948) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13355786375) (lf 17114816747) (lf 8560145024297365651492) (lf 13355786375)) (node (lf 125906229436549) (lf 16107462768) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 116009215295500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345375905) (lf 7231862342004387381256) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112711552835723) (lf 3260685) (lf 1153025970157371442) (lf 112711552835723)) (node (lf 95119232770189) (lf 6862945479326081286160) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1071972719723921428) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 1098966279404814348) (lf 16040911047) (lf 16040911047))) (node (node (lf 114909770817677) (lf 3547567) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816485367955) (lf 15033794656) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085556937) (lf 140752454991910) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574799) (lf 8781587005880947834894) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520954912905) (lf 3277173) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341811) (lf 7600896320263237877800) (lf 4228341811) (lf 4228341811)) (node (lf 6510288921) (lf 140751649931332) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 792727003643379754) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1138821) (lf 2007221) (lf 1098976176351641650) (lf 1138821)) (node (lf 10551960982613777367054) (lf 878288798419763216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341879) (lf 9371873833230728282170) (lf 8523341879) (lf 8523341879)) (node (lf 1007643) (lf 1099009165123027054) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432583) (lf 14093884496544365527102) (lf 8707655927592038826022) (lf 84122371432583)) (node (lf 26940786663461) (lf 1144021519011135528) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 140752454778892) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 8560081958509419560968) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 3440927) (lf 1153055658985029712) (lf 87420906365067)) (node (lf 12819243151) (lf 92369177608216) (lf 12819243151) (lf 12819243151)) (node (lf 61028197523471) (lf 127558315409512) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638241449) (lf 9002812825677532119052) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013756563) (lf 3539279) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 109963645616186) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 950357389721616432) (lf 1728659) (lf 1728659)) (node (lf 16040911055) (lf 8560027921910960783380) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1409359877) (lf 16577880247) (lf 1062977066146562152) (lf 1409359877)) (node (lf 88521290481808) (lf 878300893584719896) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196298398) (lf 122606285029384) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9224371956932425629850) (lf 7231763262812585050120) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454317793297612932) (lf 17249067233) (lf 1153035865225297962) (lf 7379454317793297612932)) (node (lf 15637749927) (lf 918844288233209928) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 1004407180038225934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852630117) (lf 9002947931467330224136) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 1071961176731369614) (lf 98966650126366) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434573) (lf 1004407181514620964) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943819) (lf 801728704132038670) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230218758660702340) (lf 3490145) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 131955086458956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974937) (lf 950363986925699122) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 1153049057888632852) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 11074183301) (lf 2105577) (lf 1153014974101405732) (lf 11074183301)) (node (lf 55528088969221) (lf 13087719478) (lf 55528088969221) (lf 55528088969221)) (node (lf 117111747322053) (lf 1004417075240370184) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 882793497022201864) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3318163) (lf 8781587024572645507120) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 98965710602256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 42336231399437) (lf 1004396185324437524) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074085041038983332) (lf 1152999579327774732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97316511015053) (lf 3424567) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030833321) (lf 113260972589096) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843385361) (lf 1004407181648838694) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177957) (lf 7010555459613533536270) (lf 16175177957) (lf 16175177957))) (node (node (lf 6715326495144419672198) (lf 3342701) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405033) (lf 837764099294576670) (lf 12282405033) (lf 12282405033)) (node (lf 1827015) (lf 1062972120357503038) (lf 1827015) (lf 1827015)) (node (lf 132507057660081) (lf 140748495519780) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208417415) (lf 17249034485) (lf 8781532974780047196196) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 878294296917508126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1004393985764278284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005126304) (lf 9002749773083725561864) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112711552835717) (lf 3244303) (lf 8560226103384309628990) (lf 112711552835717)) (node (lf 130304007577765) (lf 8855193839290336739344) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 122606553661476) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 7231862344203410636812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844559497) (lf 3293509) (lf 114910844559497) (lf 114910844559497)) (node (lf 133603213631667) (lf 102266661453876) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556881) (lf 950363986388828202) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503521126143666995278) (lf 1153049057485979662) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10805780617) (lf 3187075) (lf 10805780617) (lf 10805780617)) (node (lf 105015911276715) (lf 819754099771097140) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777877) (lf 1071979320820219984) (lf 1777877) (lf 1777877)) (node (lf 16577880243) (lf 1044928582776586282) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1138823) (lf 16443547861) (lf 1062953976402378814) (lf 1138823)) (node (lf 88521357582479) (lf 878301992559493136) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705567) (lf 8265069196502723313736) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810635) (lf 6051162634893771505672) (lf 1810635) (lf 1810635))) (node (node (lf 110512261111943) (lf 141304358985967) (lf 8560226090190170095654) (lf 110512261111943)) (node (lf 57727649128487) (lf 131952938975299) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035271) (lf 116009215311886) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 7674647250169005228040) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431687) (lf 3178789) (lf 9003083094431732973676) (lf 113809185431687)) (node (lf 11476983951) (lf 102264782405656) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929432590) (lf 130856850292846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789159081) (lf 8781532961585907662860) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10182836929063844724740) (lf 3359063) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 123157785346106) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 950367285326413872) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 1153014973027663892) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2483134469) (lf 17249001717) (lf 1071986464424575084) (lf 2483134469)) (node (lf 1008894837821472912) (lf 954870333587488792) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 1152999579059339272) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 2105585) (lf 8560090987698906873904) (lf 1006739467)) (node (lf 11342749833) (lf 927853686511222860) (lf 11342749833) (lf 11342749833)) (node (lf 8560262142083443769480) (lf 1044957718626762766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564517) (lf 1153049057083326472) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854089) (lf 3309867) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288670225) (lf 112160789856286) (lf 3288670225) (lf 3288670225)) (node (lf 44535523123217) (lf 1044957720103157796) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224444023324234301610) (lf 1044923084010487822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080579607) (lf 3195235) (lf 2080579607) (lf 2080579607)) (node (lf 12282388647) (lf 131955220676686) (lf 12282388647) (lf 12282388647)) (node (lf 974919) (lf 950373882530496562) (lf 974919) (lf 974919)) (node (lf 132507192107217) (lf 1153055654958497812) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1105927) (lf 2056315) (lf 8560081973902582349860) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 13423370312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 1071979315988381704) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 1071944681372106760) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3178761) (lf 8781695110963702595632) (lf 1155085)) (node (lf 102815948431499) (lf 112159850332176) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132458639373) (lf 950363984912433172) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927751) (lf 765699906978791436) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697059465) (lf 3195197) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 139649252048936) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 1044951123167608870) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177901) (lf 1153018271159943182) (lf 16175177901) (lf 16175177901))) (node (node (lf 1261056275853262868) (lf 3342703) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1499305) (lf 7600878300367170224158) (lf 1499305) (lf 1499305)) (node (lf 1630359) (lf 140751649882174) (lf 1630359) (lf 1630359)) (node (lf 141303419117745) (lf 855775199403425830) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 40134925950983) (lf 17248985309) (lf 8781587017975575740452) (lf 40134925950983)) (node (lf 10847144912192706764834) (lf 878301993499017246) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503843527) (lf 1004399483322499084) (lf 15503843527) (lf 15503843527)) (node (lf 942181) (lf 7010510420318724866056) (lf 942181) (lf 942181))) (node (node (lf 918828891648401546) (lf 3522833) (lf 1153051259730493502) (lf 918828891648401546)) (node (lf 1062946280693907620) (lf 1144008873016803344) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793800333) (lf 122606956314666) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160193960349040680) (lf 8781388846397831544844) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7674638247921714299016) (lf 3408201) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 116560312827956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178546321) (lf 950373881993625642) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194347) (lf 747685509006147604) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080595987) (lf 3383707) (lf 2080595987) (lf 2080595987)) (node (lf 855786745484361882) (lf 1144016571477246010) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272217) (lf 1062977070374420584) (lf 15101272217) (lf 15101272217)) (node (lf 1675403390463279156) (lf 855780696961564720) (lf 1675403390463279156) (lf 1675403390463279156)))))))
set_option maxRecDepth 524288 in
private def p36654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f474591c704ee00cc0298e27018213848bc919305a9471e1b18b311d6e470c8de8e8b1d661adc8be8e950d923ac43d6913d139a232449b91baa38b092c02d86d504ed470e7598385049646141388eab00a6389c28484e116d12bee5988eb71d660e148be8e9504961c9c3948eb51d1646f48c282711d56014c7138509064e138457d51bd870a092c1c583951d3e391402b819304ee1a4416c838096633acc1c2917d04961b4c1398277003200cc029805b00ae389c75585091c8a46f459887291d160e2474f82d9231146f675991d11d292cc675986b909c210fc1c2917d04961d1c4e888d112e611540ce83891d3e1fd41bf8853109e0f843f48b3086c7470c74f91cb06c60bc48be8e9505823ac475987ad0d5e0aac74086dd052a46f413f91bfa38e24aa8ded17d1d2a0b047588eb30f5a1abc1558e810dba0a541d88ea5238a23244958323138b0a040328e3886c7472c1608eb105563a0436e91c31d3e0a5474591bd23760d8c49c88cd125a0a0400691bf1d661abc4e251bfa3863a7c1c591bf1d6d472e8e18e9f2396015c1c48e44a397470c74f8385049609e4369838b1d6d24be468892e938b473439489410d1623644e251c983e239628e1c3850496470c7228057239609e4348912303260e148e451cd8e520b428e5d1c31c8a064c02b8295070a092c8e58e8b239a0aac16091bd1d023ac41d791bb0dba448c49c893b0d4a1fac3fa8873119a234475b892d13821ac41409173001a017c71c868b00621cac1058eb5065e10128e9c72f0e6218da8e8c7ad239f3ac44258eb8a39b472c8e18e4503260e14125837b075e46f674582952379472e8e18e450326015c1c2824b05b20dec8e4c3dd0361471e46491c5938e1bfa8e1c3951d6e47064278eb8a37f21f475c51bd85560b047408eb10dba09fc49688cd127246ee8dc82d11c4e1ca417d8eb2a3730304167518784fe1b6437091790d563ad4270872d1d6545f68be9186a36f24b48dac9f9127146ce4a589f713d5234e4698950a363464c4ae51af8faa3ae28d6d19311d146ae221805b0daa11aa8d4c3171c71469e221805b0daa11b2483c24504fd235e46b8906a34b24ac13f519393ee24da8c5c92d13f22532287c16d1cb11426287861f0a1145f612582f705ea0ba47598e271d16462c8be8eab0daa464c1a48276a347132c2855199844608da8c9d17d1d561b5417b8eb305ea389c1748e8b231603043948385232639148ca8e9f07423adc35b8e45007a03043948c53233246863a4919f81ce46764ea919b935a23c28ccc44309aa11ac23785f5232f19242d75195807a110c060824707e6063416a8937119223a448080e7034213542cc846ea3270e143948247073e0eac74f8eb707e61adc3f782d5126e23244f587fea2fb0bd471382e91d16030417b8eb30e52091c35c84e122fa464c74f83f305aa24dc46489cd0e91464e020843f073e0e847228eb70b36039c22a919191da463e4f98972a2fb0bd4713804105ee3acc27086b9087e0ba4745918b01821ca4123824b069209dc34886d31d6e1d244e689d11192234449b897305aa11541f683f30b363a7c8be8e44a3170304394824704960064019805b04d6015c7558e45087e1ae427080e711d223b446488d1126e25cc16a845507da0fcc2cd8e9f1d6e46263fa8380a30f0aec12591851d56462401980571c8a462c139838507320e9c74f8eb7049206343f7859b0342461c480518b80ae39140298e270066006421f824b0d221ab436486cf0da609bc7588eb31d6e13842cd845512e225cc46488d1125626f4476918b1d16463606080e6a3170c3c18683091d6a38e474087270db60194122868b050a1fbc1d7837f1d3d462615d91851d56092c1388275070a0e941cc83a70d5a391474f8eb7031a166c12487ef100627ac8c3c8c912960da41f983ef1d160c2c75251858496016c36a8274a30727448c0c9f3124545fe35d804304c145f60c98380a2f710e4752517991d2039a8bbc37b06fa0064348827895f7389c19e8e3902fe04ec57d51758c8217cc3395173848e0194140517193fe24528b7c6cd110945b673883911c893e5e1c983951f2d45ae03186dd05013ab621f804708aa114475684890b363912756ceb709123ab28b4c0db0c6d459e06b86369307279c4c151658cae17ec2be86729ce70a7c14b8e72a2c7195c2ae84c70a51458632c914aa2bf033c17580f89b4312ac24d85e2990f36846cf85e2990b321464385e2a2bb1cd43cd515b880e21d643a88730d55456689c822d0983081401844bb8982172c25d4737888616a4368846e8e6b1cdc39a8636a2af26c4383c9fb13351c16383867b0e09139626284e4a2ab133c2975153906220b443486aa8b7b170c2de8894a2a3196423c84c70ab614a28a7c86b229b0b64202514b88f214b28a4c6570ade190c338514790d622328a2c4c70a09450e1938404a28324544ff8908a27f2254200c91b1372281a1ffc4010c6a0ffa89ec7290e8944ee36d872b0eed44e60e6820304591d463a887630d5544de3a987650d5544d61038226a267103c1b0c361076d44c632785e70c761992897c1c3042544b675a8eb30f463a52895c64f0ab217bc33451298bde1982893c0cd01a218da892c24707e20b42891c19306fd3bde121825c9c4b3bdc01f80391c493bde77b80351cdd) (ReplayFast.packedGroup 6 0x2534745824b0e521cac7598eb50d9e2a7a8eec32f1545472e12382d1059e1a1c004800f0502462c1b44a9f84f20cbc0298a9ea377091c49589370502002416948eb93f223aa89ec013007a391257cc3f111a30cbc752400d95f2234474f800d004e005c4a68e811d16091c0c4829504960b041cc8eb104f21b74348827f075e0dfa580c7491d652be64688e9f001a02f400b894d1d16091c125892d119a24e416987291d661b3c1cc827891a302f44a68e8b048e234449688cd12720fcc16748d1817a2c040068017129a45f47408e8b048e062414a83631d2a092c13f828122e60ebc1d8800b1c723a9409382c1065e3ac475a87a70e560b4c49c893b119a23444ed894f0eea224421b83ed06d244f43f782790da63ada006ce8103122be44a6917d001a3a7c8dd893b11a2253c49c88cd13b624b449b88c9138e3a04745824703120a541b18e9504fe0a048b983af0762002c71c8ea5024e0b041978eb11d6a1e9c3958775112210dc1f683690cfe1bfa8ddc94d1d16091c1f991ba801b02f44a6917d1d023a2c1238189052a2c040068eb306061ca406582d31c7224ec4979172801b2c040c4826304ce02f40158027002e25347408e8b048e0a541258c5318ae2fe413f828122e60ebc0068e3906f60dfc06b80d307da21cc20287eb0fea18dc167832f1d6e24ec75a88d10e56270434586bd1d56126c628c64908dd2fe60c48263129a3a2c123824b125a233449c91bb07da0fc41bd83bd1d492c06740818915f31b741608eb095471cac75a48c7918e004a54fce2706c645f474a8e3902fe04ec57c4a1b8412100a4a6d17d1d2a46f40c482ab1d0209141608eb122fa3a5475a87a71546098c1d383991d6e3a7c35887ef129a1ccc75987e3153e2faa4a6c94d07323a7c1f78ea5074a39140c6818904c60fb41608eb105563a0436e8245052a45f474a824b05ce26ac19180bd019e24b471c817f1c4e2334032813b143600f44658012954706241608eb122fa3a5475a87a7129a0fb41b1824b15462fe43f186cf0e6609e400b82e6954706241608eb122fa3a5475a87a7129a0d8c17882ef1d661f8c7138aa31d3e0fbc75283231c7205fc09d8b0095470d8c0c482c11d6245f474a87a715461abc1f682ab1d020914125843917d63a943f583bd06f9302e3fa8eb6929b06244a68e9f0732472c1608eb122fa3a5475a87a706c6314417882d90fc6302a628c94d1d3e0e6462851cba2fa3a548dec32522f525360c4829505563a041608eb10dba2534464892b135527c61118e58929b253489e89f118a144f60c482ab1d0209141b183a7074a3adc72287ef031a0da2628c36316c127c64e3818905563a041608eb10dba0a548be8e9505e227b675987ad0d5e1bfa4a6c189052a0aac74082c11d621b744a688cd125a26ae122827f05020ec40328ea512970c8c71c49138db61e9c37f47ed93e6274227ec44309db140423744df887e1af42cd845489af17d42d7449b89fa13b431b4189a3823adc24d80190066014c02d80571c4e3aac0c48e44831727dc4a541898b361af41b1917d1d2a092c62a8c510312102c21c83ed1d4a062c46b818d1d3e0e641de837a8317092c3f587ef1d3e0e641de837e8313166c35e843f12c22344481897313da06840d1845308aa200c0c4818b0be2137c26b87ed0c3226ac46ec1e1111f2374489449ba3823adc8ee8eb30d6e223c722836322fa3a54125849b0d0e1fbc74f8399238a09dc75586c90b363ac43d691bc8937470475b91dd1d661adc4478e4506c645f474a824b09363a7c1cc91c504e209dc75586c90b3601148e58eb1100613843d689ed1c4e234417789d1227a3a2a24dd1dd23823adc75986b7111e39141b1917d1d2a09241af818d093623244a5836907e60fbc7458ea513e21b2436a8eb11d561eb421f8beb064a3ad24f8c363111e39140c6824906be126c464894b06d20fcc74591c11d6e477475986b7049609d41778e27007a235c2cc859b1d56110c237864b111a27ae318850a91af200c0d088d713e1126e8e08eb723ba3acc35b888f1c8a0d8c4e689eb100616642cd8eab08861b5423784d509361d243948e8aa3bb223c72291c11d6e0d8c12586cf04ea09dc17883991d163a7c12383f30fde06341b491bb129e27cc49d51d9900613548ec4beb8e4e1b6c3a2868b139a27dc4de488fa2fa092c1d282770d921b3c758888f117e1fa2447ceb322fa3a543d683a506c62fac14f91dd1d01221e4438621111d47761d2917d1d2a10e47528e59078a07c41f551db865238e28ecc5990b3611bc75551d780ea178a8eac44308dd47464f687fe8937110c8e08eb71d661adc8be8e950496314c62b87490e961c943ce87ad225a3ac437286ab0e4620b424d87fb0c6221b43cd83270a51472e21f84551006471e4ba91c393ba27ba8dec74513a223444f68804a30f0cac752517991d627e44a251778da6092c1d3827295f7092c8bb48d991b2275a1b1cafb08120d8a598c9f712552bee1228e810556091c745838504962bec36782f104e52bee59891c3237a3ada1b1c38506c64714755917d1d2a092c57d86cf04e609dc17d82f10032007401980571c4e3a2c72280c1072a0e2475b8e9f0fea0dfc1d783bf23763a0449b8939119223344969187053e473a57dc38506c64714755824b1d662cc475b8afb2386)) (q (ReplayFast.packedGroup 6 0x46f627f863697f713547598b018e521d224e2d17d001a39c4121839d1d6e1afc1c2839b1c8a010c130892513ba241449189f311da274448f89f7126e09446298c571c4e2fec74089c505363ac41ed8383003200bc0c38195034216642cd8eab16021b1c2368da123531b9c3554b018d1e2c0426a846e97f70b9418a831106123ad47528a9f1d1527161cd8e45001a39c4121839d1d6e1afc1c2804304c2247c4fb892b05ca2fec4e286e1061e3ad24e2c00d1ce2090c18689c497f7389c49b892b001a39c41218e8b01820b4c5fd868307e245cc8d48ea496031c940068e710d7e039c0608e8b0e662c028c3c2eb05cd44f63cf913c9083003473886bf0f3a1f2c3ea8840a2fb0e141cd8e45073a27bc75b4beb8f3e2faa57dc47d006127be3f5800d1ce2090c35f804304c224944ee89ef0ffd210675a913d1d650b96128800d1ce2314c62b8e9510820a5414b82a51d023ac41df86eb0526008403c807705ca2bec1c14bd5887e166c22942e59d2a00347388841052e3a0414a83bf04a20a9475886eb052601cc71c807700f20094010824318a6315c1f68afb06fe0e141cd839d1c8a3adc02186bf224a3a2c13082e5123e1aac4fb86c3126e2f54759512584860314167893b13e6248c1304afb8fee252e42d85e29083252c4208e9512960c748bd4af9818a2be24edc021070521067458841123e27dc49b89db018a38e419683291d6a3a9454fc72b2249276e0068e7104860b4c57c872b07e2461c75a494b929627dc48f8841801a39c412189f11d6e0e744208eb30d76096c12e916d0066011c0c989db1d55210612887f510820e740068e710486314c62b86cb09da096412e916d0d821ad48918eab1d620f0c22180590b52368423644ed8d9600347388033008e010c01f8eab1c8a389c22185a909d927c612186bf0726096a4a5ce811d2a09440068e71048624ac4f88a9f070a0e6c1ce8e451d6e2bec4a58e8b17f60fc47528eb922fa46ee75a86e10e5646ea8bec32f10ae38e475886dd22e5252e0068e710486010c12c892313e6274435f894b0e721ccc896494b801a39c41218e950086096449189f311da45f4713894b22f545f60068e7104863a540218259124627cc4e886bf019e0b9c17991bd225b3acc75a912d227b1c9c3a2494b801a39c474a80431296315605f813b01c12bee0068e7104863a5474083ed15f527c649b892b001a39c412183af13e209f434186e10012019475a8e3905a60c9c7454a9f9d023a541288a9f06f6003473883ed04862bee57d8bfb926e24ac16882cf0d0600241404bd587da00347388243239a2bea54fc9371d2a09440068e71048600640178187032e064c7228043153e2f541be86910fd61fe43fa8eb70d7e0e5c12f8923124a27cc4ee89d1120a27bc0068e71072e1afc5fd8eb323b21d225fdc00d1ce20e5c0218c5318ae06842cc859b17f33aac5fbc49b08dd2f561f6800d1ce2090c1688afa953f0034738893712563a041218683050200240328a9f1c712bee74583f722f52be612182ce953f3a540068e7104862a7c745872b1d6a2be41674a9f864645ea4f8c00d1ce2090c1d783bf1d020a5c13f474f818200347388ea504861d3c1f882ce8e9f247c0068e71007e090c3a789ed84c21afc35a88cda39e3ada420c39d078206541bf474f8e9e3a0449c88cd125a247c0068e71007e210475248db90ae3ae2420c385001a39c412188411d6e236c77b867b04fe0ebc1d88e9f04a21fd4891916c91b70034738829b239d23462fa85e2908300341c98e708e9f247c0068e71007e234475888db1d3e21043a749db8b5206e24e3cda10e45210642983931d6d1d3e375824d001a39c41218c5318ae098412c86ad0d761afc36082951d663adc75587f508861aac3a78723108236841e880770525236e4688eb1123e0034738803f0486236c13086bf129b214c75b48db801a0e1c73848d1923e0034738803f04861ad4465c18904c1232603c82928d13016439b4189870a09340068e7122da0e1c1c98e9f1d6e0efc3fa9122801b0624155800c86c7082c1048030801b2534745824703120a541b1917d1d2a315474082c11d621b744f8835f07321a2421c8ea5077a00345fb8afb07da10a421582d117aa2fec49c81c3105623341db892d12ae45cc46d8917042d00360c48295129a3a2c740917d05823ac436e8689237623244e38e95001a0bec4f6400da2fa3a5472c84391d4a062414a894d1d163a041608eb10dba1a248dd88c9128600341238e2701820b4c49c88cd125a276c140917300be38e411188cb1d6a1e9c1a38777026e144409a48cb9d0206241608eb10dba0a544a68e8b22fa091c3448e2701820b4c49c88cd125a45cc71c8e9508722342344c9f1073245f474a8689153e45ea344c94d1d161cac75a87291d661a244f88e8103120b0475886dd048e0a5417d8e270182472c752832f1c7201948b9892d17f223340c38193119644f28e5d17d08723a524f8ce8103120b0475886dd129a3a2c12382951d3e472c49c88cd125a09fc8b983b11c723a948ee8e9f1d02062414a894d1d16091c8be82c11d621b748e58939119a24b413f83b11d4a45cc71c828100be276c49b88c91286003474a832f1d6a1e9c1a38777026e14444f88134a3973a040c482c11d621b744a68e8b052a0d8c1f991ca953f) (q (ReplayFast.packedGroup 6 0x622237c243125624b44fb89f9123e24e412d867d03110fee12d89f104b21aec75b84ed1d650fe603885e286eb27744b142e590ca222213fc193074646220c4c0c505a5040e32085ae81ff0f4c2f140fd81fa0efc74083bd1d4a0ebc17280ff02063a2c0068e710486062448f89f712560c3c8ec4189801a39c4722804322da090c4f64103801a39c4722804322da090c1fc89f7123e27b207fc0fd077e3a041de8ea5075e0b940068e710486040c07f82ed05f23a2c71383f913ee1d3a07fcc5718a60b944e2810304fe3aac1fd8e8b01fa0efc74083bd1d4a0ebc0068e7104860fe44fb891f01fe0dd40c486bf119903fe0068e71007e389c28080fe87f70164366844307f60ff4399849b08de1cdc3b586490faa222213fc0fd077e3a041de8ea5075e003473882430d82011c13f8e8b06ea247c4fb83f9925624dc8e54375801a1344738427f81fa0efc74083af05ca003473880470d82090c187830d1d6a38e43708065050a24ac4fb891f07f1040e07e83bf1d020ef475289c506ea0f0c1e0836b075e0b94128800d1ce2090c75986bb09e2247c49189f713e624ac49b89d10206472c7138e8b07fa09fc75584e1061e3ad4393874884ff0ebc221872f05c609fa397c5a90b4e2232287c683050909fe0068e7104860164018805f04fe0a1436386dd1d6113c60068e7101fa27141ba836b09e200fc0818e2689e3003473886bb09a3090c1fcc26103120e4c46642d5887e138422a410380a247240d840ff80a2040a07ec00d1ce203f4713803f0e5e1f0475b86bf138a0fb412188db17f103f607e8eb3001a39c439787c11d6e1afc4e283ed05ca090c07f82eb1d16236c1fc80fd1d660b9407f82eb1d161ca439787c11d6e236c0068e710d7e27141f682510486000c02182d51c8a24ec1cd912313e61fac8e840ff81fa1cbc3e08251001a39c407f8033008e010c7558e4508860e6c89186910ff222343258c5081ff1cbc46d800d1ce21cbc3e08eb70d7e0b9412182611246249c4f989ad13a225dc2688e8b019e3ae472c884102da0d748af80ff058e015402884f089a3247c4fb893701fa3acc0068e71138a0fb412191cc87f31ca426882608203464c48f40fd801a39c439787c11d6e1afc4e283ed05ca090c28780fd04160fec1fc8e8b1d4a236c0808261123e27dc49b8a9f17f60b3a080c00d1ce200cc023803f1d56389c28082f902011f06128839d0fea0dfa287c86b138913c626a8eab1d5a3ac207ec72f05ca00347388c5318ae03f426a849b09e23aac71386c1008e143c3e04bf7935a25da3e0c00d1ce2090c07388ed13e6248c46d82608a1f030405f8e8b061a38e207ec9c507da0b9407e82ed05f210147458e270a1e1f0246dc251001a39c41c2839318160dfa287c00d1ce200fc49d89f31246062446d40fd81fa1ccc39782e504a20034738824306120c3c1868e811d6a38e43708065235e1dac34886ad0d9a1b0c1bf8eab1d620e14023829b04be0a04281cb31123d03f607e80331d1627141f682e5080a140c287891f13ee24dc3e0c00d1ce2090c18c8aa305a1143e3978251001a39c412181891d621b0c3b5869f06fe214c1c28eb70d7e0982281c00d1ce2090c3e887c11d623ad40c4872b09a3247c4fb893705a106260068e710d6a090c0c440fd85ca271474583ed0a1e389c281800d1ce203f474582e5138a143c713803f017a00ac39783ed04a2314c72c91a502c2037430f84d10ed61a4436586cd06fe3adc1cd8e450b662fda8d2c00d1ce2090c1ae8295058e3ac416786b51276460412e450f85ca040e287810281fb3a2c17291a51c4e143c07e51a5801a39c401f872f138a0fb4172825118a6315c28191a50ed61a7c350873106fe18dc1cd839d0c92391475b8bf797ee2db28d2c72f138a0fb4128800d1ce2090c34886ad06fe0e145fcd1cf04c1140e060800d1ce200fc12187d10f821d5c3a68eb11d6a2fe439582d5127627cc491818984c209740c491a489e313c4281863697f300347388c5318ae1b0435a8eab1d62126c3e8876a8e5f003473881931c8a010c4e2837906de065c0c3802f00320fb417282510486314c62b916d23be3acc3978eb70d9621ac205896113e6248c481826103421b042cc8bf88e5f0034738804304861afc130892513ba24140d0819f0b32166c5fb81d91d561cbc1f586cd08da1aac30082c723c311ec25f51df832600348b68e45138a0fb4738824322fe473e49189f312c2102a8d2c29b1d012fee0628eb5063638e25fbcc5318ae16642cd8eab0d9a2fda4f7c2af052527160068e71138a09445fd837d0fea3adc1bd81931c8a0e5c4f74bfb877e3a041d789c504a2003473891a51d6e46240c98e4522da010c8e7800d1ce2090c35a86dd05362fec13051a5a34a236e46d8eb0a3bb215c44351a5801a39c41df8e81075e1b7414d89f117f7247c4fb8bfaa30f064c8bec05103612fee0068e710486469213fc00d1ce2090c6298c5708da368475886dd053609fa4e2c00d1ce20e7475b86bf07363914021838505ca09441218261123e27dc495893722fa27145fd8383075e0ef41df8ea51d02472c74580cf230e1ce48ecc30d1d6a38e437080650509472e1f882d1059e1a0c004828497f7003473882430d7e0e140218261124627cc4e88027003239640b6915f01f203ec74582f917f5) (ReplayFast.packedGroup 6 0x278e4fa89e2a487066c8cbc5f7232d49061a0843a91ab112c248450f8cb622cc2874013802626b446a51df8caa477a8fcc82323f148fe36186aaa47b06fc0ef45af8b2219242d7523b8416132c31b512f810607824b7c655084244ba47fc96f11fd3a1e75d8e7505363a1a4c7c9ff131d48e64358817111148de372879a95fb21ac5fd41e386820cfc57e41db83c616e40ed52359186481239bc65704621cda8cbc591232d45062c891408d3f164434f49e593ce2792919c64b0eba2212918c8310e122172917c86b085648a2916c86b085a48a2915c45d0b5548a632d88b3105e22aa26bc5910c92208c26b5197902a465a913c967087547e62c8864923f148961f08240a44722fc4d552218c96222a90fc59123f1487620f913f8ca644fa90dc1af035200c290cc65d03a6081c11652178c92223290ac4c70c6d44fe89f8212929b19744a6450f884e143a420c213108210ea909c5f922d9484605080970061483e2c7844b0b3925564ff8954a41b1e3c904520b88e6267e4ff899f0b89482641a88390d55275e4eb843aa40f185c4a845af8bf216ba902c6570af617ec338496d92de25b2901ca05132b279c4ca52018eba15e428551ff810a07828fec82322f719244445143a28645ea89ac65d085a44d28fdc8b70c8a19d28fcc1ad0b5d19862f685530cc147de0919150a3eb165431b51f38dd61c8a8f8c867111147be2b6852ca3db190c2ba86708e231c448f486aaa3d702140ee51e98e9a21a444251e78bda155433151e5824a4542713c9ff13fa25fa4dbc121048124564b3896b13fe26e448a89b71c4e084a8f1c6230c6a2232081c5910205477e4a581bf1376084c48ec96f1239476e1c9906c92af27d44ab51d983be47464d9890d93ea24328e7c831105a1aaa488c9ff1221472e4358888a393171448489ff133d47064b3896b13fe26e448a89b704261834332474f8e9e27f28ddc65d085244d28d7c65d0e6f10a439b49ef93de24528d2c86f10da1aaa8c5c59510da1fea8bdc65b10e210b44585175824614a28b6c5910c8e16ba8afc5910b5d450622b85aaa25b158426385069d6f070c49b4eb38b2216aa756c9b9136d3aae0c9837a9d3f45040ef4e8b837e24da740c65b086a1e2445740bb83a211f42f140b98172005405d4e718cb610d44554e398c8a2222713c5b90cc9314e3c787950d55314621883ea9037202c40d86aa98171e244544bf9917220bc32d8807102621945fc4bfb86d6100a5fcc8a915471dec3c086aa93db194c4f649ef93fe26ba488c653122127b633289af13fe244648a89fd1221276e10281170449256e4b7895a93af26dc4dc896a92ef18ec4bb49c5935e27064ff89fc9357192c3ae888a92ff194c4158417112925de0ce892292c726bc89849518ca620ac2108894929b10940e99134929717bc33248c98cae232249cc479097d24de32a84110402084a498c99b125727ec4bf49238b1e179c2d091572261246e4cd89fb1215244610985c3112923c621588aa919317f446448db8dca22a2467c59110321cd435548cd900e204c35548cb9372246a464c645118219d2420c9150e9f27fc4b34737838e44d2397c65722e90976023825c8d3f191c22b85ac8d03023c49589f711bd19ee37a86f30bc5143e43884f1907622aa276c24d0dea23220cbc69f0d46065c1c043fb8d761d1a12bc2dd0d5500464dc8910800f004474a800722f509560c5891e81fb3a9407e83ef1d3d00460038ea501fa3a7c1f780fd1d3e470475b87ef001a39c435f838d0486314c62b83fb1d160954740824d062a0c4c12b8eb51c72031416b893b13e6253c4e0836706d20ebc008868b0db21b6c4f78eb100f201dc424894a84ab0fec74580fd1d3e470475b87ef001a39c41c680071d4a090c1d8836712a22774498893d09da38e418d8eb50e561b8412a44ed818a019428782d687f703f474f91c11d6e1fbc0068e71071a001c7528243061a0c241878e391d023ad41d880650dc20d9c8c5828484af0c2418a8aa31d150956142800905ad001e12a80071d1509561fd800d1ce20c2c18e8e95052e3a02003c3fb001a39c4121800713e624ec33d8e95052e3a04195832909e1001e1fd80fd1d3e003473889231382095412b831106323a0475a829b0e561b84758894d04860e343f7800704c1095e12a894f12460fec0068e7104863a5414b8e8106560ca475a8e3909a225044b289d7225a03f474f800d1ce2090c12b8eb7071a1fbc13080050d01095e0068e71048613b44654255929e233c1fd80fd1d3e003473882430cfe095412b8e45031a1a061f9836884af003473886bf1d6e1aec75986c11d560fec12b86810cfa090c02c85a90e6e13542808e2701820b4c49f89ad11e2038c3978e9506220c5c7408e3900ca004c1d4818703711cbe1fd800d1ce20a5c09d91db1d010fee07e8e9f001a39c412183fb1d020c7419583291d163ad471c84d1127627cc491872e87f703f474f800d1ce20e1c3a78e8b001a39c41fd846f123e38e44fb832f2375001e003868a8e9f03f474f83251d6a1b844d5892b13ee247c07e8e9f001a39c4397c38707f519ee18c8aa3001a39c412183170cf50f4e12887f707a6276c149467b831238e213fc25104fd13c675a8e3909a31cac0c443fb801a39c412183fa88df0194121846f050219ec341825b0202)))) (q (q (ReplayFast.packedGroup 6 0x1c8438b846aa5ef080495752f580d202ca979c0b325e300840d852ef886a21c445552ed932a2462975d2690c6d4ba626486aaa5cf184c44952e58c2e2252971c2e308094b868b889c1240f481c4b752df916e21944fac83b086222aa4e4c5f313e9268e4d189c8a5bb103496dc20704594b6602580b2a597009c0d8495188424b2c4a852d78e821ed296ac4790a514b4e918926911114b462658506934b11cc28d46ff8dfe26944e452cf809e11a2966c5fd118a19e2964c6452591073e0ea81cea597281c4658216a59317f44608670a58f1e2c2955157a2ae1672962c9c50cc94b0e2cf870713621992960c44b0b3e138c4c6899ca57f167c38389b10cc524c631f844b1262167a95ec1cd00614aee21a9228a57317bc3344f8788963e1a95bc0dd00614ad6368846aa567131c29352b188e6147a957c863083644fa956c4c50a354aae30a851aa55307340cc52a3885e4a8a4d3c013134d4a9e363846aa54b246c0ee52a3850e0ce2950c05b0daa09e294fc86511554a3e8b889af0cd147be3c391e790ca22a28e6c4c50a31470602c846aa373048490c5195898e14a28bfc91b0b3d13ae2758636a2d71dbc28c51598d8e119a89ec40d245139ce23c84b693ff012c02785ac93f707544fcc06f0bc527de2308eb293eb190433841cf839e00c2388c7090e21233e40488ce93e70e248ca49e78ca24a3a22ec59108b9277e32791c0922b193c48a49dd8cba4562491c63b1245276632c91ee939f193c8f3425d8d82097205dc65d0175272e357913c831309140c442d58d720b524e1c29d1ce526fe150916a848f091c8dc49b9848e473232ac24322fd085632a821484fb091413e46698c9e19a21b3c24906cd0da6124836886cb09241b24281848a0a02142c24505090b4e12382d2859f091c16742d1848e0b4216bc24705ad114621f845088a710fc2294455887e115212dc24304b5098612182608a37194428d45a18b1e16822cec58f0b39199e3278666912b194c44a42118caa084210bc655042d225e32988969127194c449489b8ca6226a290c6510a41147e328851e8a33194428c451d8ca2147212fc24304bd0966121825892f726e44bd498593722612481c9f31205238e4f988e2934b27e44d2495f93f2257a490c9f91241268e4fc89ce931b279c4c648fd93ce23f24d0c9f51341262e4fd89a292cb27ec4c5461993fe186223bc96508ed26f64b289de935b25944e5497992ca25e247cc9ad11f1239e4d688e6920b2774482468b93ee1a2a463c9f7118d26a64fb89d891eb27dc47a468b937a1a2a4d3c9c30d1526964df868a8c33269c30c49a3935218622e2c9a30b8926864d085c492f726942e2447792f611da90ec86304024872141c6dd048a0a0a330c64f0cc14a760e182138caa084a94dc5ef0cc7193c3315299873a1fd40ca83c106fd45062fa864722814a5e0e382269133194c44c522b8c9248aa46dc65b11b53aae1288eaaa3f7196c8fd43d38de60f4a26fc04509bd134612384d0a31309448c451558cb2455213cc24b04f109de125827688cf110c233446d888611b23fdc5950ff506662cb819884e7092c1394275849609d2138c24b04e10a4e12682928cef195c33b46758cae19d2339c6570ce519c632b86708b6716442d945ad8b2216b22d8c5910b61134e22384d288d3110c234446b888611aa294c6590a5119e632b8678890b111424242e7849e0b9a295c6590a55149e32c85268a5b1964296452f8cb214ba458c65b116122a632d88a8915b196c456438184a20e021c1c25107050dfe128837e86f709441bd437d84a20df2891c251224508ae32e822a844b197411242278cba089a114c65d045122ae32d88aa915f196c45749738bf625ca90cc425243148a64329228a31720d48c551498bf6452289cc65d22714a5602780b0a527074c217822d8cba08b2948c47b0bc54a3e10886150a354a3623c8567097d4a2e0e091298bde193c0f091d122514a262f7928522614a1e263850aa50b23744dd52838c0222fc38d885ca5030124058527f82ea02e2915c591103e48aa46dc83911b5498e3a6920893c7196423c85e291e3196c41788f093b719744ed499b8b3636ba4b9c6570c8615bc33947ed8fda25ca4a5c64f1295242e4cd89fb1216076a4c0c7b713c626028f6c65723d924ae23984e5092624ac4c5494ba4c6252a93ec6c90e4549ee41788b924f3196c478c87111e124c649884908ccb193c33252778caa06fc109527593ae44c28bdc81522f549ce42f9271882e49be4bf926d8e9e10ea935c3e1086d49a643488670d55499e4b4926593ea2602931d1d103b5498635588cd105a217292dc75724b5497e2f881e0a4bb22d443289aaa46b191491a525b8e9a1aaa605c8b510ca302a4fec9ff0ca627f444a4c0b8cb6302a4a7c9f3129d496645f88650cb620bc605525790c6194c20e882b112927b64f692558b7216dc89f5253845e071c32e83530242060c11280970142080c2605251845e071c32e81230ada0894319878b0a55493e32d87871152177409291eea2eb197423c856722e947e62fc91f889e3197421984f0a49b263c4be514b8cba452a925c0f30061452e099914a8b3f163c2cf45ab8cba19142ff82310ce911762d5914108ba1daa924c6570cea19c42c082369083195442052478eda4582922c4730929) (ReplayFast.packedGroup 6 0x359449d86bb2302096aa47c6e50cb2196c39687bb0f3552364978280a9171b8414054898eaa1aaaa42d46707ce5212a43c0cb0269521632b865d047633daa41c3d904755206032947f8dba0a025f9c3db086d2fb62108bec95eb196432b8bf50a722fca578c6590cae2bcc57a8af10a821d8457b547d8732101a9b7c5e726dd51ee40b888ca8f3196432e8bd1020e2fbaa34c6570cba08f2a33d47728cd375ea348dd6a8ef195c32e947587ce08eaa39c4391af151c638089ad126951be034813495e3196432b8af515e614d4578546d8cae197411d546b8bae17642ed85c918fe324418c8c84a8d3383c1958d64a8cf31c417d86270c3651961d3888ca8c700fc12c43b58bfe19d21d9c3b50b860ecaa30c6010c0a02da0f3c1e72771517e01c8ef6a36b03048da545d807e3bda8dac72b068e46d4169545b868e45e4071545988e614ec28d545782664862a2ac7f506fd505602481532829306e2a68c1a983b14dc29e8c1c983715042a98c1aa8a701ac0f39434a60317dc3249300a8a31e0c23f85268eb3191c263855f0eb2118428252eb8c964baaa27c4af0d8e013c236544d8bda19a25f5c6af17d527be2da85c10cc627bc109544b8a821dbca2488930b6e16fc33193190a3151265028a07132a3ab428c85b50cc5511e3b7916b10564c22a22c04f0d8e12bc23554438e661b3c178876aa88340fc80487ad207150fe1c183aca87b27944da543b8c92192c8ea543983e606c2824c6cd0da2221a73ece7d054a0a7c1548e649cfb4124153829b1cf941268248e68a86f396c7f282991f9d50d602580b6a867005401081b2a86307bc058542f8d9e09d2a16c3f3215950ae47f89baa72b179c9ca54298aba19c28b7c649103e45bc759504985424122a13c2971695509602881b8a84719042f98674a8431474a0fc6090cc5507631e8662a83718f42a68662825304bc0948030a8330154a0a5417827e3d12a0ac0cb01f5504e06780faa823093412582caa81f015c02d85aca81b4de4332540ba3260b42a04c6130a31500e759940322bd501e89b888aa80b457c7598193280701640d854018c42188c20253ff85161bda9fed13927f608b44ee8633090214a29fdc5df03a214a49fcc4cf00614fde296852b0bbe18cc116469f8bea1a7a398c73109a54fd62fa84bea7e7014402a85aca7e304740bd44c1a7ba08ac11481d109814fbe90488ae8233046408e8030a41b028c04c803084f3014c13c48ad9156483445653ed8bde19929f5c69106f94fa638089ad12514f9e7fe83f31fdd4f963188504a7c7081c11453e1a6da4a729efc481023e14a29dfc6b51dee140c1404fc79f8e0e249df4fc79f060e447e353dd8406073411353db90560eda9aad35508a14aa610192a8a7b3192c9ebc76911154f562928588a7a7012407d53d1898a14729e7c75f11154f3616c83fea79721ac20153c98c6222b29e3c76f11314f163fc837ea57b074495e516b8a921314239916a9f4f0e1c7d353c3838206fc59c520b8ca2482a9e0c4d30c6d4abe41592aea77f0e1c7be53bda30223b29ddc75f060d4ee60c781d6a7234e440ef53b78ebe0bfa74fc1bf1d3e49da9dac05923a94ece3058664a76322644e286628b4318fc2d053a78dd21b9c2f153878c7616828edc6c5270d43ce879838b23b543ce879908ea02f4e9c80b53af90564eb69cb8662a74f0e2c9d342798d9e0bec13c53a98382077a80bd3a9202d167e225859ea757031416753a9870e3f529d3c3931f8d4e96306860b227d43ce1c390f2a7470b6420353a185c21aaa4adc95b14114e7e246902aa36b46d44a2539d9d8e38b40a28f34a737156433353999042221a8a2c75d22894e5e4fe89aea72b27bc9b741bb8c961d7428241b5837600640da5393826645429c8c90d136644c29c7c6010e3612da9c6c57902fd4b062f492c0a717014c07c538981aa00c29c3c6c3110d4e162639383826614ba9c0c7d70ce14dfe30f8670a6fb06740ef537ba2624de697089aea6ef01b49405375888e18da9b9c789115d4dc64dd88ff029d4dbe31d8662a6db27bc898536b8df21eda9b4c5e104594d9e37286c50d554d9610089af22e24a729b1c95912ae232c903ca03240d4d861038afc93db080420f886313d94d7e3b686f68e331c3c38c86aaa6bb1b2c9adc72d0d554d664388402a62b041c98a851c877309ec1dc530784024c1a945c08325154d5e130935592f224a29a9c6cd08d54d46102812904494bde0e192f6a69f041c4d2534d840a049c112534b9d5a19929a4c1071e794d1e43888b0a68b11e42935343a4d222129a0cead0ccd498e3ab9262a67f131430c533d905a1fea99dc5cd0bc207ea99cc75d0af21fa299bc05508d14cd6319850aa6670154368846ca663041c10a532f88e6473295fc63b0bce151c22592bea65b11b4366850aa65708b4096c127025a00c2994d2ff111945162af9144a64f0a2403d532591662194991c82f11514c861bb87fa8e2f1c5c355531f898e14ba98ec6d523a94c6e8168fe305363f3298cc99513694c5e29a91cca62b1854108531388f216223cac7950f1e2332988c6c30e5a1daa987c5dd0a5d4c362198226a61718c44465309932a281444c5307883e49da982c05508d54c0e3c58526a603205475952ff8c62143297ec04f01654bee41d8433116139c64328e70a5f3)) (q (ReplayFast.packedGroup 6 0x196432b858509ce160a002c385290a1c942ec8bf1067a519c17f8005123e249c598919313522fdc47386ad17de1b0402380c707ea1b7c245877509f618623bacd810e56134454f82d31976373c004948b0652357236fc6590cba114426a86190dbe04dc09f814b1976032c09a805f00e6522c6ae46df868e023c3d480091b02193639582d28c33196432b85830c9a139e3ce8137068d0fd603e86590bae195c2e48487097212f427d87cf0b1204dc0b78159011e018465040c797de011c360874117e20fd42438c63018d0fd627384510dbe1ea41fa84fb01ea186236fc4e70cb2195c1a381370c9a186429f855518521d84610464d8cb2195c27d85848c33196432e861889cf196432b865d09aa0fd41a381370b0a139c30ccd8118ae1cac26882d3197602f4a3744e78cb2195c2a785390a96307a1fac6590cae19743ce87a90b06360462b872b09a20b4c65d80bd0193054ca3740c797de121c22984510b1e18fc26a864d181e1cac26882d105a6032406386df0f52139c4c483f50c311b7e32685d70b920d1c36f853115ea12da36fc4e71312263c30c88630ef21dd436f851a95eb196432b854f0a722bd438f8c28981f310c6c284b31b021ea41a3854f05922bd25f7cc130e5635f2356c005070a015428086cd08d6121c60b8c630d5900161c28259000a096a356c6cd00aa14042358bef0e5613f41c286570cba247c4929193120a0b4c05e80030d5a303c0d680fb026e0d1c3d4823b1a2e51142538c56982f0e142438c6317de1cac01c8c17020209625f7cd85185a2fba631c6b50f4e1b6c9f4825a982f121c1c2803904b2249c49488e7135a305c35a8c338f4e1b6c3804c17982e3614616c4a71b021ea40a58346982f121c02a82d3017a00240478c15826e03ea609cd7d09a20b4c54f8cb900123734a4583291ab51ab602a850109fa11ac2cc86ad17df310c2578d848d5b0b4c00781a0800b1afc35a86c10cfe19f435683850066000c002803900862fbc169893b129e304c6718ded074636f41f98368982714042358c0f0d12381ca228c62981f30cc2578ce897e3090c4a389432302464c12e825904b6000c01c80430d5a19f435a86bf0d762fb417982d317df35f466b8d910a0216a49da4bed99da37fa2ecc725067a5214a3385d905f92c0e12c8b0304b51f1e1f3823e8bb3175c2ec865b0bb619742e48bed0f8e10e464283db07ee10da5f6c6b50d7e323464a884b192d2c0e35f8c950d6a32343608c8b0072010c6168cad18d91f1e1c2825b124a24a48e189ad192e320c1c287c7192a1ffe3f787fe8f8f212c4898c8c8e4b175c2ec85db0b921c9458187c705d60c2c64247c7870a52145818de9123e464c39287c717de2fb42378bf1196e0c6c6ed4bf186320c5c6624bed97da2f925f7cd79063236325f6c0c505a61ca4a3582f91bad1f1e6f4891f23262cc43e3872b09a20b4c004948b17cb2f9418b831119512f9665b8bdf8626355a581c725290a519c1c28c7f1b3a2c0c17f8d73190e247c598919317a32f446d6832b065e35442378cae97a31cac26882d3195e0024194948b1aa12c0e3928d9d18fe52141c282f31b561aec12d891f16620c8c18e8325195e35446d68aef80ca522a392c6290c4e10348a69485070a1c9457782eb1bd2247c5988b0306120c3463b8c69179f019413e4b03875e0d242078bd095df1c94a4283850c4e186c63f82f31b561aec12d891f16622bbc6a88b0307623664582c39d11192c0e483827d0dc201946d68327195d2bbe1c282f31b561aec12d891f125223644d486590cb61974190831f1b5a32bc5f68aef050e2c0c5828bcf17ca10745ef4bcf8cb2196c20f841b18252c1632d85131b462f3c20f841b020e340c0b78b04979f196c32e8bcf081e2f825e7c7270ede1d12581c3850d76096c49488d9124e239c32d865d16062f8c20b8bdc9607196c6818bcf17de041c5818421160d2fbe32c865b182e10846074bcf8e4e1aec32c8657026e059c0b78c471b4600e4030808f0f42144c3a3854718292bbe32c8bcf17e251e45f78aef0a26340c0b78da297e30fbc1df8d98979f1c9c32e829317a21b643758da70f3e1dd420e841f179d2fb6313861b00420a341448bd107de36641c187f511192f4632d865d17a22fb45f84725a90a519c1c2872518fe0bfc6b983f1190e247c5989193153e36b416882cf0d0600240628281195e0cb46a84c878486175c2ec85db0b92097412c89f1190e010c6d885010d12336a392d485070a36543924de98486097412c825b0072010c35a86bf0d76383c67682f9191630b46368cad1929365632d865d06921f1c1f88d8997a210645f84ced98ba33b47098de9195b16a4a2747c7869a0d2c32c865718f60be46c486bb0e4e096c49488d90e921d1426a87a10b123602392d485070a1c943e38d951b0a1ad412d891f16620c6c656831529023532a05c065050136566ca810508de0c54a0582f918ed502ea4887291ac936566ca940b06363302a05c2f9063631a2707cdff05f232326cac7410e520c5418d94908f8f32446c68e0305f21ad41f88e0f04b61ca43e34725a90a0e143928c911b1a0be41f88e0f0e521aeca4947c7a816247a392c3850cb2196c372948f0f8e1e6c18a831b0e4a524442b8d94a923524466086bb07e2524e168810104b55246062846f05a6) (q (ReplayFast.packedGroup 6 0x16002834b28d2139c18b8ca1000a0d2ca3484e706320c2c67f8d1f09a200141a5827d05f251a417b8817070a24ec8c08c711a4233dc607c6bf181d318e31486272299139e273862907b6453c4d48d0a89cf139c002472585ba0b6c63187250525304e6098c5b054634fa609c2a5182532b616d8030992f33ec14f8d16992b1bc41494c8d807a3152645c29519ee0a5c1528cfb183a345a616c4b301690016a3b8005185a196c32e83db086e342a643cc87078a342a643ccfb052e33da641c1f1047531de01f80bf18db1ffc1304c638d360a440184c5f9a62311c1538da698bb1bac1494c5780da01a419a40058c52189c16c8407000a0e641f386570cba08ec6818cf7054a349442b8d16985b18a4313840d229a2c1e1ed89a895db2bb42088b06983f13440808260983b1bac60dc06d0525305e39482d298270aa461d4c0f807e09825fdccfb19ee0a6461b4bf597e2354462382991a612fc65f88297053a30ea5f8cc3f054634a25f7c7270e8d2fb6289913a97bb18a43138bfa8dbf00f436f4bd397a62f7469482a51ac12f7614f82971a7d2f4e6988da705363542356d18128c5186641592f68b0704dc11c446f890e160a002c46f06920012237c6290c4e11bc206914d09f511be30c8385000a0d2ca348d0b19ee0c5c1858311194233fc2378cfa800b1ab430c800501be196c32e82fd05b22f4c1de843697a7195c32e94750ee92f3e3e58d2495f3195c32e8af587c608ea4a1c5ef27511ab630c800501be0e1431486270d5a51a44a187c708060d2c18389a91b7234dca318de1124a470c43e87791bb926a632e89a915e3106420b841317b926a632d865d135230442088be09353196c32e840f082a2f8a4a1c6570d5a1974a4147ffa77a0382356c6ad1a0d1f1e31486270cb619749d184368d5b0e14002861919ee518c49291c3120a247c0c5803f07ca1ab41d48d210ef31afc3ff46ad870a333c0c681a1033e17ac1c2865b0cae19745ad8b3316be18ec356940d06c9186631486270c320e649d147759a0610e46854725804a1aaa36fd19b01c1186613185d9074a1864356c6570cb617245ad8b5f13da18f431d8b5516b2208c8b6461984c6197459945d984c62d4227dc65b0cba362432d865d0822104c5e944e78cae19741a5823c87f7018ca4540c98cae19740b9823c818f03141694005a90a519c1c28725067a0014063803904b2247c4908b312326251406484e7060e3244a4783fb1919139ea3394850e4a001406383850072096448f8b31232624844a280c905e609f21fac48f0e0109f6313861b28f5032603e833d04860bfc17e80c909ce09f4a4782cb0bb20fd409f8cbf137e32a21fac72d291e196432d8657068e1e743cd86d907ea26fc3d88d5d09f633ec0b785888bb3523c03e86590bae195c2e48619068e1e742ec80f502aa056425f8d13183630745fa45d995e2176230cc13702960cbc2ec87bf0872373a2ecc65d0cb2032c09a805f0e5a196c32b879b0db20a046ae84fb27a909f632d865d1ad2018c13e8281075e1a0c16883ed07e210dc6ed44e789ce0cb419484391bb5139e32d865d09ce1ab466244e78cb2196c39686f10f361e743df8347027e052c65d40c99b1a523c6c289bf1a9a0caca3940c7800a1c9419e948528ce0e1406382ff05fa139c6c68c5f0bb20324662846f1ad2012432d865d0c32380c35a825b123e464c356caf907da0fcc1f88dc71bb60f3c21b461980da0ae405a84b31bee050c57840c98cb2197406444e78cb21974a4784e71b0a316c30c80c9197d1866a47846f1ac20cac30c8dd312860fc48c98af889cf1ad412d891f2326139c62186ad185e11bc57c8c3f07e20cac62646ad88720cbc62644e78d6a096c49089450cb2197430c86ad09ce032606580c88d5b196432b84fb0f7e05ac2c444e78d6a096c490894509ce0d1c3d88d81197611bc6ae46198e5a196432d832d0de21e6c3ce87bf068e139e09b84e6818f0014a428385018e0bcc648948f191a1ad412d891f16620fee1fd832118ed0fee36e828100ca0c9c63440c7800a1c9419e948528ce0e141838619124225141c280c7026e0d1c30c891f16620fec62f85d982ce347a1fdc79d0cb2196c39c83210f360c9c36c86e507ea1eb4660940b1ac90fd66b0940b197d031e21c83850cb6197416c8619123e1b7c1fd8b31064610dc1928cc5075e2f3a002c725290a0e1432c865d0bb22fc400282f3019e031c1fa86ad026a0c8c034843918991ab61c294850e4a17645f8800505e6031c1fa82d90d5a10e436f46ad8d5a140c30c43f5826e0fd41a387a318b91b7e32d86570cba0fec18e843719f60f6411f43fb8cae197468583fb18991ab63b6833d0cb6197413d86e1120e0ce41d784368c33090c12e825904b627c402186b50d762fb2273c6570cba139c0a183fb1941139e32b865d1a260fee0fb823e87eb04dc0b583f5068d031e179838517e2031c1fa8347027e052c65d84390646373a1fac7a90f4637d2063c3850072096449488d9124e239c5fb82f317e2031c2438c6307ea0fec09b8159068e023c3d1806119810fee32c86570b121e741a3813f0cae197421c83fb0fb21f1c68b43fb99960c8c6f043f589aa03d427b80390cae197411e8d1b1a1e1aec22840c78cb2195c32e80c709aa03d42c5879d047a346c39383fa818f) (ReplayFast.packedGroup 6 0x12fc25c8d258d8e4752587c5510a9a14dc587498b8b1e18fc4c54d1f94ce29a4018409594ae295401840938126000404a4d1b8f164d1253fc12b22a929f653e8a7f0061343e21493e299f704942b392d499db219445588ad0b9a45ba674c413081e2e52671c1d3085e08aa652c56b0ce6172c2e785290c6608922cfc63f0b3d2f86207841317c125460e18950926317a44984477809650c2220c44108ed2f4e32d8ca495f31b4457c42b185622f4a66dc6432851079e03581e6884b074c986425d884a4d82121c24304b90b5602082d4979f17cc5e74cd78bea48aa667c3712315332e3b79409112d331e296852b09024fe2662c6610aa626d44f287b891a316444684cbf8a7611cc28c4cbb840e1974435864b0c6d32ce1038224995f1314a2c4ca58b2611143028c9b905e178a64bc8632895324640b8886991717cc3208eb2990f111c222856b024a14a261bcc371d0e0a84153905098ff443486987a3221d0af615e827498f718d44454c379d76429c14c9082938739f461b89c3209e0a8c7414c738886111430184bc98e3107c634c8950427170c10941bb8af206ea633c86b1115317e435863698b7107c9984c478abe06ea55fc531185e06ec55ccabf0a6a151c55c4abf957e14ec55b41bb8886111c0dd4c3f8886111c325875d0a1930ee2bf80b0986f39f474b905f05324252617c443088a4e3a609c5f70b592ffe3028593088a2fee41981cb0bc52fd60ce8a6897e34e541094be5958a2af42258ac88237046c267852897bf22e49914bd78aca39ca5e7c6410b592be62d4846c8e2f1c3438b49bf8cae197411c47d18c16185c8ef44fd80aa1b3427e44fb8f0a1dfc355427d84a2093c203400587ca0012064c245137d001613e80c90cae197457c8bd704fa13ec06480050fa205a41ae8bdf19ee33ec69287db1a2e0a6c5a547d197ae032400287d1179d2f7e314862707322f7a3e8ccfb186e2fec15087d11a2d095612a836897bf325c2014bdd97ba34a469f82a118752f765ee8c3f0536316a5eec299054e35825ebc27d09f618a43138311061210125e9c16926ed09f60028b4b07ce2f5c1ed83e704fa2f4c06486570cba2f746a48cf710ae08fc0b38c1297bb0a8c5ee804900da02c40b38c8a97bb2f6c42b8c6697b7304c62f4b078c52189c5834bd389f618a43138399160f100c18e840684fb032413e804900a62fd45e7427d800a2f3c5838bcf000a215c5e982750d9e09f25ebd46d1a052f464ef843a960f35bc6da8297053a0a7c6a48c67196e382a27dc65d0cb62fcc27d8295019200145838d0b28da07dc6268bd11a6e0a8c1538d9d1ba605b41ae87db1bc12f4600286270c36014c1d382750d9e223257ac053285d13ee57a84fb1a152bd632b865d15ea2f3e0028b4a9607179ca0644fb93520f5c27d4af982da08f23e8c6c900a609d2273c10128c5032627386570cba0324a3a8ca081932c0c06480050cb619743e883d715f22f745e78bdb08222ffa5e7c41908262f5a57ccd0b1a6e332c6268b4b05460a645ef8d9c8fa32c0c06480050c52189c32e8bd1080a0c7c5e780050cba51a457c81610fa234dc6ab94271b392f4658180c9000a26a46858d37199651a462681611b3a0a8c1f28b4a9607032431486270cae19741cc840307b626a4a3a8d0a8193139c1c2865b0cae19740648399074a0e9c5818c69194232cc64d8cc7047600f40c687ef03b20f640cf843712020fb40c58368960703241cc86290c4e196c32e83db086e0c8c20340c989ce2c0c0648317194903262738b03081a00145e88ca1019230bc5f88b4b05322f925f8c6570cba0f8c1a7823e97a3139c18b8b03870a196c32e8bd118e231a463f8c73198a2fc421b8b0306460cbc1f6891f18f632448c98c438e560b425e8cccf007e310c6818caf1996311c5e88299065235425e8c38504b2247c598919306462f446b94c43800a195c32e8c431942321c57a8b4a99531fbc1b44c87854a0a8c14b8cbf185e32ec6544c43881a310c1518bf1190e322c61b4bf199960ca45f84c43807e00141c2865b0cba2d2c12c83d7123e10dc598919306460cbc19483ed048e33fc6a68d8d19960fec6214ccf8cb6197467b8ca51a62331421b8323065e0ca41f68d2d1a8a34a4123893b125e332c61d8bf107f5332e32b865d03ee056c11f4cc5800a195c32e83c507ae0f645a5823f02b62fc2273d47709cd330601f8c6c99770f1460e4cb9840249da65bc6c90586013413a4c1d8572307264bc30b080d300626e8b688eeb023c2e4c8e7124d139e27385c9000a19741ed8775179f342c3e8cb35082a2d8a3bac6590cb60d4c18c8d1f16e62dac3b78b708b93349408284e702f6340c00286290c4e196c32e877507ca0f6c42b8b4b086e325c645831d28f9139e63884e71a3e1f440028bcf06ba18a4313830f0632342c20283d71351139e63880050fa2139c15d918506ba17246924aef8b362db22e4cd0f18e218942eb861b0b921f6c3ea87df1a2e12dc68d850d1a2612242708c0089cf00141c28cf709ce33fc65b829528c6247c5988aef061233ea65bcb4b06ba0c2467d829b1a4a1f6c68b47d1800a340c09d8ad489cf33dc01f8005070a18a4313865b0cba0b34268893b2302518c13082950d6a1afc35d8d171a42346c27387751a060e742068c87080e10da273c7d106b9))))) (q (q (q (ReplayFast.packedGroup 6 0x540640a914098e308044e0917110c631c2a59c4190ede084a87cc65b296543de87d90f90f3e43da96bc14d01be4b5aa69c1c329a54e962ac939b274a19a2a77c1070a8653bc334860d0c1216d410a92ed1b9950762dc941ca9ff1834333541d820e507428e54fd905e53a2a7dc82f29f31e64a745315820e150ca778667081a26bc4589171131e1db498a54e3a5c2538aa7bc6690cce4e962dc85b72749244620c8910a9eb150c95554f3842a085c30b85bca9e31554a2654ef8a86199c95589aea9db1c2c23d84b6a9d71e5c297541f8a86041c2f689cf08e626bca0f898f13cd47668ec8668a9d310ac9a349fd93fa259a109d1711382225c44c861704254ece20c896712d6277c4e08ead276616f2662c6fd1989539e1818ddb05f9539604386fd1d7d538e4d78666a9c30b641a58302a44721ac91154df9da605147ad54dd8b2e16541bf54c78f32531aa6dc8990b7e332aa6cc2e301b94fb6484890d22e226cc9f654b7a2a20c6ca5b54d7898e3672a6acead11964fb69f6860d24ed44fe2f781bf084220aca0687d10c1a44faa69c82b227d53462fb916ca6834d0450354c98bce53224a8c10712a14aae4c79171020e085c10a85c12555533e0df82168237159c08d54cd899603729bac59326e9532e2ac8668a9931ff49c34e139c2626baa63c1250ac25316263852aa9871da444654c1920a25d22cec63b0b3952fe2cb85950705485619f8b4a9b0b196490a45ad88c616b268dc4c71a3504ae0958d84a977177403d5315a976150c98a495f92be24b2a5ec10729794b5e263855b296e142c3b692d6a97b4c54a5dc5c10a3d52e60438494a96f131c2ad9344a96b10ac45654b3898e1e4c8fa541f923245c44ca89af283e146a8fac6ab10ea47d2108c211262a18344c789af2535508648c9171132a26bca1054b188fe2762900c64b24013ac6758907b0532427aa57c865214d52b61a58d90a95711fc2f153098ede4c248e654a987e63fda971c36325c5505e3b480f5282d529e00d802d0361491e2b39246a94b457c2d985f52355528e36691d4a49f22d4432924ea9433f5c14b8feca93f064c02b81b8a93b2cc4140549b8d76096a57cc05915f152665d084091705525e4b58ead289952562a98668a927172c2944c119d3e48f43068c1093a70dd44e954918b5a4ad48af548f88e651344d7898f262d36462118d90a6974d2c4b553b58c9603d43b493b49a7f398c7eb82991fd906960d28d3ea917105420c8b94a90b0d2c16c8330a907070c20a821680bb180c0d5805ca8f70c6c8534be188322f82a3ccb9708122de2a1ed43d0f6d4dde411810286d70dac9bb5477901a4c82a39c29d07f534b604d81d51a5951be5c2819d178d51b68128439201951ae128824f07fd51a682491d4a42f208c90b5467833a2de2a25c8b510ca48caa18c4730a66124aa17c337285301cc1494aa39152333c55154278d9a1b2c759405180a206caa0ec997123a0842a0bc26306aa0c1a8cac561232950262b984570a0d0fe603a83f8a7f301a40184d3f841234fa996d32d0a0d4cde27b9336a7e710540e18840a7d315dc39752e3a5c600c29eac0971a8a06029e7c69300614ef62bc8180a76b131c2b0850aa7471ad41305395978a0d045ac467f86d219fc1304c5b8402316a9c7c6c104c14dde21193cca6e7449c269405d88be27fc9f9940f00b94cbe299932ea6c7115c2fa8afb013612e29b0c4e90c6d4d3e2ae8672a66317fc339531d859240b2291c5230bc54c4e3cc90a6a61b403473182a31fad4bde239916e9ebf3c5474e81391ebd4b56211828706a20ce28b7c107098a45ba213c83b084e4d1a953c6cd08cd498e3dd8884a45724bc4765207850e0b2a902c5fb0ac619c28b7c21725da45ba39ec73d09a5477e29c84e4a2df14e428d51578a9613149a743c18782178a081c5f3020544ee2fd84790ac612e257dc44515f524d646193ce91f723ec0a744418502110449a504fa4d2413a23bc9fb08ed443e47588e0a21b25a421d50a7907610c44585095907610c49b948bd917a48124c5c4c5131535ce06480630d01302e43288b51ae6302a841c821101e314a82fc287069e0cc2828c56722c1413e4458889101a44da743c0531b4d3a0e315852e9ce719ec1494e1393822262707c05b263938360428e629c1741242334e07874a380e02b82769bff4d8c21083b69bef064c1c04df5907a20dc89b46a38d2a1a8c3b54ded8be6040c95a8bce9bd3092c12782fc9bc3129c9534ddd83260e6c1bf4ddb8d9e09da6ebce63282e40326e7c28905953736083851a9b8f01a40584dbd879e0e0a6dcd043201a1e9c81e4db18d961b342d94dada89222626d5c535283936a616f84049b4f1b4c13b4da3922e481a6cec4810a5d3656432888a9b230b6419b4d8d8cb211e44684d8985b20cca6c2c1310061360631985289afb0e448404d7984d60c1a6b9d2631115346e2b28d1a9adf12f498984ba9ad31b349da411b88f2046a6b2c5470896455c331445d8bea11726b0c7d11129357631e93ec982347449f64be393fe07ea5f0c41508223042578caf117c22f8a49cc5fb0ac624e26adc341169535461008411108135366d48dfd0f4e38326a4c4450b26178a6a2c0eb01e200c2696c11d051a34b269fc36f038a066269bc11d08fa4c9a696c47d00f52f862088be09a53) (ReplayFast.packedGroup 6 0xe9413851f380d607b405842b3856647ca654c18d1951577628183faa37f1b748df42bd809a0af2aedc04f26a557662ee885cabaf121c05955d58fa63feaae9c59b008a235e0c687ef071e235aae8c33f0875573e11995c0ab9b17048ff55cb825a2772a3bc86b10662054a3b85f70c921c4442e55c984662532109c4190425441675a848d2209329648e8a0912322654083876f1949571e20c8213244d57162e195c38b6e0782adbd5b70b3d57060908ce2ab7f090411e81c725b556f695e85e2ab77218c44b52e5a5ca4dbaa4bd497087538063d187ad1c014b9e9738cbeab73192c3b48c66ab6f26644c7932eab6b081c31b53c98c8a48e2457d3c9115d56ce2fb8eb2ab632074a684d6f8e4235baad7c64922bd56b6321855d0a0d56ae29892c8a5b350cc96c55a1837a5682ad4d21b22bd569e3248636ab232054ac855a5846a2322ad1c1c72b4310a496d47958f2a4c92acfc44b28613a7e0ce8e9eab3b0484687510d921a4432a04c60113c54d8eacd86330c4615cc34f940900ba06449fd80ed26c6486aacdc6330c4615cc22d80f30a0d4ca632587692651542e263915108f2141c0a984b8a833180425f517389ee50621d5c6d3075544061cf8eaa8dc31acca8546838dc21cac88041899662464c8b986830311566616387229d63566482682a11d61566612982a71d6146fe8df82809eeb3dd47b5848d1c75389601d8e24ab2f1d7c45f8c66ab2b191c22b85048cf317f433c5593886a04cc45886310c6a14bc2ef822c99db22dc6765591a84607c4081558f825a0c8c9ee558d902a2222ac5c59507015626271879f0921561e0e38224ab0b3b8409c8e50ab0746440735581839227e29b9d3730c6d55fe14981ed0cf555f635d8c6c9b43093412783348dcf1b9c9d38da102db17dc236415782da055c112557b840a08929abc04726ae11426d4c09d014e00c41b18da8a7331d5c9cc477d8efa4d12aaec64b0ed2451a99ec2312ab90dc6355887510160dc499e5579856e3172abbc1f903d6178aabac98f138247342df8892a69f190c9a755738a9a199aab8c04b037155be05c8e48aad3081cab4556d8ebe55ae45f8c90a287081c438882f228549e641788bb24f155a6214914ea76720bc73852e5aa3e26ba48ac967276624544e085b725c9559e3a79256a4ab495463889aea6d34da4458549193fe5242ab2c64113fe37b2982c19d121526de07780f700611a1e0e9867d844e26dc11642558cfa1a1c12a82609b6336c42d9915f0a0217d498251c78d7a471aab1c6c708d9031e39480c6aac313642458450aabf129c233555d8bfe19e28e3c59b17aa471c4024d0b8b9e0f2c8354d099a1634242f1467f927646044a7867eaa1b543413b555b87de0fcc7f955598e520b5aaabc7610a11555642b900ca0d713b414980770bc53ea600f801701693e661788cb69f273e4c1c88393070e3ea27c9cf9307120e548354f939f260e2c7cc5553827a3b82aa8c01f002e02c2aa7c6bb04c2247c8c98729031155363f887f70759552e1cb86bd2a96098222ac4550341552e2cd8925120a06822e4c03b0b92023aaa4c10f2a8f23e449f5545802e0b6c13a51018502002416950fba1f640843379100a407074c90186350459550e0e18216aa8315f42fd8670aa7f08d41da51ff8be247fa57dc60315f600c404e84b8aa7b1084a23553b90c6104c44b54c184060892968c1330482338a485c90b0b3d226e2b5889a80bb02ac301864708ae1a7c2b9805d0972069c57d80ed25a137fe4158dfe88ab530422a5123877a0dea0cfc18d033d41b614c82a321353eae7d58f9b071241b27d5c391070e3eaa1d1c3a3224554e63d387ad22414c2629b9308aa6f1dbca8f542b8c7618f45d945c98b92090a8b2c23322c90536a15814c920f0b3c8db8906aa6b376c1818270a79f092c9e78276aa670134a98c6c904ed54be2cb8591037154b627a830297c717e40d58be29c071fd41be43ab8756380aa95c061006a04e404755298d5e1b7424787ab0e01549e0fb80b08b8316e42e08494aa4b081c4389142a43f17e490f473b8e760b9aa91cd111a2618daa90c5c313f9547e4c789c119492f7e3c3886517bd547601e80e0aa3702dc1f5883310b227eaa8cc3a71b4d5176152945caa2f219432288b71111545641583baaa2713ec3f04dcd8b82373296bd151020a0d1496b55118c7a153c333451993c227a44c78ead0cce19a430485b50a314cfe328863d267d53fe324886511094fee0c881b0a40720ec4584ca58a3e14742df92e69137048c65282330c3e188c29485df044914862a194bd135e53fc9fd4215842e08542e085c30c2a185c29092031135543e0e38231045522a643888a8aa1b006400a837f0d320a4aa85c48d08a1472e40a91caaa1316049664f418ede3d02a83c20108220852a79c41929dd512e43288b30f324c8a098c13129ad2fe65fc944aa4ab080443192550cd153be4e0917129e552f64c791712979508648c9421283b26542da851ea7f7199c334860928394a3e20c8d378a8627de95589af29dd206640c85f713ed32e69478cb897c302b469b4af197c22bc2652c23319494e1e2f393868b3b179c2ce5321906e4c822cfc5e90b3d1c9612687248e2322fc388530f839a4fea495c5331255233e4679140915f4c3c45755058e162172a81c4c90e7d)) (q (ReplayFast.packedGroup 6 0x17f446492490466025450a836113f6294c9888a70a20700740ec802f08864c040d988630056009444b92570ede0254538842f117e43d47d68bf50b36294c40b9102a6734aec523840927664ce49f1c443003a00bc01580252602347a99cce8b22e226bc99c53b3905e196c0ec85fd1a9e0f6c529539184024f829bac43324514d0e7569339a26229b2740c82f11723a02988d56d149d4b66914822111914b4e221801d005e2f3c64592c7903a06c2952c86b25494aae2fb88331a914a9632e820726e9498e32b85fd1a91494e1619532a49b07049c85249906619740e98d48a46718b431385e298f7188c63d52018c923aca8f6c6430ce145d636586aaa2a719143384ded937a25026d9c6b1091a2f52676c2bf2a31302e0cd94c895ff17a4952859e953b04ec70e4a9b9c9e0fcc729451b88e6112c2629431249a146a388c71113b3110c98047118bee4b4a0f1d3eb04ed055e5b98157082e2a6a0abc157035e2dbcae08b632b3a2d9492b8a03140e243475681e3163217bc1b09131275252545b08b6d0336135c5b341e3ab3a2d9420483e716c1055e0f18b7113b215e43ae8a4d149e192c45f8a9d102e48cc318863510ce4804388815726712a76ae088bf153a2934527925307d527662bc875d03a6071c4ec8385117e2a741f5441d883a0d8254ec35b0e3a1fa24ecca4d149e2d842f085cf0c9622fc40b923310ba219c38841e3835e2dbc5b88b7316d222fc54e8b6107ce205c58c85ef03c62dac091856d15fe173c2ef85e113b214a442e861f0c62498a57fc2250c664b1a54eca9b16e62bfc58c8a4d149e56745b28a9d16d615b49294aff8c7a17bc0f18b6b024657045b18aff081a10749f18b6495ff57045b1882b024617bc1b08b651966177c4ec876d258a22621b0c82b06c2495a0f1cdab135e270454d925703c52a7631e9257140e3ab429a8666953757045b14819844a18cc8ba41e3ab3a2d920d7c1af03c6184e11988c888ef08ccace41e3835e078c23b4575838236ca0f1c8c12592078c91a856315aa2dc45b589fb27662dca0f1c8c904622c644648231118207042ba861315aa2d9c90a8db303c6105c5b9461387ca4c048cb8059088620542fe92c911821914a53861326a6221a2bac1c111924b2411888c115362b545b38b6d0be202148ff890f130620641a28b710aea15a45b4959f16d5206656a8b67010a2db474e881901720f94a7f4a9b83820cf456a8b671b66103420b922916e511de23b8b6290333e9496c8e9c8c274c0440a88190c2613d438693428c274c0440a881909ea21748a98884835f2cd44648477035e04dc11b8b630c2623042ff86450ce214c41a2841515362dac91392e128962dca54dc345082a4aac9134613918217fc30991ed16e1184e2ff86450ce22dc491a856916d614c428881370b0e2d9c0839483123a282448c89950a2210540e1813708e6455c28d8a9b153a184c4bf8c0b15fd06be46481af163208d456a41af88ee232459a81d9046e49245b181af16da230420a86452a822d9c96485770ad62da45b5944716e62194992882f0eda4c44adb881729fd06be0d7864516e618645b2886b118256320d7c5f303b208dc32288b7035e55044e485771bda29345b0840916ca10ac676524996e20764485c6451186242a886c575259136ce04285f11b2b44340f049ff916e36524fdc345082e536c913490b8bfa492223bc47725be2dca23bc8c907be17f496488c107c2191423b823724922cd42b58b7116d6356c3b795c688ef0f7c46085fd07b620cc9648a4d149e2d2caff83e10c8a195c21795cf15aa020c23b92350aea15a405c8b6716d63aa4209890b28ee2d9223bcb4b010648541ae84771d3a36ccaf689fb13fe02c2affc3e1163111de5a5835d010636cc74e84771f494c160429304abfb10245b255fb918216aaafcc44b21a1256e33790c486c3256c0e0836092c7084c4b155f7838e08bc8dd5095917242521dbc1c10bde19a44d789b312aa24341db8389275157d620b95f3a5c2489aaf7c5452bdd536e4e0898f0ede1514a6d55f188760f7c90a55ef88320852652c1c70242089210ac76f194a041c10a5135840e44d421685e12a4a08a2a84c1331a1d140e28180c8a4bf08cca8451fb833a48f28f5c5f123d506be322867123f6208c92f91f926ee06bc759823709ea15f49a94ded805e00740d88deca28b192c8a243a38fea0e8a979c04b25e553fe2cc95ec8dc300ec370525f904653fa6a7c025005e075c6a44c518ae6142a597c08924bd24ae7458eb7165d236e225892a917b3f041528fe484e70a8c7e041e3a64a2194914882f0cb62d2c2fe92c90c8a236c45e91490afa4c441ae81e310a6204c40b827307d60f1c1e289c30942178c6d28d2f0536353a46dc64525924c94432882f18a2214c3e288db110a4c443b1872298a348a42fe882f10ba205c62853118c8a17f4442885d0f7619142fe888526222172485cad516d217c45b6844b121650c4af6898707b6223c5b181c123fd23ee04188faabdb579c5b055eb8bde57a60e0912ea5a74c0440a864920924b4a945c1f503d2178a604c02b005e08349ba4c038a9e4a2a57fcaff1806301c97b8c08abcf06745b655e5838645baaccc4a72b31578e27b8de0aa930314289954905ad57862f183cd1ce5577e2fc8eb297ab01145ea427180ae) (q (ReplayFast.packedGroup 6 0x53549f689af136226cc50394f3122225949328d61020a042c08485170a2a18340ff882714862a545498a0f0b8a078404089a7089a1242521c1e10876022419e8d91153128e60449128946b22a49a183e11476290ca268419135e53bc1a981051b2228d2514d343146e22a45558a29156e2af431e8a390ccd28a6a478a2895574d0c5554829a6862ae4532876d10522aae542948f150520a69a18829156e1db455c8361145328a453bd44d1473084c4d74829a6862ae4532876d291e4d0c51c8599105128e63ce8a77131e26bc6d5936f0bda28e253bc76d26861e749978a390f12258c55e4a37955e2ab445cc5ed265e263c51b458583761bfc2c248a9905e22e44544a29955e49ec5624a17869a3642449c63d098a5124aba8893135e16dc3314585942e00940158135142a197c5328443088a28a42c286010e3612f403e8a77020e291a53bca47117e4f8c2a1936f135e26eca5e88ff0eda053c19e9107149d28a62a18a47020e3cf432f823c942f299450a85430cbe0d8422184450b12285c0838a8515022a24455922f068a2fc49b78a8b150626d43b78601096e27949b54a178cbe1624012802b026a299450a85430d421a6c5148f7311661e6c7b7876f1516285c5624a298cbe2a245618a17847a480a4fbc429139f56fc68746ff960655a452745c58dfe1acc35784e28473213c81942118c0212f20ddca65088606ec58182110472285c9808ae30c76179c2e290fb1452198c4d794b3245e28aa2e2c64b003a00ac61f959701f108460dd865f042208e411e823914ca150c581801d005e00ac01285c5020e0f8453e89f7150629dc544927b139e2a2a53bc5ed299626bc4c789c114ee48bc5454a7790564b624fbca650b8a041c11c802f003a00940158b0307c229f46178a89245e27ec54549cf87d229dc20b833f292d171601281bb005608e409a8a65160632845ff85c513ee273c9478aaa93ef197c41788710d164c524e7c5c514ca150c20a89f68b8b00940dd802b047204d465084431e76181400e85c517a6352465d8c2f10922a0c79f848d1c5a0fa405a45c5804a06ec0158239026a32845ff802f003a29f458181bd245e00940dd802b026a32745328651151620ac65d8c2f150611cc2f685c5133e26544d794590c12273a65dca8b14ca1a8434d8a890f363d02108c211145d08e6223859319762c0a108c23903762c0c108865f25ce09044a652e78bde29942a1865f0d16198c4d9890d1e5607048ff8a5e9e570074017802b004a025211cc2110c0249242f78a650a86197c221801d005e111401580250d16198c4d9890d012a0704af58a4b0e4212f403e81e084232c0c0dd865f14ca0074017802b004a04d434592ef047206cc9738c2f148e17bc2a1865f0d16198c4d78443003a00bc0158025020e0844a7a8f3b1e561db42068d1f14e2166c3b78f431e8a29d441f9346a5cf291c0df941f14bd30be2b88c2ea5b31dbc97341bb83762c0e1b08a5a947b105c66541bb96060f8496c865f047648bc32f93410d1629940dd85310af2199c4d78a75296629c20ddd22f14ca1a8434d81bb0f3628f453a8a710ede40c2922c6fd2489384e4158a891156105c3b78e1326dd2c0e917801d005e00ac012934114ea025432f868b16064f8a9a0d2d9148d4bbe221801d005e17dc3238eb3258e304e3238c12a5b3111c2c98cbaa55f20bc45c92ee842306fc083854328420842751cea307123922901c5392691441e3af87e0a2070b0470350fb8a8615045144d65881e4e42639d41b26324cba5f8c54126de26cc93289b112ca18ec2f68473098a112cac4948e94d3110c4e49107089629a2564c435204928ce5528a32958f15e407a9556957f08bcae04abb84664fa2219c43324052aa632d864510ca22dc2d58c08954b02140418a9294f7179c6b24a3faab6403a51ec53b0a82297c9a18a7094732b1c9a18aba946f26bc6d54a31a682495a50fc0af0e4231ca455c44326022a1a345c68b14d920a622193011575113e18c88aa86c30d84518844f14720f6c2048a36889f28c422786571052291c20883ed14ca00ac0128bff0c8a2304ad28c09026a287c43291029463113c4148a470386195c10083ed0c8a3024957886514e9113e2278a6c90530d84517844f2bf629b23a1c76f21f5113e227874310520f9c2048a7a9417104c56548298e86282c4148bd3037a24dc8b889af22624f8a505c41114ca49544f68541157e18ec96c48298402104432f844326022b245ff800508122a923a1c361089e28c4100841108864e5c9809255147e290c5f89229038610c451c444fa576113a345c63b27c5113e1b08a65088610f49808aa91416290c51f88630826179c31d939726de4ebc9d689af147220a441389c124922b2c44b860114821dc451d88bf085e43d4225844f147a1a2c3ae89cd0e8643fa9cbca650a822afc5204aa98c0a19740e38d49104a2ffc221930127662aac554886308264e5c89853b388864c0400e802f0056009468f9131135e270492b8a74a73f071c5e952d988864c045635263905e4b6493153398af630ba1b0d33906c229929a1c57f185d4c469cf903c9597218c3b7889695932b2c56493e11555440e08384371ecd0d861b08409003a00bc015802514ea294c30c83db01290d8600e802f0056009452393e314ea104c8818a072686) (ReplayFast.packedGroup 6 0x18ac2e8891f124e2cc44738ab5195614a4030814115e62bdc29e808e956b0c6c1898d8b07f6352a556c6e5155d1f563378cfc8ef30d2c12f450398820a9c562435d8b222ab212fc779159a0abc6a582c71b061f546208ac10d7e00e41ae8ab50a06097a566c35d16952b1642b8d828fab0d743bc82c516950d766c98ac10d7e1ff43bc862d0c3a0a545598d8305360a9c4468d4b18820e4c3ea835d062604dc0b48cab18ee31e2561c61d0b8e1f549c04ac19b1e213c6c94ab983ee33f23bcc7791ae12ade2cd8cd4956b16441c2838d072e35d466a94dd07ba06d23bcc5950b2e364c5598d830d6a0a945a584391aee2ad412d892523860f7c42783e506fe363c3bc8d74956b165c1c28387072635d46c783bd28a92ace42b8d92955f16542c986c326b52ab6243848d091e35ec99b8d7e9557018409f808e8127164402a95632bc6121c6bf814b01252aa631585910c3a4cb42344aa5954a33f2553c0490b26165c06593f8954b16442cb81ef0365137626e8de6879317a490743c7878e0f249194aa3a9e626ba3a7c43b0e9e225a550c8d90e912a662ae823c952f121c9a942d38e560b4a54ac72b01820b4e1fd91b705a52a4e01a8147011d2a46425888c906f20dc8d44a8b840e4d62544c0851d5d114e246845293471abc36d89cb13461c0248ac41912292a1602291c6950717846854a8190e252d253ec0432a9529ee01f957c94f310b4a924a65807a0682521c41124a9090e023824286c30a541b04711917e1c4235ec6bd2ba5290631e8c02947717ccab24a39934e2fe251bc6b92ac11de61c68778946b1aec5804a338c7a29ea514c8c127910e3e1c78ca8944301f4712415982b245ca3bec3910ca91336266877c943f1af45ea4a19916a47ba507cc87010128360268cec93cf0bec57a473d81b61cf24d3cc470101267e3c690f892cb21c455149358bde3042488c1c31bfd242e31f92c0915f17b4a4a48ab8bde48f2454c645126922760fb82ca8f231e4439f4873868a4fcc21d860d12d63ab49cd47ed90e64c823a5c2c12a310b5635984e105aa1eb43f6874a84871b049aa824290c3015427e850127ea4d4a414c9cd13a2464c8c08c17000609822d6c6470b59209e413882920ba0a7c83d482985360a5c8694827a13e424c152904c8ee714d458847718d76517a3a1d4410e861e8c3d390368e87401c3cf90048dff23d44744681890e121233bd043206a1e8482046678e560fcc16845c58f32564a2c2c4350f3204cc4579593113a4da228bc0f50ec215e456387e3289e05fa21ec6450cee454c2ff82368777192495240818dfe02045234361954a0224511410b94662862040c36114b602041dd8a748103020408586ff087a29c432b8bff121514562c092c888eb08dc464443d94ca1064040810b0cae2ffc1b0843d0832296c517927703fa113632b84470b26191462f443d923224744ca8a09278e16fcad58cca8217042c79542158a8a08521ddd2790101042e04086ff06c229940e1841502160eec21b92c90a6210f488693390b022abc55692f7144110f61b08ab514ca1a8434d8ab30f361d0a1ddc5fd0cae20bc5548d4e8217020493c810a83771914acb410b882a020432b8a65088e164c53a810b2592191443595a50a6218dc50a81fd253a24644ca821514e2443499c8a6322ae297a085c4150cae110c00e84470b2600bc015802526022304322886b1a3e48e431b8a2f0bd6294c0fe8e9e810329b4040810b037507fe48693a8837706ec9168a7483770d8495d8ab482170d8452d81bb0b0a02045318a650a6a18f4262810b03fe20ac6d6882b021614d431e81370ede0eec085843d0bda11cc29a863d0ca2198c9d689af1366183c4c78caf13420414ad0443dabee29049a18a3a877720ac32885ef0382198c9d69129135e26cc4dd860f12aa24344b6899f07764ea421d847308ea51cc01b829d0d0107fe8dc8a56821746e420b8a56821314d431e85b70b7e198c98c91cc810316140dd8a65010204240858ac303fe2b143b7844312c64c0456041ff86c248bc557410b83761614040836114ca042c0ff843d0a6a18f433389bb12da20bc32d932524521db42068431146e18049208d4f143e2a4221ec1bb0b0a0204917810a83ff042c1b0922f1565042e532810906c21a8434d879b02162acc56685350c7a10643338915135e53cc9708105172610ec19e8d911541042e53281090a6a18f433389af296629d2084c02f003a0094015810914fa0d845408a8514ca042c0ff94fd151507fe29a8e1282171a8434d836102162a02084c6a10d362a245328a8506c22a04084810ba45e1e6a084c535084e2a2c3b788ab25ca0414a568a78810316140dd836114ca0074017802b004a4d0c55c8829145202045428a811506131423985ed06a636ac4d789b11366263c4e0896524ca32bc082810914fa364453c410991522a2c9a18a830bda18f4506843d12fe218408488aa810329941b081bb0b0a4d0c55c88291452296c454808114ea06ec2c293431572042c55b8aa70c7a538a085d343157251344d792e11e55042622584e317d61242040c8a926861e7451a85ef037e02040858669135e0424a79410b958a2af46d58473135e45c44c789e70213041496a4081837e02045628abd152e18f451c4081837e17bc21e87730ee210643e8866913be)))) (q (q (ReplayFast.packedGroup 6 0xe3c469893d059d097e0ec8270836f464c60b4091809a0afca93408b812234ac0db83a50116024469581b7049318b430e94648117335404581b7012234ac2c884fd1af60e641d38d750d7a363a045c25f1ae206dc0488d2b01160054135804d04d22d2c62082a9053a10e46c18d4b1aee0f1462e408b8b22165c04581b3049109c60ad8dc68493335430e81b7012234ac315859107320e9c6ba8d8f0d7a35ec70791a7049212a415f850b0ed24612124c591012234ac66a8c79036e0e646ba83a71b1e1af46bd8e0f09aa469c3f7818d049200f4045825f1ae20e141258c41028a03a447688e9129e0da41f78d77050609c467e428384be35c463c8c41028a32ac03080bf118e284c2b9817e84e3164c2cb8223023208da045c25f1ae231e40db8385012234ac0ec827119aa00f41cc83a71aea363c0c6819f0fde2404482818b11de23941b48c5507de32ac6bb8ab918820514a8e80090652022c14e8d4a84e306dc04883a51a5506de2cb85950c5a18bc0db8397080d06de12f8d71036e10e46bb41b78b2a165c1c08d7504be35c40488d2b036e0ebc13883c51a960a0c02680571882335414e838916c209945a6428398f2097c6b880911a5654d438282bf1b0631040a2803507e909c63808c41012234ac13c8d8700a60ebc12f8d710e0a0f146c18d4b05521eb4357835d00c61b74a388282836f16542cb83811aea024469585910db631e40298703071209c40db8cd48e071b6c63c87011882024469582791b0e014c12f8d710e0a360c38187ad06ba303445f8d928e0b0b04a9847038b2217442e384bd097e13dc7074701812234ac13c80911a5618b430e8a0d11191b6e12f80911a56037c36d8c41009a0afca9a46db8b2a165c1c08d750db6352c38080911a560aac12f8d7101be2d845a694e70552005462e8d828e03024469582ab04e11b6e01a825f1ae2051406f85950b2e0e046ba80911a56164436d838904e2335402b81b787d206da36dc25f1ae20a7403e80911a5616442e885c70db61c0470791a7254254b425f47019b061b7412f8d71053a018c6bd848d011e527446f46db812234ac2c886c90db60b044298e071af62fa455b8d8e8db7097c0488d2b049616542c985911c1e469c95091c50e321d5418143f584be35c414e8063012234ac2c882831266239c0478487091a469c6bd425f812234ac15d80911a5618bc31685950b2e097c1cc8381072f0dfc1de840484bf0244695825f05ee18b430e9465012234ac12f8d7504e20bdc6c382f518f247146bd84e10c3a18ac8e2850d16f509c60488d2b07120e2c66a83ab1b1d097e0488d2b04be45dc04882bb1a55097e0488d2b1b1e097c15d809104e234aa12fc0911a56164466a82bb230a2bbc6bd409181221b6c66a4091958202441fa825f02b633f2180c04f2945097e1fa80431566360c35a839704c2249c5fb80910e02097c6bd8a1f091235fc0ba8cfc84bf024412f862f0c56164c2cb804f0602352c126806d1a8a4ada380c77907eb010c5598d830d6a0e5c130891f166202443818d7b0e0a352c18082c507e90c065598d830dba0a6c048804f125226b448f8b3104be094c2c88d71281632ac180846d090e12a438087b11afd0c0634a86cd154e0c021facab31b061b7414d83f5281632aa1fac091009e0fd2382c091009e0ad40368ab901611c0635a829b0dba1c02381c25f00862acc6c186b5072e09844938bf7124a241448f8b310122094c2cd8a1f090e1c0c14a82c5056a352c36e940b19561c1497a804905f91c1604882b5058a2acc129889d19f91c0e05c81d903451b6e048804b15490fd655c8dc6855f121c05c4093863214ba048cab31882097c1298d830122123c1ae87cb1afd02466c18c4100720a9c5798929135a1ad40488d8b0db61c0a048cd8307ea04dc6208039054e2bcc49388e7012635c4157862f0baa1c146558061012233f40ec823f063208b2382c0931ae2360c6208039054e2bcc48f8b3115690fd66208039012635c41538af3124e239c1fa8d7f123e2cc412f82530e0a0d743e5c7cb06091c160478061156a32aa1fac48f011e01840318cab0626352a049cc4100720a8c5798921128a0fd46bf814b0126362c3d48346812731041fa8d7f00720a8c5798929135a249c47380931b061ad43d8848f0e022aac36e8cab065a352a049cc4107ea35fc0a5803905462bcc49388e70b221b940498aaf049a006c6a58063011e121c24595631af5024e62083f51afe00e41518af3124e239c5fb833d055e097c12985910ba2171c6c38301146e35ec3638055012611b469481d901ea090467e43f598820cf438283f50fa91c1662087050fab2acc6c14705854600e4579892711ce2aac6558929135a247c59886b51866362c19680c91a950fd612f825306ba1f2c18042af855e31046b887d507e9140e36187cf0e450fd601c82a315e624a44d6861d0b8e35fc3388ac505461ec42478704855f310401c825f07ea140c14a82c7055e2bcc6c18d4b124e24a403188e7135a1f546bf848f2a522a4c6c382f918f11f563ea8d928f971644243848d1af613d495343f580721e745618d870d761f6c6c182a715e624a44d68d930f961f7c6c58d7f0db60fd23edc61d0b8e1f6c3ee86708a071de46c987d5188200e42818acd15e73bdc35f86b51b1e214c6c14acd9afe) (q (ReplayFast.packedGroup 6 0xe142c9859701c6094c34686eb19ce0aa46188275809a01b4656827484a70e14005808b01c600cc14a824f0c5a16542c9861d04a630c41548ce7074e1b2435587331119094e12780df0c5e18b431585930b2e174c2ea861d009a01b4018831f063a0b8c16d9545116208b466f91850d9e02442868bfd17b2107c60340e3849e16542c98591072e334415282a319ce30c418f86eb289e326467080bf02761b0413089272336038c0488733247d00ce005808b064e00ca0dbc29706b9043642783ac8067002c045803309ba04340db83970016022c1c280bf02763154476918104a60c846938a7b1ac5094e1278aad04a619fc3788d27054a357a129c38504a60ec226ec033036e0e5c005808b070a043462a88ed2302518c1d8c3211a4d04361908ca68067002c04581b7072e093c39c8033070a0a5c12c892723360c9421c810c8067328c62a88ed125e00cc69e839d853e5202019c62d0c3a2ab4019888c836f002c04583250016022c1278739036e0c9c190839d087235521cec439196a374408682cd853e48aca4041b78b2a164c37286c90d55043666f8c8d1969024667584e119c100ce2ca859326cd002e0db800b00660b34048810d067a037c1cc82fd16e21f246a3410d801602440868033018216542cb8399068a547421c88e91a6a464c1de832f0706328c1f693aa8123002c01980c1070a00fc04883b1073a0d1467886bf18d90ec601f825101820e141ce83b1155a0d14a8e88ed2302195413086bf1c210ec61ce803f070a094c493919b01820ec2129d3a304c21afc70240918122094c0db8033059a0cf406f82fd16e21efc3e48e14812300fc06083850d7602441304397807e00f466843678b2217442e384dc836f002c12880330182037c31585950b2618741cb8ce502920d9c3968aad19ce1ec40db84d50a0e1b3435586d90de2334c14f834728b6251c000948c836f002c1288033072e0d9c5568ce5059a037c2c885d10b8e06dc26d8ce109bb528c953804f097d06de6728251155a339c3d8833d036e30143de8cf286cf339406f861d059a0cf4315830306ce33aa1d9c4db09b90e5e30e8397001618b458243978016094401980c1059a0e1455683971be20e6401e833d01be0bf469d93a31bf2249c3de919b16e20ec61a2951c872f002c01980c1007a052407088ed2302037c1c28439072e0ec43d88b710f7a4e8c1cc8d468763094455683851ba20e6469e8259052e0cac6af4397859a0cf40dbc39905f9002e019800b01820b3419e80df0b2a164c66e81b71b7e0524a8e919b12920e5c39683b105fa09b412586ab155a1bc46e08d530f620a7c1a343b1949a372455687bd1b821ec45b843979b7e037c315861d1b860c0c1b3c50b180106de0058cdd006610e46db803d0182037c1b3951d11da23a48c983971b86031c0db4397a31e0b343df8397076215cc26a84f51b760ecc6e086e1189205d468243b38dca0f9428143b1859a0cf41d88dc1155a092c17e86a2876324bc8c0838507624e8c69943b18e5a16542c9824b0d9e1aac3788d53053e52040db43978e5a0cf42ca859315aa284417e826304da2ab43558ad31b821bc414f8d5286cf04ec0dbc32f196102460db891e80670d9c019800b01820e5c6e28cdd1aa6193401e893b127e24bc8cd94732a3a31546248d05026e32c40348090872f0e641b3c03301820b3419e836719a2350c6a384390c9a34d449f83352336547467a81370292088c1cb823c86cf0cf406f82cd00660e1400583b105fa16441ce836707660a5c15282a31ad6357c61e944f16da166c6ac43b3870a03042ca859728c62d2c48f83d723260e0c1f682ce876303046e28d531a66193414b84e68067002c060843906ce00f40198dc51b6e3414326893f2336547462a8145196231240fb8364806700f421c827b059a0cf406f8385076237640198d1d079e0fb41cc839d05fa350c70b8b630d7e0ecc89289591986232c111948316690ec601e843901820e14326893b127e46048cd951d18aa0cfca3183991a6a0ca46514367801603041c28cdd19de19341cc839d127633446789181181d0a0e35f8260821b0e6466840338b2a165c6e28dbd1bb1002e01983f30c5e18b4166835f080e0d9c0058cd308720a0a019c3f30c5e037c31682cd06be101c1b383b1193204ec31580dd0182002c66982cf199a25044de88d9127e23e48cd85d119de14bc3958cf30066017c0869549041e33943379474806710e466f83c519e604ec12680c10b26165c01895790066339c07187a709aa46d45f689cb055233946758c3102ea1f4c337858887630fcc317862d059a0d7c20383670016334c21c832919bd0d9e166833d01be2d9417e826316a20304167893f050b0cfc36f400b8c5a18bc166835f080e037c1f980c1067a0b3c49f919b001654745b2833f0bb20bf2005c38507e60304167893b129e24bc00583b104f60b3419e8cdf050a33bca398c31199a07dc19a836584461b6a142c38507e60304167893b129e24bc00583af0e0204dc0a2813b1862326466681f72331002e1b2836700161a14142470187e60b3c49f88f90c5a18bc166835f080e0cbc64c8065021a083c21b88a719e51b6e0ad82368cff16542c9935c87eb088c11d43978cde34ea1aec29f1a790b5e49d894f071d095612a867f05ad0a0e1958cde84e3) (ReplayFast.packedGroup 6 0x15d24e7c7610fc510b621689ce97fb3e047d2866f1f412fe60e9810d024234b4acd89dc97e3566c1b149879572022446ec8dd130d2fbea0982fe97d7455c9768c5a837706ec0d74be98f5a40b25ecc54b000d2f5648695e897a704cc67149498abe451482489488b7331c44d794cb0b7216dc90e4b1185ba540a582c5431056105ca6d93c70ede26bc502941d299518e631c92d6960708bc4a64af781ee35e257ac52f01012bce2a0951e95df04849c68acd81da492a562c5df25b52b0e27b830692ff17bc4bf926f0382280c503890d1d5a07840a58668958349bc21d860b26951cce38d80ab0e65107e20f8aca957317c40449244956f17fc11881c703f52ad6016801b03e206c2545cbcf09ee27223f3c65d06fe0deca6e87f92b690d6e2b68a8b06b61c743c588bf0fcd2a2e9288a8b07d51e0e3c194b09517048c2b6842f15152ace0299530955f151ca264aa5919a221a549c42915171e2c9fb4a7b8c46101a51fcf91072a419251bc5f903e65242509cc9506611d5e3ab875d2602473c02c928326a52746435840683af06540eb49bd891a19524d6c4fb0665149e22284470a4e02024c5c445088e02042b6930292b3172caec43c98c7e0f224a7c64910ce2034444436786ce009c00b8649280616cc2fa935289f71e2c04084fa8ca319444c549498c62514493449478b22569a4a2d4a1201924ce00d802d0371244e01080150371240e09684c08b6719242d94901809606c247cc80710261c74a8948ef898a242a472c33d029604fca6f48d386ce4fec9e048cb9c960a6c72648c78ab24dc4895489d8c864cc2437c5590f7121b631a862327ad1f6e1ff93c508091f5632594c28f97015c6fb869104ed1ef651f955b07e23fc23bcc82f253d1d1e32395b28e7315cc3b485088e67180c94647258c66188c07985610246141c027817c8e332194459888a8e071e843d490068e031d8c28646e19916470408146df8ad24b3236dc42d15151b163cf8bee8d831b040a1814b1c591b0672881411e691afe8018e59028a3b9a351c6b5054e3bda32ac2a10ca90b4e060829905a51a1640387fa8cff192c2854655806a35ca281c5f70bc5137e323928689bb222c32580fa890b21b44378c5327dd0fde126824f06650ece00a92f087631d841cbc0f50a150d9e00b92ca86cb07c47c9435d8d8e1b14759434784620ed213ad21103f5097e377848484b32ccc1188b5a8493071c1188226833f015ca98410d83a6048411640e38b2e562a048d2e1133100ce6b68d4705323192005c2490122002c045803304be0432019c275070a038c0488397033e096449489ad006610e46ec8dd10d6a244a13ac8570491097e2ca859707ee0ef41c14249870a038c0488397033e002c0458259124e466c62a8cc908720c8c6ef41b78d8e557a0cfc0911a8e02440198d43036e34f43d380e3067a037c124819f060e2d743e987611a760d9c5aa84db1a71094e25492ce833f092404880331a8606dc69e87a7072e038c005808b067a037c2e885d3033e328c1eb831f0dee1372124c0910066350c0db8d3d0f4e0e5c071800b01162d2c0cf8ca3067a10e467a8d3507c60c7c1b282ca833f04ec0cf41b784a602461f2809101c600cc005808b16960bc40db8dfd1c0209220dbc03301c60244005808b16960bc40db8249aada2d720dbc33d0f5a35320cfcc5522f20d1a048c0df033e0ec40718033049206dc048825f04ea379c2c882c116b2166c1d38e1084eb13843d18dea84bf2d741318b708493037c0cf83b1036e0ecc1248de30fb237ba124c0df07620ecc2708df30fb238520dbc0df0c3a067c31583b10a1a038c5aa826316d1067e005808b05e21ccc071824f0b2a164c38b8b4a81c700cc005808b0ba2174c14a80e3033e0a7412481b706ba0bc437b8cb718ca30c4427827518c106de0cf81b7052e094e42b8d468493067c14e8297067a037c31585910c3a09240db8c391a82513c2868d3909c20c1c5b4419f8a06038c06f862b0b22187432a819f1c1e469c1d8850b1abe12a41548c3c833f038c32a8d630a06334c01e80331ace0a5406f83850c5618746ac850d0d72138412989d113aa463c481919b09be35ac1d08c5501d22da46a98ca7028a09ac0cf8c3d04be33e232ac50301c6334c14a800b0116164417891851ab235b443e8aef1ad5140e071862d0c3a349c1528d5f09cf215c429888884a71e8c39384e10e8d038e12980e30066002c045838509ce1a3437585d9007a18b42e98655063a22c433f85d5052a0c7c317831d045a16542cb82a5197a374462a850311da1c948c0804f04c21b046f246558caa0f1433fc4391a69195615283c5087237422ecc5d9054a0a8c62c45d998720aa469e44e784a618bc06f82950066002c045833d0c5a174c2ea831f063a22c411683db052601b4273850309bb16542cb82d909ba50fa281cb6316e6108459a44e79a6a0a8c62544dd849e16542c982dd22ea0c1a129c00b0116094c1ae8248876318ac2c8861d1c1e469c253850a86bb093c2ca85930e661b3c355425381c60a54005808b0b221bac12982a9074e381417182f1230a2db42cd8de485c718b430e888c84a7038c14a800b011618b430e8253074e318413a82f1111909d62c8918516da166c62742538d1a0a54005808b049e164c2cb827481c70a54005808b049e))) (q (ReplayFast.packedGroup 6 0x7640418d429c0318fc0ce844b22fe47ea6ffc909247937f637e8b1699fb1bf47234a138f2e4ffa198c331142600c208cc34b023233f220fc201083d2b36566850893031bf44c08ab89b3717646cd4df98c5e0fe26f9ce51200a0a9c7e24d279ffe3b940a28e548237046c6934903a7ba240a664ccc9260d37c63b78b249bdb106420b8b389bd70d1456a4de786820d145694a01883228026f2c5452a6d378e090817c91b718fc46d4ddf9ca2400424690049b8f050c0a48e1a9b8b051c7674dc39b863b540a38f6e8eeb00e4153848f0eea1a8a6e1c14102723c8a6e0cdc11e0e05047664dc18272051c7aa4d538796354a589c7731625114e03686052afd06a60d484d6807700ec2294dbfa4d21fec89b4dbd809a09da6ddc1cd298132a62228447195136de466885c9b5b00641bd4aa9895e013c3918aa928a61b9a61cc76518711dde6f6877697db37b45f6485590aa221a6d5c5e1297536a60b393d29b27033c177938a85031b7400482808ee321949ec458d890e16320c4c189123e1dc24fcc06b13f1363e0268da69a9701346a484b30b1602d46a594d69b17360c4454d878bee18048d349eb8c4227aa227c82f089e4c8a6c1c62125fd35fe31193349af7071c11644ef89de46f2362d19f0d8935360608d4c8a0716442814d79803e005c05b44dfa356137c8d34d778cba56f26bad2bd04591bb637685e29ae7123455543fd87fa1fe41c140e980a6016c28640e581ca000c0744d7190ba20cc1f54d6b826a35ac8eb44f1846213c26b6c0b501721814ac04d6b80e204d2341d1930d053506375885b1a8130b6036804902d630b26b3c4870b0d358e243846a8ca301240b491f281cf030432880e69a9701a46a54d4989663522586cc571619357e0f99434857301b415c8b0c9ab300e43ff86a29aab2da429a8b6a9a931f146a44d53879a178a616d1f3016a128425895e0961b01240b58c2c8ee71dcc5864d4f8012023a15ec6cf05ee0af26a6c0412b0611426a5c15f0169352637282c324f934e669c88e89a872b4c58b808516a53506424906a9a7b02fc09c80e09a7717ac8fd4d39a326091a69ac0491b8d34b66748ba3082e2e1a278c1c709e11076594841d170116860ce85eb0b412bae30c8b92832f065c31b4a0188262baa328d1ad0c99107e43186511402107a34fc29d20a516b62d6869e9a3b0d2c16c8423290a417c1478d1c94270b6c50983369a570d6407a93bc88431084a694cf990ea33e2694c18f2805349e0e78d8c8cfb0734101867c9a3b108c16c93cd229e0ddc89b8c1123c52c46588881a95274d4c183456d8ada2a4a579c8652625230e3b78af2887b230c2b4843c9a17105c9e34cfda7aa060a4d6c28b135913c62788346910b49a44424cf9a7421012678c4c713b64baa51dd2f31475224e29a889293471e7c4d14cc78a4e331a57dc0ed15f52a4e0998a928d8b1abc36247018c961c0239cc0f50e71114e359845297db1e945f64ceb8d8e33aa541c5d5150513ee22284fa8f970e7c3e546a380721a8a342c82d0d090436217810c8f031ad4a2e45ad8bf216b22b2c0552bc513362b284cc8ef74c943bd878117be02044664cefa8d636a2373c68d0dcd33b6a3592e28a2f0d6428b4c738bda31ca675c7dd2b31339e03e8eb099cb159ca854ce1849e563a54ed39d2b0a04fc54e4cdf827638fa66ac4350909334e5508928999f3ac40034cc98802107a661c73d0809171641d85c48d3f15c434f959495f715e48d149db8cb220f4a55469f89961a7c22b8571034e2bea4d2c4c5134909d60e3822f13b609d227dc6930d4a13ea57ad1a5116122b6222844715e9121624288ac910b44dc90b4757902a465c32488bf23d221ac3ab8884997b205441988c10206322c02c85fd2846272442e82370aee378265dc8c12b2121ce20a8872996f020432c92aa996b17b433243b18af20ec2498c2d91261269629989a48b5b06ac2d64cb1999e32be60794e88dc341243704cad905e1712562c42902662b142944ca58bee2074ad44ca3a316303a467c45f0b610eee32388ce84fb105ca2340bb8776207410385910cba21ac05d86491945036e1178ca4817721ac103827d0cba1924103859110d618dc8cb930100b220542fb914703524d4c8e99427239e02ec01880db07362742655c8b310ca45ea654c5290101329e3b48c9086630934127833085cb192c45982e499474c0424d9146994315cca764c9d8b9e089264cc4f10ce5146e2f485330a353236040811891ab151c46a44fb89f6111c9c18080990f18bc1164c798b9e178442e475d8eba55aa5ebc71b0c022f5a636c0f526513186377915c98bf217c7134c5b8c9644b23b3c7670a12142c22c92e898b315749594c5381de03dc95e932a9897190c182850d0a1615bc8d34c49840e10a48a64c478266568a343c42f0d0d310610384290cf930fe2398533131e4ab224bc6fd092d1d9e3b39488926350bc6c4471388e614cc498435786ae1c4a61ec435187a4f740408902987b10d42e281330bc208aa61cd1e70ea64822619cfdb200a0a8472844dd89ba0c12617c2ff15660c0a608c2ff1d0e0c0a607c7990102314a606d183146929e64178a78980f0f845c944f18c460892212c4f10c6a1092602c12323292ae629e8ab8980715dc8f64249868e188c12447138eb61c4c3f44c01882e) (q (ReplayFast.packedGroup 6 0x2d9c2a38b6888b314c422f8a4f149a15042a6855302ae2dac5b48b67166a192c2638601268a54049ef8ce50eda2db45f8845912c6267c5b9425d88be493c92e8d5482af117c2a0854d0aa62dac5b491f716cd01760ab85ef0cd226ec4b689b3121a26bc8b8805d16e609745b183db16c210242878b6484bb07641d793a9087609745b085b516ca24ac88c45b587ca356c93d8b7084bb32acaf3415780ba2dcc2da8b61245210242158b6480bb01740ab8b3504ba16d61f38b1884bb17bc33489af136626ec4aa89c1121a25b42da88971132218c4158b6504ba2d8a2dac3850b6a257e2f781c12a2a495c21d81e10816257ca39415780ba055c58c913f0b6b0f6c5b1415787ce01765b0805d0b6e20ac5b18669136624340ab8b352bfe34ec455924316d9055e22f91b92bf901765b0845f149a16d45b183b71632278c2f385ed16da2d9c02e8b690c7a224422f94e302ae2cd24f1c89108be055c3349379166916d62da845f0cd226bc4e0889510c62d948dc8b351ac257fa2dac45f149e29342da85e70bde17b45b68b1916ce072c02e8abf10662da459a8d8d14862dac5b293090eae2dc20abc22f02ad117e0d78b6f21ca2b544f18b3513ee2dcc22f883316c64b844d7951129e2468c5b48b670ab2346c5b8445fa3322d944f181af047a27dc5b98b3508322dbc48a8ad508be2d9ca7889af25c22d8c2119025117e2dc46f5843a88bf46645b289e3035e27dc5b98b6f166a439423c845f16da18ec2f3913112c650344d789b30eda2d8ca79890d08460f840828b190a5e34ec3198afd16c1117e8cc8b6510d627dc5b989e3166a06bc5b78ad521ca293c5268757232e4c04a808d8d08be2da46f9818f0c7a538c5b1842303aa33b28ccc9f716e6278c59a81af16de2b544f68a430c7a18ec2aa919e93ef512c87249e3a1ca278c6568b7293c7439409981af13c62d8c8cc89af1382495c4fb8b64a33306bc5b790e515aa5444a788b6927262d9a4f1c1af16de43940998ad507be20cc968945703a610bc90a860516ca08b4209862f13c62d9c2aa9496a1cb06bc5b58ad516de150c8728b3523322dcc8d189af137627044b691a924ae105c5b294db2ba210a45b88b4b117e0fa41209024a3532b545b78b6b0a86468c4dd896d23322dcc5b191a916ca104caf851a996d62b545b790e5166a2d8c0e983e11881468e9b794f12a22467e5b68b672a022da28cccb6b15aa2dbc8729119a5762cd2889c3f11fdd4396290928f1a6e1db45b9841508222d8c2138b64a1bf0cf48898c7ea1bb127425685e286bb192440f835d08c21b5a854c405077a274275fcebf053242a2265c0ed099619fa86acb4d08122d423d0cf4121a643743d090de9e833d043d587a521c93d067a090d498ff31fc3d487af2231444e3d387b1222546560ba815b195248328c2c30f061a22b28bfc5ef0bda2c824e7c579139d45e610582df13a11bfe07a86470dfd45de5d0854d1731125604484949943115c6504c8d824a32328bace0323e20df2827c649209d0ace8ed82b2a2e718b431393a724d14576014801b01f637a27afd269280d3b5e2fc91c5281e369caef460b8c16108266fcf5f19be04fc0a28ed6a2af111422184b699f31f6c43a83630062100c1bc8cf8883b2e445e5841d173d45368a685df090227728a6d1550a5e18cc6ba4f2b8c023caa896c87106c61012892c62d24d21bbc6bb494b833a252a883c753226e473ca824dad8bde020c942912a981f303c45841e39b5a078a87dc54d16a943bea1690ee97ab2f5492b50f98052006c125824f1bd203ec3b082fe97ab2f545014df38a9e15645db4a799be629e472582a91f9d427e84f8b5aa0db0e94a524e899efe0a7c7c5469f9d1243e4836869e9227244c0fd4e89a1f239e414b8e88a1f33a748369066958713d456147db8416009c3ed47f78fee377286bc02106fd427e5af8b17166644fc5a74b11853e393253ccdf3054a0a8c72d4a1b8a8215645704839a80a286ca0147678e5a1e6a37fc457228232842b988090ecd095e183830304da095a087c6ff021d10b653c842c892f021c24b44dd8ebe13741ac93b6906b20e441a913710ca4f643ea88a316213ebe42b89c297df2fbc1834f6f8cc2154c37e943c9033048c40c4f55805e110c98081b89e831e7c86b4f2b90624a42702ce63201a051477848c781060d0c46347db85be1f6a6c2c84f1f5530163258c050ba23612549d1ab15252bd6145832115e9350609b8e04985b0ad461649ab856e35024a4c949135525fe20b897e9e0f32a49874ecd99524ff20c4c299031134f601a8d3c9943180465048298d7620a269ac1531a69194616286509507176c54144fb8d5213ea342c8670d09234ea9788d295df13ec57748f9917e23e24c3c5f1130d25264d3894897f310bc5fc4a9982de2a62096c133010204b248ac419122932c6962925698d31d8407a85791afd24564b3891522e22704306860b18d132be11d9024901720bc657880b19613ace2cd90009d6317dc42e4e9f85160b2a467c5f5119d38ae59e8b971d6e2e2261fd0db21a2136c78a4989987e2622713ce051a86021c5904c2b9856002c6224e25833a3eba70bc19b232e2f1246ec08911b9236e2f488da9c2b066c8cb946e9c270f7c5a648dd8be22374a184e018be2380266fccdf1c55384614d8e889c0b) (ReplayFast.packedGroup 6 0x37a402e427f85fe01720ffc1ff140508feaae805c83bb18849f2410b803a093c9c440f984fe37dc3fc888c8103070c20a85e70ad900be5a38b2b179a44fc015c3db172500961a5805c803b0094040802b0ac21aa400e802f021500ae04080f914da298ca25802b14e215349f1936f135e27040128a750a9a020400e8447005e1aa42228cfb191a297c297876d14ee291c02e95692a76296a085cc8d195103e650780248057262c012c02514da2854015844d010244342b488c514be298c2a58a68804b00ac040810b004a2f7c5154025821600ac4d380f9003a009422680b303ba0204221930117be22fc5f28a891579042e0158081088645144ec865f01f20074012802b089a02cc0ee8443047e288c5128ae308ee112c45f819d1d5e28741b083e5021508fe11f8a6285b355b402e423f85b200ac11f84fb150d08fe0ee865f01f20074012802b089a02cc2218459010a112c72b84fb047d11660158a5f089b02042218bd685b307742f7841929aa1f4450388970eda149c4568531020a2a8c33441dd81f228ba015c0f9005628ba07dc19d03b500ae07c8443003a00bc0158025142a03ec4ec8d1f03ba17f430082410166297c0428e0d1cae21342cd8e6083bb285407d8a7113b22fd4529802f004a00740158d1f0bd603e416c8a6d048207744d9890d089a291c0df912f07ca292a226c01d0d52492452b825d187a29d216cc2d908b203e446482372492295c32288c124c622249398a7485b3285407d89d917ea205c52940fb81f20204221801d005e1a6c349802501f602c45388a4b0106076c48689b303ba4b4c89d81b314be1c8c67e41dd94da1a2c2f785590cc503ee07c80810cb200742c98445004a03ec03e80b30c021c848ab85310ac629b434585ef0cc626cc48681dd037a07042f1883314ad03ee07c808108860074017802b004a29c407d8241046e4b4c2fe913b249206cc68f8a5f14ae02142ab81c11c8a2bfc2ae8a6281f703e40408443003a00bc015802501f64b4c2fe934f227606cc68f8a631f0e297a07dca7101f20204221844514da1a2c2f7939b136624349d48a5705b2297c30080fb09710b6600e802f010a47ac72081bd196e06ca07dc55b1add03e607c88c901f629b4040865917fe0074017802b004a285404a8a4727c610549bd8a75105e28641738a7081f703e44648a6d0d16020432c8bff003a00bc0158025273e03ea07cc0810cb22ffc00e802f0056009407c939f04621a2c53680fb812a29d49f185e71962311c52d40f9847a03e407d80810cb22ffc00e86a10d4a00bc34d8693004a4b242b485630cda19bc226876b0a32151c17882d90706302443d836507d20a4c05a872313860f9c546454781f20fa400e83e729cd1466349808101f24b242b480fb0d421dac32c8bff003a1a942c9802f088a0bdc1f3837f1eaa55dc4218f9314a5113607c801d005e00ac012844d230a0c141f483e7279d113607c801d005e00ac012830318f6222c443844d0e76205c18383e9279d133616c805c86070c0c02e40fb8102110c22395ac81f3020400e802b01f6146407c84cd047a2a6496444cd810219645ff801d005e1aa40158025273e04b41188ca90d1629b42988a75012a28c452d40f98a32007401580fb0c0a020432c8bff0b2600bc3548445269e1a2c53680f9038e4e7c09693852726178c654876d14ea297c69688250a62133207cc01d005603e430280fb01024d3c32c8bff14da110c00e802f0056009498087690c961c6453a80951a3e4dec5234519803a00ac07d80f92b72213caae44cd8bda4ec223bca2515c6289c95f8a2288bf10dc5788ffe88b328541a28a70860b0c1402e444183824df2219c815202d0b9e2f3863b0cca26ec4b6826f868a10ea12ec5e70c7619944dd896d136624344d789c112aa105c41593a9113206744af41df8bce18ec33289bb12da26bc4aa84170382545421d829d251106be8798c0b1f55055e7d7869e80cf019c371844080bb01740ab8b35083244f45b94157835e2c6402e840d08be293c526825d16c6105c20781c116e62d94438812108ee081c9b492db22722dbc2c2876d0f1207442f78b6b16e2055c3348519136624340f0807d080a33b4190830f03be0f9440585b5169609bc73e87b683bf017412e8b63081e2d9420b8b7310e2293c206845f024244e496d81d119da1b6c0d78b19038211dc5b785ef040e4da43c48b7102ae19a44d9890d03be066c2c28b6b0eda57b4a2a88cf29a22d9c6398b6884bb117c8dc845f04ba08cc5b7805d081a2d942098b730b8a04840868b6b0866188c102876d0f121e3c5b882e702ae417c28c8d5b0f6a1d0438c425dab82117a0d7c1af16e6017422f84170832104c5b18b3516062d920d7d13d00bb01740d78b6e80bb117c02e84590eba24ac2668b350eba2d94526825d117e1c445b98949285627b2266c75d16ca117c5278a4d02ae048c5b887830e66097445f871116e625245b4942b0a8e32c45b38b630c021c6c26688331b6d1d765b28b6b1aaa15045b884090eba2d8222cc45900b91cce22f85ef0bda2c643998b6692572dc42a6855316d247945b3456d93be490222cca4d08b22dc42b68bdf147235522b6ca4f149a11645b8875716da15b49118d548adb44c44d78b7308be24ac2b68b34925714c422f896329e61db40829051298a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d45c184091742283c4d792e1143a2d1a23acbcd042e0e1448b84171056283c4d789b3137625544e0890d12da257c44c42179792085c537845d9182117210bcbc9179a2f1410b887b172611d45d08619081228545c18b2b0bd6185243dc47507b6526202ec87b00b92a4e8bc805c872f0e5c02e49e393c601724e7c9cf00b91bfe37f805c951b457402e49d993b20172544d0f900b9267e4cf805c950f2bdc02e43b187620172540cbef00b929d6561805c8fb71f6c02e4835906a0172538ca9300b929b6634805c86630cc402e498b931601723b8c77100b924ae495805c94d334ac02e4a17942e0172498c93100b92216442805c94c7312c02e48ad915a017252fcc6d00b9296e624805c94af329c02e486d90da0172529cc2f00b92946608805c86af0d5c02e4a4fa7b20172526d3b500b91ce639c805c8a2f145c02e4a4b958e0172523d32900b928e6adc805c8ed71dac02e4a2f9b120172515d4e100b9289e6c8805c9447505c02e49dda79a0172454c8a900b91c5e38b805c8dc71b8c02e47c78f8e01724c9cc6300b925be9dd805c8fab453c02e45858b0a01723aac75500b91d4e3a9805c85f70bec02e42f785ee0172132c26500b909ae135805c85df0bbc02e42f585ea017217cc2f900b90bce179805c81ef03dc02e42f185e20172174c2e900b90bb6176805c85d70bac02e42dd85ba0172170c2e100b90b6e16d805c81df03bc02e426384c601721acc35900b90d361a6805c8ec31d8402e4307860e01723b2c76500b9099e133805c8eb71d6c02e426d84da017217ec2fd00b90d561aa805c81d703ac02e40f181e2017216fc2df00b911d623a805c8ed31f5402e44e38ed2017223ac8c12b71085e5e48a25178a2f345378bb709c611d4595896f1706230410b496f88ea245e1f38b2a88eb2f34271820f026e076423a44e3978a285459585eb09c6185651483db07ca2e845c98bd516b9138e5a38a1d293109ee0f88236842f4b242988645042e2eb4603844b0c7e10245d0886b1112222c3fe8741079226644ce9171131a25bc30a84e2842f4b2429886450832158c5df84c5020e017410b895707c22e4c41581c3226606aca41951522de2e841af891904f611c46338685132a16149e888310e164d7a10bc107122e264c6e6821690f7219c43d8a22929f194c41581c1239247aa22ec9c90c8217cc8cb88152602253c5138e39110e016443484f526a6277422e49df93be0172513d049103e322a370c8150dc24c02512cbc915ce28945958bcd0bfa191446086132a82300c5a38bad176e289c5c18a2907b62bac5d04a27881238045d091cb17892896ad28bc881eb03d402e425784ae017250acb47142a16aa511c76513b90dae1b5805c8357105c9ed4119918222cc5e48095142a01745118bcd293204645e285e7226218ec4d7940d29e62e4c082892a823320543249197034e06ac50a8b83012a0f84aae8b93176e18f448883e929c60d7c76b853106ca0462511cbc915ce2f3450789af25c2301a50aca1511662f3250ed56900b9285650a8b4707ce46bca4c4a19aaf600c250acb4700ba55a45a38231179208bc5738a0f135e27045d09257180d283e898951129e22f145db9501175927de322888c8d072cc4341401d803a45ca4f1c01d209d277e00e8f5e8dff007437f49dd803a441a4ecc01d19f1095e00e82568257007409549b7803a45324d3c01d2249267e00e89b68253007409443bb803a0eea41ac01d1069266e00e8af4920700744814119803a046208dc01d02350cc600e8330931700746df4965803a49824a4c01d1aed24ce00e8d749257007468e45ad803a16b247cc01d19a91d5e00e8756910b00744424275803a09d2467c01d19e1233600e95ca915b00746294875803a3292436c01d187120de00e8bf890370074552480b803a23e23ebc01d239d121600e84848f2b007441b478f803a496a3c4c01d26c51e0e00e92bc8ee70074670476b803a33ba3afc01d15011d7600e8cec86e300741b84751803a420a39dc01d23e91cce00e89648e2f00746fa46e3803a35120e7c01d039d1b6e00e87168d5700749754363803a0d8a260c01d09811aa600e87948d4b007493446a1803a206a34dc01d11991a4e00e921a8d1700749044665803a4692331c01d10e9171600e89dc8b6b00748ad4593803a1d422c2c01d226d15b600e86aa806300740184547803a44b2293c6c703b9146600e8acc89f72f6c83544dd890e1c8a038c01d0bb61754038836322ce00c223bcd9f133633620cbc0e3032d116618f817a889b116422684770a72150c61244779626116658784590a8215145854459961e2c242ac8c20889b30a43b9854f1845111e00e8f2b11990d86443834b8ebe01720d7d13123a234ea04ac36108b20d2c5288095117e06bc435844c835f092c1288ab1226226c438381ae86c3025445f8a51102a465c55a8360812b116404a4361849609447eb9019071a411204ac361088e29bc1a5802d003600a40118a7314b229144358477012a0074016801b0046108c67644778832245489f9241145a0fa45244361849e094422c836114b1111e22c844714b111662048a50889b093c125801b0052137402e4447885651aa222c86d00b9110e3eb830486c3081c4e8434b94d62944125825111823eac879881512650d261a4805c85ff) (ReplayFast.packedGroup 6 0xd2c40546e18c1e108236fc4210a2a48d4462910d174a2ecc5d884730be2163c36f833f16aa0f7c1f28b8b16f606744a746df974a021409b8c0117160f7c308c0b90a570d3474e4515884204dc46286df046e15a4099852a892717a422585fd0a96443432b864522a6382c46486530ad21ff44038813079218444ce883113061454a188493164a11c40fb8c4f2aed14560438515164a0fa45ab4515933a26344cc898f089618fc8ef81391349108628a92c90af62b74508910d15be23142108acf0dc2382c3298ae3102e112c56b81b51c491e3e1ed8ad888431454964856915c215ec56e8473118a44341f08ad915ba16ac3708ad115c6070c2f484208f170f8456c46538bfa38e4443923110ce1e3a308c78f0d4a222a307c0850be207040f0890918be22a228dc51b0276236a210c6530c22183c21046538ca620ac4d08da28c43188453d452b8f1614aa472c29b1cfd20b609b8e268a331a6434683511359050e28c81431d8e052479a41438286554a360c6c120063cf409f8e5884eb09d400688e5105a38ca26cd003200e13648004a0f810e2f623ffc275000e20b45078e3284eb09d43ff4a698ad24b2252fce4d1ca20a5c725452b8a5a14ac2e5937e9497138c2844a3d819601cc0184a1586c6101a472ca0f11ca0032507c8e51b8d27863638aa8939f37446e985e292ef1aa421b40b7890e02da4b5d077091a39d248bc665116121ee00f8079129120e60a280e0905b050c09e8e2084eb050413a47ffa9be052c6e247b58ffe3bda39cd29b23a21102291c6590a4513e61f481b489d713e42754735877e0ef419946978096357c0f98c3a8cc30f141f5438d9f9a40441c690328a33400c773813b1e79132e2a685411761130e2f78cb886b344c45bf427591ca537c09c8f0c84d3439c86c87ab21c103b635c8b0080af192c02b84e301ea221c52786311b06314457c9197234d015e0768053009a015c11985771bc5015e34b835901da016c0298c5b2602132c02b802b0a32145c125801904ea1cd439c8265098609a44d789bb131e27044b686610f6a074c1cc843b081a34b410393ca8f6b1ed45a98baf1752077c3dbc3db17111ed637e8b5716be11cc3b792b11416332c08292dd16a119866fe8b2084eb181413a44c38f42316c28b8661165a2c94593876f09851e865bc86fd1699198628b8a5f0ffa19844bb8bbb17522d643b789808b3b2ebc3b78ba689874dbc4d9890d13621c1c4d7898f0c961ed43a0850d1b06130c44687fd270e16743d0946716411e8665f848d164a03ec5be473986b203b4015869709962eac37e87a08e6b0d0439a87a08d2f0d64076805b00a6316c98084cb00ae00ac28c85170032092c34b873906821e861328b5a8e730d64015873580b6014c62d87350c960d0427182650a1a2d645af8a2b098618ec64b8b508e6b0d041328b568d2f192c015930118b61ee43db8741072e360c44687fd102e213413a86610ede2df45928977177519865c28b2d12ee2f1a28cc51713c2263c4e0851917962ef45d58a0b08e654dc51e8b9f020a48645c8451993d23ab44f0898f26de2f1c5dd8ba90ede19843048cbe84d3145c13483e70a322c9c9b78b288a33145c20e8517177a2eac5ad83971301145e28b8bbd0a7a2eaa28bc5530a822e9a265c0ed00b61ce21cbcbcb0ede2ef2076c0ed0ae6192c125865d09c603d41cb84cb13d618ac2648783088e1da2076c0ed0c96138c07a8d830a17213c446441da2fe19a212fc783044903b612f80ed022e081416d94cc84bf469c20e825e89bf120c281441d902a53446c386470daa381c010826307d2500a12fc24b0f06469c1ac881529a2191c2c886d50892197443a803104ee080c0d381930056138c1aa8a4d0d0a0ec4281856d0db611c412f86f507be107427484918f42437c3d68c7e883b2aec40a823f01ea138c01586470cba142c4a3853110be048419c840d083a45fc33489af136626ec4e0926512da10eca3c84910f4e1eb4878911f112e0e2c5c243b18d2e13243554359849619742bc812106b21d845258a6d14d203d441c86d502fe0ec428c9195013202b416187830b2e137c8d389cf0c8e1cd412f8502876304842bc835901ea05fc534822f14961b5441c824b0cba145c6bc91a7016e1e0c323806f07621324281c7d70a05145e3b080f506b20c0c16d81210af20d6407a8a4b08ae145c3b08303107229b41258325126514662bc824b003e009c0768afb0a3205fc323882c9073014c026817e905b02b48d34615874a0e64954447585b6037210bc075006107fe416883102331a942c2888c81770f84755402f8c9220542fb883880572f3410b8ae7144a185408c802f17420f9c59585ef017632c401540bb8bde18ec5e2919703360f6c5c981ff24ad00be5e6887b1726085c57386150232289423a8b2b005e02ec5e281df07ca2d7223ad1f9178a18ec23a487b979a085c573861507b6046230ac413082e10645d08b9323722d1a08ccbcd042e2b9c5128b83293204645c98615168e21ec1f08b2a90f706bc70b89348c2b085c8dc8ae6823352644358119165644fc52d8b46823321ac08c8a39176e18f423a917b178911d62f3940d2bee2d1a10bc4751726085c5e6865f026e1854209841917422d1c912894c8c2b18544b58ead141d185621d833f07be2d7223ac217179a)) (q (ReplayFast.packedGroup 6 0x84c082924716f90d6e1f08236844f0f8458d4091970204345c18b8501b62cdc04a864501222df4af78ad70bfa232446092c908ba300caa0816316fe2dec5bc841f2a7a2ddc28d8b7481232e040868b8301b62cdc5c28419044e2b5c1a2809116ee31c491342498aba4b22048c86b021a036c59b8645170a02542fe88c91182117411b920519b638e45bf8b7907c22dec3fe8b7501220f22113cb8103fb15ac964410d970a036c59b8095021a2ddc0fe8b8113da18ec3888b7e83fb036c59b910d084248d45bd813716f210f45f58b7c821b04340dd8b80821b04345c241db812a1c42086c10d135e44c45bf80950ead043606d8b3725c253cc1098b75020a1db450b40db81b6076c45f8b8281b709245c081db170604345ba80950e222dfc89889af1382036c5bb9257044e2e1206dc249170202540ed8b830e222dfc06d8b1b021a2dd4957825d1709036e0fe81db1706036c1a58c7a849307f40ed925f1705089e3bd836083fb2b5c95d8b85143a2ddc0ed8b83021a2dd41a581fd170248d44628b790b56183c58d41fd821a2dd492b8a071d5a218c0ed8b83012a25fca8894f122622c6c5bd8b790b5a2dfa0edc10d16ea076c58d8227170217bc0fe8669137625b41248ad704820d1421d840f082e2ddc89a8b848493089c5c0824916f618f40ed8b1b021a2dd42f781fd0cd226ec4b689b3121a26bc4e0895525762e14415841712be4ec2124c1db1636089c5c0810d16ea17bc0fe8669135e27041248b7d06a64aec5c243539056342a124c1db1636089c5c0810d16ea17bc0fe8669135e27042b084c7298e2b145c2925716ed07f62a685590aa615045bd81fd15ad089ead5822716fa226c56b81db021a2c6c5ba835304922de42b192c886a70d1458d8b7506a6158c5bc8c010aea2e14206877886a72c6c86d83eb058e0b1449c8eb9010a2de2124c345180222ec5c24227821a2dd43098ad713f62e1443280950c8a22dca8b888b0d9623e20fecb7923ee2df20edc10d16ea076c5bb92bb170a495c5028a0711fa279475681fd16fa089c56b82492bf62e02124c5592a2253c49cd8b7b0c722de2113c1c7045e226c40c8b810b622de20fed2bb170a1dbc0ed8b77021a2dd492b8a071d5a218cafd8b81112622bc8988b7b16f254045bf41db821a2dd4ad195f70852311c39b810515ae2df45c08b0522862e12086c10d17064dd45c281fd03b62b5c1a283e116364864082945707be2df45a685451bca23ea0fed37503fa076c91281fd04622c6c5bb8b8510c6104c0868b8303b62b5c1a2842f03a6089c116862f0e9e10ec3b7896712d22df44e0890d10660f7ca0488951a825712113cb77170a218c209810d1706076c56b834502662df43b7874e83fb076c56b810d170610bc0e9894d04562ddc082813316fa15140fe8b8508262b2c3b79537140a26bc4ca851d25624f443048b7916f64e6c4b98b8083fb074c21782270c6a25345bb822b021a2e0c0ed8ad7068a4beca3d832722263ffa0edd5c126ea2e148dc8b7710c6104c0868b83085e074c119822f17022c6c2f78121045a18bc0ed89af136627049328a0b112e22545be876d104a16fca0493f707be2de43d08531092a2d320edc095115e506c0ed410d821a42545c2410d885e04345c09235221a23142108b79049204dc58d83511476021475484390a5504360e9865f07c204346208b76821b0d6c5be83e10a862b5c04a810d0a6a14ec0edcb7b106e2de2086c86308260d6c5be83e10a862b5c58d85ef0cbe10bc10780950cd226bc4d989c1121a225c2de88950eda16ec0908353021a19f41ef833903fa2d34146933f03b61b845bd4543963617bc32f81370a860904334894d135e26cc5bb89c1121a104c43185bd225e384a1adc42f0e4a2e143c3835b17011e1e46282490a291c96432878725f50d6e1ad865f07c24b422f2c63d2ae516c69a8809529e22abc56b8b7b0246158426382251b764f7c392803083b701f40ed819b052a076444881e1165e17ac2f785b10bca210405c813708422892420c841246a2f12420c891179e12a44e488c5005517962f785eb232e2f0a2d8c5b7112a218c44c85ef0bd6076444893c71082253c2d88bab0ace23522d8c5ef0bd617940ec80b9130212a44c388150b61261e5f38a1d1831260646a80b8929f465c61348d58eda2d148a583969083210405c92c90952158c5e78bba908321043098b3c908315f4964468f837e106421d884112ce25a430b89c1121a570c44a45ed8bda23521d8c68f076123be43590a8892f155c24b445387c2114a3b1ccbb1979146634e85188a6714cc47744418bd611021aec76306b924ae023938e8fef093451e43c387861fda46dc3e70129233e12887f50ad9202e32c88ce8dc30d4c57746df8a7a2602329c765131518461618d4a88a70ad4229451b86d624aa272c53d130d124e29c844b0a36051409f898909c90d4691a8421118a44341a88b27164628b42498b2086a348d421088c5221a1b7c329861107be0d4437080850a96300474e90db171e094cafc4611826e20b430846e1884204dc46283df06a22e24806841724e208dc863886308522e5a329c421246a145436f86e107be194a370c33f16a62d5c416851b16b1194e21086df0a2a194c04286e1171a146c5c74653884204dc19e8a89067e48d44628b530ca6) (q (ReplayFast.packedGroup 6 0x4b1c0d949ada89e56c4a2249a588422d7a416c5b9105926861958ecc90e3121c57c475f90e2191445b8e3913fe1b2c3af48f1885651ac3af442591e22b6c4328ae5159e102404891fd15c61094568936d1d151096120842515b2103c1208ac8933b10240484737999e182439b855728f126360fb809121aa0e442e3485590b221524c5c34d060d20e60f882408a9f15442a78bc8806b030401a88389313126ca5145ad8092032c2d6498797da13424c0c2bf1b7925fe1938325045525e63d7900c92eb25d488e911b0f46438a3dac03f0f691ce631d85e70e71015e11d8057048125d6a9c90e90f3e1eb487549719f763ef43cf8fb692bf23042718886929f1a64348894b8d4a1da24a1cd952a4210ea49cd093213619bc7ed43c190660f0245ac8b5110d044e66781732635044608880090225207e14d9096901b203440f856c8e8f304c3a3881d22f924de1d6809491fb0e7ca4f4639a86e30dc3cf86391fa123ee2f791d891f34c041ef91c488b30c2422c48f387ba461a472c8e50f561e9484448e5a0fa1e7c83f488f911e2e8c04888e5173a0f9c1f28b1f03be2d42472d19723f2066c4a18b1e91770f94048460d9742183445d8b9c91ab0d2486248bba26226ec4b6834508760ebc45d460d97420d141d7860d137625b421d88bb881a48a4696460da9e254445cb95011731182ea71860d0c15226e59e8add174a145c1038c0491271b1c4e3484187864cea41dcb450a9a2cfa41bc0410d7213848d0482d88422ba210bd2a91266085c4a440d981b245a23b9c7731b7520660108597031e39ca3eec1cf07a90176443805d11111e8652784e31b051e2600485c88f0f1e1c838838b20d11e1e1c9838721d91d663ac8e77071639aa3acc38707263a82355cdd11bb21e7c6ea40f9a28e03e2333c24b049e09fa304c6670c1104ae0958d9d0061157e2c8855f098e1d64a2886aa8ef721f41834779905a2b3c56e80891a851dde0958cc68e6f28045764725877a0efc19d46ff838e089418b92968a27144c3bb46e18542411a334c66921220a647464669854e0a6c73d46678cce427414c8ea68ccf0a9c4724639854e0a6c742461386160c3449946098c1241ba308c59b1765183e1508fc08c13412c1508e6c82a3153c0a888fd136a54422f8c63b1295171e8439053054239e22dec5bd19ba0e4469945bd87120e1c66845b9aa2e16e435445bb8c8a1c622dcc095102e545a2d8c9af0bc916b603480308b570f9c04844e7837e17c4415920b1bfd11de8d8840a857b1ca435c804109c2463455088f280a30af4028805b0b22383c31685d10b8e28343a584bf109e13d491042bd80a21644707862d0ed1068e1a491c480a3139c1d284e7074e0144316861d05f62232028c4e700a2121c12585950b2e17442e985d50b8e0af425e84b908ee16b461585ab034631ac6448c7d05c6287c55687cf288625c4647808b1662464c39594730cce0b4463a8c81153e0fb41c183cf1909068e2d583850b22002c01a8cd91b3e287c4ba8979120a23cc53281a3001e098ca8e808316b116ae649800b1b5d11de27385ab08ee16b630e862d05ee22322d5c33d0b550af6273848705c60af42d684770b5716ac0058c928b5b0af41c2859104c60d2c9ca8daf19b22a146cf45ab88ee002c635859b1911139e2738a0d09ce013417182bf1bb515d616d803089cf171c2e884bd0c5a18742734561928223643a24115aa8e0452028c62b0c3a0144271850c80a3092c2cb85d10b8e014c4cf8051013a12f41f3870480a30bbc04582fb0ac215bc2b8857309aa121c2c88597048201442ba8d191a1a333461a86b9006e11445fb89d501d915d61208d0d09aa092c2c88597009a18440d98d15199a1acc022845112e2464c2ba82fb1b262a9c68c808b018e327a2bacd0d09aa18ac30e850d18de0bc46a6808a8ac318ac30e850505f6141a2a1c54d0ab22b7a29acdf1165914ae1cd8df68a3b0efc60d451b875a14667c9809082534f7409484c0889b113450d8545177912562cb81910935113650d8ae4888727e4058441f889a548a1ddc44305f90d863ee87cf060d05362aa814d29e10d6620b8ac084df1464331410d88324b844b395d081b717f466d409181b62cdc0868ad704de2e0c1a2835916ee080404893f316e902461b08b8125be02421b0c10d15ae024406d8b3706c20eec5ba84151a6e53ec5be43bb90ca20ec85394f90eda14845be4361821a2b5c04880db166e2ddc2088d3728962df2137d25901210436048810d24b22e0a086c091021a2e04a8b80950d51089e4598770821b024432d810d01b609bc4d79171166e0d645bb8eb71d16089c5ba4359a45e0242137c095226222bc2f28b7f16f22dec3c48ca107750436048886501b62cdc04a90a716ea070c0868b77126e45c44d7826f1702359445785e516fe2de437f8b7a84df024443288bb26450436a7e809181b62cdc5c2810d170602441ac8b790aa622bc53b8a43135e1db45bb92e129e62dd4082826f004a289a137c0db01222cdc5c2810d1706245420c826f15ad0d6606d8091021a2e0c5c28b3706b22b5c94785b916fa2ddc23c8361135e4b84a79821316ea04143b6852f084618c431984cd08090d8620c93a486b302441b089af06b204345c1809106c226bc2f2950116f50d8606d810d17062e1459b94f32966) (ReplayFast.packedGroup 6 0x2c5a2c3c8c90c8a195c4358c6714b638e43a98765046e201c3eb856d08fe55da0fec51903fa2b4a28cc8910c8a197c5ab8519134a2b4c512953f2a821dbc58b8b53265e09f44cb8995169e24745028a0b16a25724599841924ee185c44b451989aa04dc5ab8a490a32435432285fd2592205c16c805d0b0d146643588a914b62d74af78b328a2f402c7598f8089bf01240268306889b22fc2604447889a111a260c34d012a0d2c26f84c089f70efc86b829289bf0d2c1a680950e3a1c2452982dd103513063f087850efe206a241d1891f551186190827e889b0e4c1c88fbe888f423c1ca8f9a84df10a4266826f14b510ce2ca869909f6270a1d4c41907510ec620482d901210ea648a843a86bb15342a98ba4868f145c5d68bbf0a762f22159c4132ace574213dc6a51111044e0898826849328cc1ca92be845b1a942c9922083ab0714018418988fe284a0a6c227005903b64328769101e208441a8c0e81674f7412687f7098100b60a680ed016600b4271830501ee03bc07a827f0c9613540ea876923c618b43138867069a0924116890304f6062442a88471ad60acc0e785e318c21c9428c42b386fa20a20c4c1d5005a0eb413d84e3060a03d4059822d01ee03b4124890307621da443386270c5a05340778855108e0f9c1ed8d6b08860e0c6968189032a13b4684427b89c609fc18280f50166075411680f701da0ec43b486270c5a0534a5b88471ada09ec1f383db0ef234b472a427b845a03b401681d5016609ec7c987bd16ed09ee271830501ee07543b486270c5a09fca5b83b101ea0d340a6822d005a02cc01580ed0492240c4238d6d10aa215c43391e301de0df41df81cf10161b5c27b873721a908b601681d509c6053407680b3060a03d411688c1047909261288936845b23043b4886709c6478c07a824111b622b495483e107ce0df20c4c23715e2062480f41d5909e05320dcc1b91f2a0e2483441b987223e9a0a6c4e30ee203b4059802d060a03d426a814d03aa06e40e8c3e11a59053626a84e3005a03b40dc8887088a1dc4059830501ee03d413f8a8b22924ccc0e8827b056608b497a831b04920d243bc8e491d86053473c42b383a634b213dc2371fae09ec1c88f8e83a31dc426a84e3005a03b40dc864b01660d1c1f08af083733eb483990ad029a43fa076c0b30c9606e43b881d101da0d1c93540ed89c606e43b881d1221a0c144439149005a2a2c999802b01ea135413f831904920d7407683a91f7625c451a82b3139a3e743418299052a55ba076d079211603b44e6919309a20c5c7a843a987220534885892b123e464c26883171ef50d768469121029a3ef2124c249217509ee8158ffb208224ac8c180ec83ab090413d41d189c609fc1a481b90ee2138c182827f005a02cc0ea834d0056192c4458869110e111407b80ef01ea135418b831906220d7498f81d108fe09041d488530d4226344b841d589c606e4443864b111621a4313862d088a00b418280f701de03d413f84d503aa0d341a483170622162c1ae81d10442111c1d4cc9101290746112958703a21e0c9408d3f14910d7611e827b9ff63e3c7eb814d2081092682b8f9f215e42e43be86b90e4e334a0eac4e303721dc4016830501ea09fc26a81d5089a0d3401541d5a16e420488a814d1f6506e60ea81b9016600b4271830501ea09fc4608817075a1da421783e710ce09044ea838283ab192c27180b303721c645f941b9816600b4271830501ea230404881d50482025442783e103723e4a0eac091012a3f1c42783bd0373253c1be41b393a6102a0a6cc0d0ef902ce11f884f147100b62718305005a02cc04a899f01ee06e440a835d0ed102ce05983a912bd02ce2718433102e0f9c271876910ca00ac4338869047e02cc016827f067a0c1407b80f501be09040d9869d08c2115c27b81d5133e4bf4128827b07ca04140a641d58cba008c0e884df110902ce01684e3060a03dc07a84d5049208f4059899f0dda1da411f894f0c4e21a4432835d07ce06cc34e8461110a120c28181d51bba20a21aec8690c4e06e48be85f906ba072426f86a48ddb138c182802d01ee205c40a81b88763138c1a4827e8167138c182802d01660ec427b88db0d3b03dc3a381b28167008c271830501ea00b407b81f3138e06cc8a080b288670d3413f43b189c6092413f834d049a1a7434a825100460c1407a823d01de09fc537827b026a0c5c1a494b7063651ac3de8a8f0e4618e213dca6b04f6154c226855922a22b7213dc095070a09348178ff51f9a3cf472c8a1b1fc5062672a8fdf1fe63f240c48f3884932324271830501ea09ea016c433049206442718193031e09fc18280f5107200b41ad842f25260c4c41983d4805b20e40c8802d0b2e10cc32b83b109c616ec886819313a20c1407a827f0c960d243768231259219bc5004a1b8072553a500d10d08ba295c0da46ed8cae063c0c88597004208dca4384370bfe206419d879b18c21bb241cc8c90867089c219414d8ef22a6c5cf8adb029a2e5a219c1910326274401084e3060a03d413f84d5069220e411e882907c24a042198a01142f214c8ee44338322064c4e887bd07b62ddc21981b494030d340158319062218e44f6c3db21a920a621b8af11fe63f2480f8829201d20e641c89d4905328d41c3882893ab36ec18b93dc938f)))) (q (q (ReplayFast.packedGroup 6 0x27c0dd41df85ee14220edc479037506be1ad8adb081202441ed835b15b6077c5748ad90812024443181af105a076c3a841df86b62b6c50881af0812077c048435b884a2874216835b15b110b650e842d15d2105c21281af105a1d44568823725c2259c350442d94221d7c0d74425919206ba0edd27107ca379a0d7c42d03b61d4445f81af09820d3421483e7048251b20d7ca1103b61d4438881af15c5076e2128ae515d2157c56881af15c6076c6f383a8835f2b442128ae915ca18ec2f3940d15b20f841ed8acf035e02422afca1d085914eea0481ba885b10b4048840915b510b656d842515ca10b457185e70c7614ec574442d884a2ba457291f9159e17bc2168adf0c7a14ee658878e885b10948fc8acf1046001457491410ed206ec31a842d135e270492b878e885b2b9450892b9115e14ec3a8855f15c110962128ad1085a2b3c572922f15b63a2c2049171012226bc6ae913110ca2b7c57188230ed110b6572842515a21e2c9178adb1aca32ac5714425884a10b456d4425884a1dc61f3899c884b22cc21245fb8bf606ea0d9c38b0d6e06cc3a2475784a2093ca3587bd14b11d460159229005610ac2068751179200ac4328ba1086a10c45a38b9304024f845e288b322f51d462dc802a8e9b02441eb80da806b34e401a416984fe05a4182474784624cc239bc32706051cce4e182cb01b5183ea1b82a70c1d00b6527802d05d627aa392c6670a020bfa0b6c60102d901462c88051234d1c8e67b83931a411c4e3898fd5072a3df2389c39307223e3228cc8bf0a3114ce01883630dc653621d5c0ab03750a8629995b70f3e1c4a0cfc0db07d6067c7eb8387072240647c78193077e240469f419f87d6036c0cf8f8f072a0e24822901910a6363c1df903d1cc60a847f6419f87d620cc0da83ab033e3ac238cc4bb03751bb630f863111151aa681e9035091240aa2cfc0af03750f262cf839507911a3e4b981ba8c2f256c7ff459d898e4d140dd4593810e036a2b4c34901b5130e06d841d87ca26721d8c9d725710d7620884c2837706ec5d7882f11660d747388b3c86bb06ec5d785b9175632ac5d488b310ca083c89889af22e20d744fa8e2a86bb06ec9178bae83bf545c32288b713fe1d4443641bb8376077c4648baa83bf0ec42b481d90cbe077c5cb8587174e0d744d789c118e2495c59e8b890c2e4b421aec5690762077c5cb8587174e076420e912b06ba293456e45878a82282c4e292b887632eb40ef83b1172d15a60ef8b2107ce51e20efc1bb1192077c2c385690c9220549809197228e016411f93528b0f077c0dd91ae83bf077c5d68bab0b0e024443581bb164245fc2c98b3d129a2e24415841706b20edc1a2854d1135164e5d58419035e24d49218ba88b0f161c5908a1d167a164c5d5913f0f6d164e0dd88c88b0f06ec8d791f9037623242b4cb3d17522eac2f3863b281a161a220c34701211086041868e8377164c0dd434787ca036a0ddcb3d03762c841a38237026e10845d68a5d0ad22e246d195f5121a0d0406d83e50122110422e8ba88ad304dc2108bad0ad204dc2108bad11224b24ae3856b0b3915a61a0843c83772cf41a3823515ba15a45cb841903760f845d68b89068a57ca1a3c569172e28741a38b89082e15a45cb81df175a2eac59e823b122a1a86920869d87d2036a1a3c569172e077c5d68bab068e2cf411d83dd01b60d041d4434783be515c1a346838682036a2c9c569143a2e5a2b4c5690d06164c1d88bac8d072c841208617975626742f7886305b22eb41ed8b89196249c431e8341174a288c06d459387da51e42c98b3d0c321eda2c9c86304662b741a292710f6d15a61f6859304622cf430c85691711164e5d5899d23f22ea431d85e71962161e1f08b888a330b6426041df975629743ab88bf175211341f3881707ca32441ed93991642036c3a68b890fae077c3998bae8a2b0e4c82e4347974e2eb45d58347135e14549ba8bae868f2eac1a385188ad30f6ca3c451987c2107228ac9c11186282c0829219172d10f61ef80da84b31bf42ab94b883b7106444880ed0056076c45794f70ab2150ca808adc83b7465c0cd89af13664b8448688ab07be0fa458e40ed87ca076a06dc0db169e09644f640db84b22d440768b5f01b62d6c92b8a03140e2434756843d162e17bc89893a924862d6221ec25916a2036c5ad80ed16be495c5038ead081244c404891f916b109660768b5f01b62d6c5248a1d166609642118b4f25c2182c4d7913116b21c4440a8b5d047e43ea12cc9dd06be287459980ed16be09644888b4e84b309641f08b1684b313340768b5f01b62d6c0ec85ef143a2ccc84f8419037e108ca6a87d113ba281c44b8bd10eda0cf439a40ed887a143c21e843104b2036c95d8b3316b62c5c92c8b5d14922d442088409098602442a680ed16a910f695d8b3304b22c5c06d925916ba2d6c5248b4f082a48bc5a884c310ca1aa4a2587690995096691483e7085643520fec1c30bde2f4206dc1fd16aa44345ae865f0b7217f446092c91192036c5af8c0322922d5c5698de70ede57bc599825924fe1de44fd8e9d1d8a2d3c18d8445252507f646081fd0b722d7a0fec51903fa04dc2c385690a2a4cf421e45878c8a14649028b5303fa04dc26a8a4916ba0d1422e8b591c16112c6f7858721aa0f6c1f38b4f1802) (q (ReplayFast.packedGroup 6 0x28ac0d741138226388c09e8e34822705040a38ed081db17842e7813701da044c09f86451182412442e882702ff201c04a89de827f04dc09f41739eca3c6409c8ea482d30c3c4db4113822606dc964813f83d60902089d19700b207946f092c9048103b634680ed0e1645648e0919681db177c2ed85d50b9e008c09b802b01da07ac06d86091aa60fac41388c1048103b60118349023500ae011824b00b61b540288e0f235650ec015877d238a20548cb81ff11f2044c880868501da046208dc779023604fc0a28ed08237388c09d8e3481db0aac3be8705102a23e48cb910101da092c22e85f50236274c795411b890e176c2eb86270cb226a43e39419111a16246ab8c4d139e0bec09b86551909044e707805b0daa50ec3be8705102a4714076824b08ba465c8d58023228e0bc408985db0bae18943148659283227442c4819317c23234299411380b61b54a1d8e0f102a451c3be8705049607fc8cb802b235617d401181130932274c468405d80ba4022089c5f504964784329839f280902e613a80af82fe06ba055cffd0716402a02ece5f028a3bb2015ce0f23f2016c36a943b004b0fa476b4023809e008c01286d51c1e46aca1d91f9015e3b5a012c04f004a1a24368919723a90096011802523f20c041718023004a07b402791f928d22304011804f004a47e423480af060202ac54084ad013a094c002944521ba0d3406d80050a8620cc73981f7263500960118025060207cc2d74025812a008ca22804f23c602e4012805d0156027405781af15024f4c01880db060a165c0e2802b111a27dc30d90dd287602ac2668691069a0c2c1868543106635ec048837d047a0e32015c865069a0c3c1848973005620d4048811301b341ec1c9911080bb008c02e92ce8173008c254825300bb192451b40258236013c540802506923ea2012c02303e6013c01380230b5e475434880911f260e041bf83bd10d61daa011c04f08aa0174011802523aa11a412986d1095a06d405c811b01b2554208dc2db02d102e605c811b1b5205cc18340b9812a2a049e983050172090408dc713012102e68f186450ce6184c11b40258046017405c811b004a03ac40a86490b2202540278887111a189ca8d83eb095a12744198d53078e0f043ee402588aa017408d8025060d046e05c8023252a0ecc8cb40b980ba1154027811b0c92008c02e8455009e02b41aa846b256a29c4348914702ce024480b852b0e25008e02e8455009e008c05c811b06aa0b6208dc349150102e608d80b88047017422a804f095a008c30e864928d2036400281a8804712b4002805d08aa013c01191d528d22084446862d07ca06a642384430237009416c411391ca0a6c850879f2145008e02e921709ae335c2c884ad000a115402780d90046026c0b4824f1389008e434804f0046271a06cc0ad058a2a0202ec455288a013c3a987650602576ca1d85910bea12a408d800500ba008c1f289c68047008c54682c5252901761a580ad0ea2036c964805d049a2984535854d0225017604d84d7104606a400285f50b221b8c349805d10f2036401282fc8237576c24e84a9009e1d94a1d8301288a205404a85f50b220d2c8af841f0e2e26fc056811b11a635c443c875106ce4fec26589490e62320ca9149bf812a26fc20fc5f522be02541a587650ea60fac056841f1a52140a469c7530cae550443c88d2937f1c5c1a5841f11a20d9c0e7441f8cae189431386290cb226fc20f49d39a5252924e3c7d70885271616d869288ab013c36a943b1c1e1df44c04045808a11524c4c87913d51e3e72886bf028e3b8225dc31f19bd123e02d83631311122e25d81bb0916123c3c78e94891f12242478e92891712ec24581ba934b0c7c399421d84320872245d0d31d2e122c865499f88b21cca1adc35b1ca9266e27a94a2843b086c10e85c4932f1754643498d931a215c840498d8532215c852488b8dfa036a285c50b111525e6125824f029925ce186830f22c1150e0d7854f176a150c5db49718aaa152c5da495b8a3224d43a8494d804a06ba2b1c563037508d611a81ae926f0ec449ac341068d185e1a48617218d246e20488c387b6024245fcba32bea2e1a456c38b20b120b616e882c91573bec764839d1de5226e38287e08c07180c0dd4897a622398a442d00d206a1ec481e48358aa215145d8482d8ea609fa374c6e90dca14b216cc30701ea09fc0678da902d60b643a88835105a20e681790310f46400a41ac2d90ea20c1c07a816b04fe033c6d4882d205e3f3480187ad205a0c847f182970592036a416c27f060e033c07a8da902d60b643a88829105a401c3d88857206d20b63d587af10ae4012414d03512f24102413c81718f1084610881ba901f18ec96147d1863a266a3dbce3f1eda12347bb478fa1921234869478b835e0d3c06d44bd897a06ea265c4cb176a14dc5de47859aa655e23bfc2c101b515c62b881ba8d5f1abc03191be8efb0e9c83647799d223c2409c8f5681f7168448d80fa8ebf3f141c98391070e402c7c083a31ff91a867298e4f1536396c7308e5d0e521eb40d94255818a09520a1c181028606ba2bfc32305f9157e9f881ae82f705ec2af445988b20c7c2afca9d035d130636e829b277d10960e3842488f30f9c226442d8afe06ea212cdbb14310a0e1c9828286b73ce409c8ee4813f) (ReplayFast.packedGroup 6 0x193c5c388910abe2cec57895e4822b18fc5cf8a690ea214c458f864f170e22442af8417068a045459d8437021a185c06d4115963e157c31f8b9f14d21d441a2855d173214442988a59038e08c49a6813309e236ec112866b0c660454095852f17c611c45ce844b0bd20b3c80085692ba2499c12c42cf809e016455b4115963e18fc5cf950f0462071c107897f06320cac7f789391e6a03140328115059d195658f855f0c7e2e7caf795fb1675193e1f08b1e8c7f18fc58f45218eda1e642908b9a8c7f0f8432f8025170d14b60ed85330a59179e2be85e714b211745ce463b8aee3782303c5b91745179e2af85e7173e0f6c3038b3b0c1b08cc46446078b3216e45d183510ea224d445f45e78cbe15f601283db170d157e2af8567846a23222afc02507c22e1a222c0f50add1086368846c84f325342af40bb883e178a012cb9f004a14643064025973e009431f8b1e804b02ec5cf8025173a18ec2f38a59075e09e459d940d1746146430283e7116620bc914875116ee25dc04084470efe217213cc025173a2e7c05d822f038e111421087fd146609e45cc4421817608bc0e38445004a2e742108b9f226226ec4b6864f173209245bb888f07c6159c06d92410ea1111630183ab03f509e63278607109e111205dcb9f004a2e740cd8279163e02ec07a857c8c9f138c8f186068afb248c2be87fd0892291a13cc5e7249902ee0cd8025173a2e7c5cc92bf0c76179c52c860304f22ceca06892317461ff445983e7105e4c9442e80bb095a328a13cc025173a2e641f382790a320fa4341875084f3066c5cf92bf075608bc2f383af16ee3aac28c8751283626c438393870ffa0e2c1c9894d0242181c82c817b04f2478a012c649075e193c58f91f916ee32ac8cb88151a5a3aac32a8437004a1e1a32ac22f07d23b5c80b464f973e18fe28c80668c53229421b4607838e04841124421875e34b4740840d173e019c58f81c70c1a0484117822a867f250c21d85b713f9097619f842083fb076c296406780ce186c4a681fd0c0e138c18182db0c522cec09084e3060e296432f81d925762e8c02b825d02f62e7426f881523c6097a314d13f044e2e8a303c1fd0ea2186c4a680670bde197c0e081d9173245dca0d863d225226bc4dd807d22e2181c3148b3b0476533c082817a8c53070447d819b2576465c44787391739181e03383af0c0d0ede3c183b7006107f603387510c360ebc07a917703fa181e20a86071a590ede20f932683fb07f45bb83b70e7220ac5ce8cab174507f62f780f51732506c4dd838503fa223c303d2bb1675019e3a8861b081e1024314809100ce153449b4067881e17bc204809103fa03d432781c1167e18fc1a092bb177220ac92b8cb10b0e280c503860712ae3ab44bd9515115e019a31fc5ef0cbe0d641d88bb9195a132a314c5ef081e1d4430d865f038207643148d9503c20cf41a0890d13664ae4457853101b602b431241fd92b607f2314c4090c3602443a8807d129a103c32f81d90c4a14c449b4625815e0614090823a8c371d442ac83450762103c3064613836e183e1cf860183b606ea2fac1332525176e0e08083067e36522eac1bb1a4a12e22e8c1db0a5104de09b95d6816b04dc05a458d826e359a2c4c1370b1912fe09b84be816304dc05842af826e162209ac1370269090609b82ae847b04dc11e4237826e09020d7c137046d06160c281ae82fb05f40d74181830206ba0c1c183035d150e2a181ae8a6714cc0d740a5814a06ba216c42d035d02b605681ae8137026c0d743ab875606ba07ac0f5035d03ce07981ae8af315e40d745778aee06ba2b5c56b035d058e0b181ae82df05bc0d7417982f206ba0aac155035d05960b281ae82e305c40d7416182c206ba2c0c581035d057e0af81ae82eb05d40d7417782ee06ba0b5c16b035d028e05181ae824b04940d74121824206ba119c233035d026604c81ae869f0d3c0d7415382a606ba08ec11d035d047e08f81ae8247048c0d74117822e06ba075c0eb035d03c607881ae82cf059c0d74097812e06ba117c22f035d028605081ae82b7056c0d7415d82ba06ba2e7c98d19cd00b6271802c8b8f175c63041fd882a07f22d7c07d0c1d162e18484588afb179c407422d92f208b22bdc64b1b15124e31f84928a8f51ac2a3457380321dca22ec71108b915be271867e8acf0d2c45a44878d92440a05ac487016912fe243858a88cf121c233446d890e11b2234c48708d106ee25f81ba896f12dc0dd44b9897206ea2adc55b0375129e25381ba895312a40dd445788ae06ea22dc45b0375150e2b981ba8a67159c0dd44ab895606ea052c0a50375128625081ba893b12740dd4499893206ea26bc71f037512d638d81ba815b02b40dd40a9815206ea259c70f037512c638581ba8947128c0dd44af896a06ea256c7150375127e24f81ba894b12bc0dd447d896606ea23dc4a5037511ae25881ba88ab12b40dd409b813606ea04ec09d0375029e05381ba888717d40dd441f88fa06ea1e3c47b03750e7e30081ba871b25e440542578cce095a1b3c24d0fa10d5623f94ea85c7171c75f82a71c210b6698687d914f109d63188633198500be435802e84a72324964856b046d07b60dd9165035d07962e88e82836f1c840dd41a9837615f40d741478af606ea0a0c85f115104fe2b781ba827b))) (q (ReplayFast.packedGroup 6 0xc943a181e78a321d420e9cffd1fde4f9c21889e70d9e3b8470380c104e23e0209dc3990022078c1f883bd1ffd04066808d03052a040409d83bf073213b48e283eb08a618146ef84bc82773ff40e9801102760fbc1e28ffe83a7079c7c08ffd071204041f689dd099a0cac1948fef20120a8c39590070e8602440d983a7201504060f3900514f2074c7c08fc50722010c0368d011a060a5460d8c950d3240240fa8101070600640ca94610cf504067e283ed099a3fbc9d18101188507d67c08fc50722010c7fe818d02760fb44ee831d06523fbc12a8f3482773ff414a801102760fbc18e8ffe83cf09346808d03052a07d453c806d03e6012c25b8c1b07d60e6ca30867b1032079c481812d1a1e0c7409d44b7852a07d40e9c3bf078a3ff40e983508923277400841f583ea0efc1e28ffd1ffe074e4ee81d283eb381c34683a5238a13b460d83eb1bbe07d425e447782760ca41514431a00e11dc4dc42a3849a0bec0bd806d09210a4615184f10522004421187c709da18841958329049a10c4036850705fa09fc0248a150c5a30b4024806d049a114ca3080b1016e198425b80eb01ea21d4180450780da0934248c04d10d62852239cc2d13ce10be248842e886305ec53c80532a32279c3a186a10552404c81c903b206e1cac0d942a389e20a4400884230f8e30741518c3513550a8e15184f10846317400a8329183a05ec3e3843119ea26aa218c6210e96279c8a3429189e20fb409d828f07e610c209dc4f106520a44008813b07e63cca09dc29109e21f1c00893e702762a6c15483f31fee022c4d5413b80223074a5482a5183a0cac008813b07e63f0c0458ff913ce30b43d3842f8fc61d4209dc303085e3fe476f87a702761d44aea8180885f0fcc008429189e20cac00893e71fe240541948f3708620314217847309a20a443758e531dc624fc809813b23361e9c0c0951d0ea21a5c7c144f18f7a124e1ff801088e7341c682842f1ca601b460e8c95202640544c38c2d202110be6838d05085d10c67fe8d071a0a0f1460d8e5301b610be15489ab20250ece00883b3063a403a200c30706c21b0c26e43b3881a1ef418483b2879b478c0cc43b387de10e47fe4351a03a3f241528ffe859f0f341df83c5079648cc68482cf1aa618bc682840303a50b3e5838d0703a70fbc008410787e2393c17682e906120c3c31c4025896e008c0dd401186a200442be802481e7022445785530dfa26cc932890d0b822cba012c10701b600940448011173e07645bb85f1173a17dc3249197102a4c041d9940500b2471405b8758804b00440128b87020e2e7c0ec85190ea203cc59d823b03a62e6c2a092b9135e52cc5d18431059e2534459946c86a3004401283df170d0b3e28c875103a62e6c0798b3b00222e7c0838541257226bca598ba3004a2e1c29094ae83a700440e98025170e2bcc00885190ea20d140798b9f16760ea45d141d383b603cc59d85190ea200445cf81250a6614b4294876d0f32131c5d18b99042616c2079c011004a2e1c08381d901e62e6c0ed8bd3038608dc29940f38022041c0ec8025170e1a1c31781d30cba0e7c07988330bc503ce28c87510022041c0ec8025170e1a1c31a82cf173e150495c89af131e18cc311842f0cfa074c52c8471083e23348e6851f1732041422d8ce3046e150c0798506859f00440128b870eda1dbc97d8ba284b310e480d41c38bea04cc6c04011a59209640e185b9174617f4167865714b2041c0ec80110ac62e6caf789fb16762e1c0e988c108ba0f6c4198b9d16ee06d40ce8cf31c9212842f1401184b2070c1a285b91746041c6008b87087a16e45d1825903860d140838c01170e0d443ce858d0a620b3c12e86fd167600444f487b90e8217d45e9866f18f5004600889852b990d4612c81c3068a16e45d18107027e15746008b9b170e1dbc36f843c84b30d4412c4367809e11a21a8c8c902ea4b2212cc2cf020e076412c85e7173a2ddc0da819d11823922167c1c3020e09645ce82cf0bce2ddc0ce92c9035215dc2b58b9905422e6a167c1070106036c1a48259038607641a2864511820f941ef917521862ddc0da83891f49096652c845c844b04846714215a24e30520e1ca5908ba1d442dc8ba3020e07641a841418d160d9a08ac06d0169041e31f8b9f0c0e2c7c31f8b9f0abe22443278b871056041c08a910d0c8604fc3a8874716762bc410a8b9b03b631648b1876d020a22642009542822b041c31f8b9f1732050408a81470ac61d4432a8b9a82832c7c31f8b9f0abe154429c875114d22e6a08acb1f022a22443278af1086e05043a88b3b170e157c0e190c5021a15a20a0cb1f0c7e2e7c59d864f170e157c534814112a22e6a0e1cb1f068a157a08acb1f0c7e2e7c3228746820f2c7c31f8b9f0abe045408382310e5e22745ce8b990896152c81382cf08d1041e08a8b1f0c7e2e7c3278b871122157c59d843715e2041c5cd8a690ea2155c086834511aa036a083cb1f0c7e2e7c3278b871676070c4488af10abe11cc29f810722de550c5cc8919123a44344ca8a0919961d4208acb1f0c7e2e7c2af8115173611cc12c8b3b044a57bc5cc910d0ea1096658f863f173e04545cd864f170e157c1188259173244344fd875084b32c7c31f8b9f022a2e6c2af84d50b1a23141a6900d2846124c5ce4225963e) (q (ReplayFast.packedGroup 6 0x215c005403d90721c0c80487af207d002e005803d00a6216c0c3805303c6002c13f803d052a348c026400b852a002c4f381f28017014c01e81e305fa494c14a84870732002c4d684f104e2216c073804d08f9039e029885701cd09c66a4832f028500f60a98751052a078c06380531c9e09c47288343090e390414889e702f63874060803d01c223a48c982470c9a0fc472f832f1ca90a4650b805282a70a540f180c700a61e7414881531c9e09c40a489e7156639741d383991cc206cc7294153852a078c0638053052e1f343e1830302a634d419a415380a6078c14a87cd14a609fc26f83030cce1f0c063800506660cd462b81530b5a2a9c05a81c5034a0f6425784a30bc6185431442978522031c4a2829500a60a5c4f387bb0ec25114073c1e31ff63bc481a90432056136c02080e6852f014c929879d03c63fec8208a0d073241140d9901885230a540f180530f8a1f3c3ec8303161a398a0f1c0c700a6078c13882ef02f60a4472882f11cba05241938e5f0f461d443ec8e6282933874728818502923962148c1e300a6031c13882ef02f60a447ed8edd028a0bc40c28fe7064e3fa43d187510fb23fb2148c29d050b555402942738f1e0612138ca5f04db09b414c829d1f8909b606382731fb5095e0678c1483c7078c0f9c0c7128a215c02941e380a6494c7cc829505de121c005885b009a061e23e84b510ae20a43a8404da4a60014026884907ce04064fc80b6801734040058c6e818f014c0c180c7183a0f6c92940c783060a540c3805302f602ac2b28183052a0bbc4f3810103c61e743ec8ffb20823d148158729018e1ae42b041e386821d42080c05303061b2437582951a06340408081f31e6a05ec05589e705de2acc2b290071fde0e148008729018a1ae40f18c17128224f446c837508161d141f693e70f3a0f4c26e839f20d5078e0f181f586d600420f9c183052a061e18f8329030e13c2080c18300a61bac60e925306d600440f182ef1f320c7412b8fff06da04020f1cfef27ce0fc41e78ffe839701240e581cf016203aa0c1c18300a61bac14a8a8303e60c7c18e8fff0456078c1df8321052624c401083d308be0ff445841f383063404681805303e60efc4d541f380a6060c6808d0309e20f144d5418380a607cc0c181f5015630741df83c509e107d602981f3052a1bac1949429077e13c20c1c05303e60bf415c818283e7014c3758295063e07cc0bd8143080211f20f9c29500a60c7c37581f503e6306c13641f383ea0c7c0f9826d85b202aa0f9c28d06420bcc02982b90092014c14a87e510960efc28d81f3016e12bc25182ce83eb0c8417980530ea207d415c88390f5e1ea481f41f580a6060e42b930c81571b040c14053808a014c13688bd03ea09fc18e83510156078c13f41f5808a014c13688bd14f20a540fa82fd04e20a9467b8fc319ea30b47e687b10ea21d84a0a8f31130e3f4c378832b0a3a13c2138c05305fa0a5453c804504da22f468b8d151fee30b48168271078a0cac60d903906521b6439587a91e7e144c268427180a629e4022826d117a0bf47fb8fcf049a0a5427883510a3a09541f886f11f16004419b83910b5a0dbc048426d853e0a5c7e74255832607cc1cd890083eb0c74055805306a2078e266810180220fbc1d940ab80a629e414a851d063a0efc34c86f30de20d44266838327ba2bc443288b080a702ac0808053052a0bc427883c508ed014e08080ab00a61d0c195832109e1014e08080ab008a0a5402981e305de13c419583c50f8e0a44045847283c7014c08080ab008a0a54181806d009a092c0fa81e30ae907d61818c1b06420c7c266831d0d1a00441d98e0707de3e1480e8ee5203e408479c803d1396467462a41e38606283426683cb078a0c0c00883b307de408c1c58091074a0f32029c1010156011402981d38b160c0a029c29500a60bbca8c86a1055240dc81d901303663fda080c1e3008a02ac0808a0d03a609540fa901284ab0a7c7ee81f5871602420f1c0450156078c0808a0d03a60e941368e8903ea0a7c7f387ad03cd06ce1f98729036507d681b901303ea0bbc7fb83f305ae26e20fad0370d6e0134774803d110e1af446b90290b3250ec015846d111a12a44c441e3820228340e9804d052a279c3678ddb1c0e0e1474482f103c60a7c7748ff7202603041f9827083c73f7476e8fd90fde063406083f306d20a144a940ab808a0a541cc81870202283402681d31bb602aa0e9cfeb053e40ea0c3c399077e061ca8640ab8732011414a80ab0606074c1df84cd03c5074e3fe829507324714080804d03a640dc774902909c2291c0fa8f8b0b6618420fac1932871074e14f8edd1fc23f9c16a85990b3623f474440ab852a0e64022805304ee1a340558187020304041548b10830f1a4434684fa82033f9414e8e5a8157011414a80ab0a3a3a241ca8090815707cc8c34045852a40146818d01020230cc7ed829b1f8a2834026900b0d6202ac1cc91c51302376c3489007008a3fbc09d872907da0b444a0893d11b20dd43a487450816136437e8395094211ac7c083c11bb901168e290012016133417787cb07023b847c08517030e13841ca8044815740140808c331fb60a6c7e28a0d20160a5405581d305e2040461990051fb60a6c7e28a0d20160a5405581d31ffa133400883ef1ffe) (ReplayFast.packedGroup 6 0x6ea02ec0550eb9000606b80e70016000402f818d01a6017409d90071fb61e7470287d90d5e401209dc00b01b60994131879d028a3bac76e889b0fb206ca06bc05d0292039a02ec75101a6017c00580db00ba0bc4160874280bb034c02e818d00be002c06d800101ae0b0409d40d78016035a0d9c6af1dd105263e98e0481af3fbc7ed8a951dc1034e02f800b01b6039c0bd82ff0366098c13282f11c0a0cbc69381e301ae0e7c19787bf0e5a1494069899303a648dc3cd86ef0979035e27a802a81a713c400880d307e233fa069c52503e6034c013814881a7038c3df8525070200c43fc80d301ae13ac31b8645055d07ce071802100ea0f041bd41e382f61efc29284e30b19074e44f88a30a8e37e420241b38e6e05ea0c6c17b065a38140bd800b01b6017c156800101ce01740e9831f0d9e1f4c3a8826304ca04ec7f7817b00e60bfc194828b050e349c4ec8186829713d46b1413b828a1e9c77440c192ea1f843a8405f82f60bf418f817b05fa002c193805d00be3f6c7e280011c0a577400589f1109e402a02fc17b05fa002c193805d0002051476d8edd1c0a0fec496892113e2213c77740018016036c000813b05f90006131826500020b0402f82ab1c9900067318e5d06063944073817b00020c9c3ec805d0f461d42000ce5d0606394470e826504ce039c0058e5b0f5a1d443e4845900ba393406085991346272c16a89cd1cae2cc46b1947f09aa000400486c481831c9c4d189cb08da273472b8b31050220da02fce5b1ca23874073800b05e2393c73180c10dba05ec17f87d30ea21e9c02e8525065e349c1f88011048e241c49d83af125e1f6ca3f805f006205269ee8134827705ec1918d2708723942073c035029209cc0a58184818b1c4c0c99016807b1b9426e402d8cf200d428c8751007a00b44a64053888a18c4527402d8a321d442ac85450aa22ef45da84c7044e15bc17a802c807b00f40058885036e036a01ec679006a00f43a885570aa614f42a48bbd176a03d44a68125030100f601e8761069a002c3f4871d01b500f633c803512e20d3400580db06ae1c743548d6301e2014a01ad0350007000c48f9193018a002c01a803d1fea215c98d831520620c4c2688f3c800700f47e68003204e011c1418238818b03142b49002818b00f401a833d05fa00dc7e680e71175013613f850105f9000e01a803d029a000c01a803d1f9a511409d8e590072013413f902f0d76098448f9193006a3fd460b89b9018a0fc479e83172035013600194451cb200d401e8fcd1fea063417c8ee7009a3cf41898fe305a60c6c818418d800600d401e82fd006e004e02a92f8800700d401e8fcd205a1ad4001800b04fe0bf401b84fd0d9a140402a8d630276096c49291c3004650440d94003807a3f3481686b5006a3fd41a687510272000c1828ee70d9a00fc0c6813b04c224941ba840b07e2406c00983011cb2013418b8f3c802700d401e83051dce3f3481686b5007e098449283750816004c12891c3036740d42218599007a3f3481686b50ea621f40129033078e200c3f5856c831b00f401a814c830f0fc40084003806a00f40a680028093107c4fc81ba80070d3417c902f0ea240b43cf90310276012401a803d1f9a3fd41f88002827700f47e68393072240cc3448f888007102c4b0895d2302464c9d180032ab104e637e8568818f27844d640498632406a01ec03d05ee40bc17a8ee7006a3fd402482bd204d012601e82bb006a3fd417b902f0e520bd4773805b0daa471470383991f1227cc808403d806e012417d803c809300dc81782bf006a3fd43948049006e099413180ab1cb20cbc196901b1fc60fc4168893b125e0324382902c809300dc132826300920bec382842e809300dc01ec2bf018d00d601a80cf00921d441a68143018e00dc193803c819f033c176830f069a40bc81887510cee1e7c42b902c819f00d480181430afe0962026c105027205f2024c03505d20bc480180c7205e00dc161804c807b0bc4161842e806b033c80182f305de01242668327007a00d2073c38507260e1c1c8903320223e2447983a2819f0c34024c2eb019e093c6888d130156039c024838505de3f341c98387072240cc8088f8903260f0c01895710b4a27e2073cf3d001602ac01b82ef05e63f34817949b123e2cc415a8fe329024c72063c6bf0309014e0c280ad0146358a026c7af17d100de00580da806b004413f800b1f9a40bc21c84090d76406ca4d892911b21d1439383252061004e7fa83f32021002e14a8053018e078c005807d04da004c142829d1fb23f8c0a5818501e2279c55995191fce0e647f587af03663f72009c053001609b414a81e3006a0134008801314a60e9c1cc8621228d004e01a804d0022002c029826d090e3e0401b80c71fb6018c12281e31fde0a544f3885b1dc203040738ffd0c420e240c6809104d60e9c805915f071e266c4a99001087e004a073c053001609b42438f810732214c0488395201501360f18fef001609b414a83ed02764f9a01ac053001609b4243807d052a078c063829d1fb23dfc0268fe70f9e279c3a8817b1dba0d0c060951d006a23a41f891931fbe19341978fe8809b031c029800b04da121c7bf81e31fb20a543a08a5306060e141d383990aca3fac7ee8fe10d6e166c1f987ef100646cc1c7400b80a6))))) (q (q (q (ReplayFast.packedGroup 6 0x12402282f505ee0ba46bf84050632540c3eb404584c601ac12084a500fa21ac037875114b601140d7868e808b160c06d8343008901be8868a5b0b06054a035c07101ea21ac131800500b61b54028824b00d6150c27984e90aee01bc2368637040e0d8c03a823b04f103a6a8c8e0722d901d61d3921e80d703d44a6806b015d01c602d824b00ea0a5c435806b00e203a40b081a500b603d4002805109360c0c08e810a81d303d40c282f705d235fca3e4071834a1b5402d81950496150c279816308da01c40d681fa80eb098c06d807502ca058c005407580d603d4435800500b61b54028824b027a188c103820906c635fc038807505ee1d540c2823b01d21f5c2f14177847600b2037c17502ee00da035c26301b601ac0ba8177001501ae133800500b61b54125813d06c601ac0378268827b03d4002805110d6126c09e426981ea092c6bf87550a05099e07a886b000a016c36a8051049611b404d848f027909963ef8750845b01b40584197832e124a07ec0fd0226089e1f88dc0834742f41f790c4832f43bc1f883ef215506263ff80ae81d317ec2f9846c81c7215c22340d38a7e034a029c519003b007496480e901c6213c0298237005903de11b800281c70fa400e84e3031203dc071818901ee036c048801d0ea2192c27180f50686065c3b480f903ba47140a682eb10ae09a41c988ac832f062442780f7803a138c04a8a4f110e21a44f581dd102a204c34d80f7284a21c40da816d0fae071415c4189812200742718095232e0624527888710d227ac0ee88131d0e1a6c07780f702da1f5c7d5819708da0ae20c4c01d09c6038c048818901ea024400e92c909c60254427894f047e1da41be81dd07c2471411b871283130074271884f0ed23e4c8e281dc81c715bc04fc84f03a5007604f80e901c6146400e82ef238a062200ec227034603a400e88150d0a204c0da884f149e08b431686271062099494581f1078e232425f426588fe4a2a113c4e301ea09aa0d1c0e9003a361404840e3834603a4409801d0d0a205411380e30122027c2718a39045a1c341f481b507be34b40dc8349064a03020d1c84f01d1038e074809f05de1b4c13280e30a8620542368189909e1e82071c0e9141a138c04f82ef0c96062428684c90f4203a417480950346099c30180e30d35099e271809f05de192c0c4850d098e1e8428c88c1097d068e09b866f00010626132809f05de03a436982e9034606248cb846c831304fc0c441a381d216a427c41958c0617e4236418987d212a409bc237000103a6048823f0812004204fc64b012a053404f8137129e1da443480e904ce06544af8519012a046425f81ff0db60622074c64b09c6053409b81d301d2027c00e82772a62471438080f505ea024406d82a303460d0c0f341a3a1c20e2c85f4137813e053432584e303463a1c8e28a510a1a1e843ef84c7118204da0d1c29f029a1b4c0d1809f04ca11b40ca801d0d0a213c11382650da6138c04a8a39149e08b41f4857b0e1a20c407782f507be030469689a7035e10dc4648cae853f138c42a41a38bee05342718815240213dc0d1419589c603d41a7830281c70f1c25984bc813f0e7c0a6801d0c96138c04a80e310d608fc51c8a9313a218cc10480e90062369c20f809f06920c0c27b8a910979038e4ce8010803b007414f8a392312065452788690c9645d407184e3012a0aac419881b05730f1c91942ab81c60e7a0e7c4cd2311065e04a8195039e5152071c0e3003a065c2718095055618b4435886910ee380c8c48195057215ec07a8519097e276c34d42b9855621ac00e918900320ab6368881508d90aae527829f909e0072071c01d032e038a09bc4bf1299038e2718851109a2054409860514724624010801908da15ec07a8137046e225a00ec4e3110e216404a894f047e0e040ca864b09c61da4313837d01c6478c1728197003a150c2ad85710ea220cc2f1849f09320f1c2e383e1148e252c11b86d705ea1d0a00ec64b09c603e48af8095129e08fc1c08195003200843b4862706fa038c8f18887032e0a7c08c838d08da007441e867b148e178c07a86ef097e1f7c15582ef0e690aae399813707ba02d214fc0190042138c443885701220a7c13386d501b6291c07a80b5010e0a8c75e83951c8d0a8e37e81e6853f0244271829d0dae29d41a6834911161d420cbc4e3032e0a6214ecf971f6a0e448424197812a11740cb41a383460c0a0cbc13f032e1b442368019118228e48c441978c96138c0cb88c1147245d42bd83df1d0d065e32b864b029a0a74264886905c2065a14ec13f0aee053432584e3012a230434d8a3922ea15ec1ef918901ee0bac06d8021051e02d434f42999182221a14bc11d06c50a46964816f11910a1611a83b48053029c014428189921f5a139c7d7017509c617582f5029909b6514801084d7253418342618856004212cc42b0a8d094611986730c3e048c29485df1931091e3c191390b8a027c1db42459182295a11cc9d5038e4d344818031025a0c4404e841f00f500a604e8030803700a400d8c1505fd07ce266801083c7165c315862f08ea00c20e9c61f261502ee0e480ba83672874008415382a6036a0c6c4cb006905ce0fb8236829307c411b41459d821eac75d4113822605ca09dc6ef0d01035e1f4823681a715545de405f878e) (ReplayFast.packedGroup 6 0xfbc38b83bf0796372c6e485e2802f00ac00b803702f229d40b78179060e03a402c80b4806f005c04d802b047a02ec05c80e908d211b407784f70d2a00dc18240b98172005c04d823d046e00ac02a80c709ea13a453a8305099a0d34185830d06921d4425f80db195a0d5437e808719d6074475340c78176026c2c484670eb604aa05dc09b005602ec02a84630b120d344b740bb813602ec0988588817703a40778017013608f401584f7060a093c01bc34d061a00da05cc017013605ca01bc4bf061605a200bc017005600dc05d8055077602e205dc0e904fe0c140b884f7182902e601b809b0056015418282fd09ea04da01bc4cd006d02d618386cd232e119a01bc03701761d4400c80e90b2e008404d802b01720c24186830f129a0d242c484bf01b602d4274931f0cb20d5431c85df0bba224a05cc01901d200ac53a830701de378405c40bb806e026c1a6844d0ae611e40248346806f00ac01b8055009e02ec1b0834d133d02ee01b804f00aa004404d8751017625342c484bf09d211941a4830b061a036c1aa835b010e137408340bb809e015404d802b14ea05ec2c4812508dd00de1278017006e00ac0748031017629d406383071ac637840b586910da21ccc14683830a3502ee04d834d025e02ec27481378b122532097c09b002e0d341278031041a1e0c4bf812f1299045e08b8090825f162425f812f29ad02ee01b802b0176024408b81370272099208bc483088d005e015801701d2045c09e41378176024409b86c71bc2212ca68846c8177001405d83ad07b652fc1fe83830c6e1a442798d62826f213c14e4117822e005c074809b0056054c2c44117802e04da01bc117006e00ac02c80e90296054e27b82db0609052e08b803700b203a404d802b026e162409ec0eb04d504de074802b026203ac4c5413181d204ae1a680ee822f016427985a708d100de02c80e910e2451c02c80e9013600ac01b80ef022e13dc2748305049e0d24184830d061e0d3406d8751097e1bf432c812b02620d540f2931f031e02d42ee8893286d045e1a6858881df00ac53a80c6806f01640748871005603bc27b81710aca05ac2348d630cce1a4429581171b9e00da08bc693202e0242077c05901d200ac13540e98d9a052a06ed0731e3a3d9c87e8ea9017e356204dc02b01ba1d440748a75004603bc063830704fe03c431d816f013503be01580e914ea1b346b184670032015402c82fd02064ddc3bd8091039e3eaa074c0e90d9a138c6b1846700b2465a074c0e9055a0a62074c94d01d2091402940e9805601541828059009e006406e875106120c2c26683490022036c04380e908ce4ddc08180912312230475140e9809e00ac36390490c1219bc08340dd805644341a58581069a031e183827f00aa095a05dc81d084102e60b5809b8e660c843a1407586421cca038c3630b6901ae09b862480a3080c0e68199227210a470140038476000a015c0510055016e6fd8db50f52386202bc05107d24712015c05300550146006802a809308ec005400d848a361c02d8263001a1b540a9400d87ce012411d8057001a03d4131805b0daa014412585431c0e0e640b6882f017201c417b82e91afe53343c1806a80e3092c028805b07ce003402486d504c6381c1cc816d00ae20bc05c823b07b618542a180f5000a02bc04d807500e102e611d83f50436045c10b407584420cc2024c00d129a0122038c05b00a2178c080849c80d7001402d86d500a2092c703861502da56c401885e308da107a024c263006d0036131800d006e0f9c11b400d87ce08dc174826307ce0034002804900b61b540b680510496090405884a913f200b4418883f12950126024833d00b61b540b68011081a036c1cc80e91536020c5939275165101261cc84f0808b228421b400d84c621ac0358045034a003417a82e90092187c31186432802296c18b823d01ba04f2024c263008a0694002886b00a248ec09e806b001a296c11e824b00b600c417482f705ea1b540ca807508da298c14080ba801b0114125805b034a0144002886b01de00c413186d5032a01ac02480c701720b84038800d04e501c6125805b00621b540ca800500a201c2063c0db0ea20d0c0d2813d0496016c01886d5032a001402884f709fe13bc103823d0ce2031c0f78029135a0582063c6d500b606540028051001a02ec20f8845037502e6024826301b60114125805b034a0144002886b01de00c436a819500d60c0c3aa84f5018e02e43eb83f8818f1d441a180050052031c0b0c5570dfa434a077c20b01de0b7c24d8302809301140d282630ec2012409e80ef05be0c0a09ec6d500b606541258031039204f4014815381d211b209ece0703f50126886805b0ec201140d286d5032a01ac435800500a2092c11e820709de0c0c17082df00620124279936080930014125804900e31f5c4fc40498092088c05c4049840e0e64201404580d6098c02480db008a4434037404580920114035886b04c6036c006806f0d1e296c0d7406f846e002a006c75101b6016c36a846d0aae021c00684f5242d0126435805b0daa0bdc024921708d9012617482f710d6011417a804907fe0c64a81831100b6092c50a83171b56101c6bf86d5083e129c37b837080930e8411f404580d621ac131800500b61b54028824b048202c425484a508aa)) (q (ReplayFast.packedGroup 6 0x934145856d0b2a0a1c32e842f07ca0dec00c82030936358a02ec59505121974126801b0f0e1fec04885cd0bc21774aa6878500b20ad421788cd037612546b1402780561fe43f987871175007e1268017003600ac416840d004e036c143828b003e34b43318a5a804f009c14580da804f10341268017003600ac416856d003e036c143828915e213341ff866306f2017417e401f8d16245a00dc6cd0d8e10ba00bc0b9016a005c25384a90056006c00f801100e6270c18c802680e70c5423040279386182418783f100f5007e00d8017004e007c33780b5094e12a401584cd04fe0c5405d401b802e009c0a38751003e19bc05a84a7095200ac31c8027016a005c0d480ef004e02d400b81470ea2129c1888309003618b431786ab011610140c3401b804e007c3378311005602d4184830500aa02cc14a801b002e195c24c847b1aa60fac42788470bc601dc03993b9075900ce1b187d4803f02d400b8027028e129c24c84a908f600ac01980b9018e0b8c18883090cae065c00f8886818f1d444ba827f0642270a05cc0b5002e009c05c81a8806702d400b8027035200cc05cc56901dd00ce30e801708f6009c33a801b028e1d440d484a7095200ac1a180b9035e037401940b5816a164400b8027027e35a400d81a9094e11ec01580c18b2e174c460809f10ba205c04891890b7902d63668017004e129c254847b005602d41a48e9f282220b44608964816b009c00d8017035204fc25384a908f600ac06d80b5119223040d782e3118223243a985b90d9a195c126845d12ca13f4147867b1a5a088410f80ec816b009c00d80170352027e4648a1d035d01ce03b83d103ad007e94c88430bc5006e01388c9002e009c00d80db094e12a4015866f003e38246a381f1018d007e013866f0036005c0d4813f0cae129c24c84a908f600ac04f80db05c6354c0f58e73002a007c0108073182a337c1848311032e0f9c1bf409f804e19b4337801709321a9c34c86910cae1a9444487f12aed006e01380170352158c09f8657094e12a40158349240e3a7c4168733003603bc1f186cd012215b432286a50b2a010c17e809b099a0c7405a866f046207c457891750371010e02a8c15019a4dca01bc7570251009e00b84a7095200ac01380c1134a00ac060802705ba00dc00b84a70952010c165809f016a1b3407740b5849e050204fc027002e12a4253802b0182010c165831d240e133401b80ef1a5a0bcc08d4027806e005c25384a90056027c01380b5055e19643cb80430692504413f82fd020e1b3402a8591287603a2021c04301b502d61a680b4820f09fc27e82fc816b1efc13f4027818200ac04f8043006e005c24c84a904fe0bf43668055016a368406d8c15004e455415787d31bae052411e823704de0f8c08b40b5805602d2074c6a5042903060218568816b056417e407b8cd2399c3709054808701ec00b84a7095200ac0218037047a02ea03dc017094e12a40158043017600ac01b8017094e12a402189c305c61f7c05a8bdd093201ec18c8997108e55dc11b40b5861a04cc157809f89ea13dc182407b802e129c254802b0086270c01b82e30fbe2f7424c847b00f60c2c1108847029a178c0f282ae80f7005c25384a90056010c4e1803705c61f7c24c833b2272093c17682db013e0abc22d80310f0601ea04fc09f0a5d010e01b8017093200ac12680c1069a0c4c18a83090622010c05a82371af618cc297814d055d02d624c8229120618cc22d852f055d010e060802b002e11ec2548499094e00dc1a6875106220c2418a8313016a08f427880e90256010c0838e5a80871bec021412b847a392c083c083059e2c5459488731639010e1538e411c5a397c72780430722307a074c1fb25321c4c2d540dd86260c444cb40c7854e03a461840c1802e129c254802b018200dc037802b002e12a401b80c708f6126425380dd020e01545ed8d5314ea0a540ac8c151bae007c0f58e72820f12ec1dd40dd818e00dc3e980ee818f00ac05a80370ea20d0c063906700de213c51f85aa818f005c25480370ea20d0c05a80dd018e390a074c3910b55037600b84a7006e1d441a180b5054e3e8c063c3910b5601ba060c5d90173369469782a7188902d601b814900b200dc00b84a7093212a401580bb049a02d403780ef17b61b344cd8591251620b43eb40b58952129c02c80bb093211ec184831109e2064c05a839b036102d642083e107460f9c0f480912a5e1c8c2f140378172005c25484a7006e00ac05a80db017750dc2d788ca8173253405a80db006e00ac0c140b5802e129c254802b069e0b2c05a80b904fe0c8442780c0817302d436880170a8600ac2548037069e129c16580b923aa504405d872d0de2203205dc34f002e00dc25380b5085a213c6dc87508173015404d40b587ca005c254802b094e0d3c16580370122026c3898091202e0fa48c3409b88b20bf201bc02b02de05e418380170a8600dc440887d10f21b3429982fd0e7a1d4c17f8163094e1264254847b099a22cc3eb8733063a026c06d828707d20a2c1f2823b0ca644e43f3409b8e661d4c3eb829517b6026c1478d2d016a08ec6cd9576816b265c2f182190c6d026e3a987d70ada194c1df8432806f00ac00b847b09521264253816f02f2058c18382ff05fa1ccc190886d099a0c7400880dd1a5a) (q (ReplayFast.packedGroup 6 0x1c2ab85510a8a15645da859d1779001e00d8033061a0d240158015002e053401180068067004c00d834d0ea2253400b8033002e006c4a68013008605cc01a4043802e010c00a801b069200ac0034045847a00d2003c0070b9e036a021c01300360d343a8894d002e00ce2ab85450ab207f45de402193f216ac058401f90c60cfa00ac01b069a1d444a6801700560c4c18480150aae07f43a8814d1069005600d83090622093400a834d0ea20d244a68017003e0be401082b100da045430184a5093a0114008899307fe0d8c202862d0066306c0e580fe8067194433d40218036007c17c830906220d343a88349002e008400880450d8e1bac26e80170066010a022d0f707e242cc858879f2169010e00f80150036093417c827128761a948ea8815111900ce1cf80708043006c00f827100360c4c00b801f000e00840fe8309062250044c982f9049a00544a68275006647542c8844300e2198c39f80428067006c00f83090622500417c86d1228d008600d83490b26253200fc01b0612005401583050d9a007c2718d62803f00ac00d8309060a1b341888313049a00541a4894d002e007c02691d50b22168c02280330022008407e404586120c44189894d00da01e414681130376011400889931355013601584e30609008611681ef0069007e00d802b06120c14271801b002e00ac18483050d9a00548ea8443004200ac00d8309003e0c12010c30906220c4c4a68113008a0044a00881522bd005600b92c9002e006c4a6802106920052022c227000d005602a8309009e0c4c1888113002a0d343a880db008a001c04180871b8637040fe83f100220ffc0268c5d07c2109c29a404d873e017c1df82928043013c00d834d0ea20d244a680170056004c06d8021008b155c2a8855908b62ed2010c5cf000d006e00b8019085e007c00b801b003210bc0008295005620b44e1824d00ba218437a84ed0ada0efc342401f89c6008a00cc0130056000400b801b0032007c0108157002e006c0008019003e00ac41687250fae013416d816d052a1294a278591008a15b43848051020227e40ea86e680a31d4442b805a808b191c2c88699101213742268005243e0402010c02b105a1c943eb804d05b605b414a80170dd60c7418f856d0b2a008403684a5289e00c405b81a7101245b2010c18901ea01bc03d890310f608746bd401f8032005c00d8001052a00ac41691d51ac6164425884b5003e09343eb875110ae2a0c02d8892803f5114000802b02ad006600080170056013c03b81568027005c9644001802e006c00983f7008a000442b84848003005c00d80db008a0004429808b00b200ac1f280e3012100060228853003e036c00b801306660fdc19c804505920b6c00c8001020656bc25585f9004201540354021825a042c3bb823b00a20472000c059025a042c3bb811d00421cbc000845700a3034c01a402183e206ba000c12d0216047411e8c1500010066015882d002e006c00f801306660fdc19c8a2f01b6011416482db0032014497c81030042191c8af92130b9619f411d92b301ce04d407a405180421a4c0c9818f01221e1c696879507a9011600f802b0e6602ac01140138026007c01580db008a1ccc02880b30a02285a059c04500a2015401592f90e65011600b801b005620b402780b30b2202d40228d6305fe0bf4221849d05b61f5c4a440b5859202ae00b80aa8167013c00b801b289e4754055c4e3085d004e00f8017003600ac00981070646036c055804f289e11b48ea842f0b3e02b428081af028502ae015873300a20154045c46d036d014600b802b060e022c17e4013803e005c01580db00a21ccc009804d0646062407a807b10ae2722009c02b00a21ccc00b80ab0646004c0c440ab8e66006c17e833500aa032c6b18c1509ae055409287510e5e0632045c2f306460622028c02300560144271830680a3005c0228501059210ba022c04f002e006c6b19415015a095c19a401f803e0ad406d401f8056005c03b8051003e011406d40718dd6017a022c329002e00ac03b831d105a0a1c1458289002e006c015804d1ac607f4083859105fa093403880cd01d6034403d86570c8227249b9873b008901ee11e80aa80e3006c126856d009a358c0fe810705fa09fc01884d300f621842eb808b01660de403840b3886e02cc311880d1b6102ce33289468117064c0c885a90b6a462c21b407b809a4be203bc055009e017617e831f0311014600b802b105a036c145805100ba0bcc15b842e80bb006c126856d009a0cdc06587f7182a055427888cf06e6031404840518056005c17e831f056a0622013c0ad015d007e00f8017003600ac06d828705160a240138329063a041c17e804d00aa358c0fe8051040a034402e831d020e19744a3405d849a0a2c352405180aa00ac416824d0ada165432e803109a6080c028805d0b4e1a9431b405d9ac6110ca1d915e80a316a44088050804f005c00d802b105a0934145856d0166009c3fa805d00aa013c05a405d85120934015803101164aa4438807a804f0ad40158017003620b4126828b0ada009c02e80b3051201dc03d808b00aa02d617e831f023602ba045c24d1206087404540b3824e0b6c19b408b849a24cc090831f182a0bf203dc24d0056013422d82db063e091a03bc2b714b6005c00d802b105a) (ReplayFast.packedGroup 6 0x13c45ca8841016d020e0e9884b0dd9015e2cb805680df1db43cc82131729015e0cb89bb12da071402f948b0875014e0168113006a001401b860301ce076c32c813501fa29140cb89bb12da23fc029807d0b3e029c04e8151029e036c06f810503c62fec59c95d1081a103c6f681f301962d22029c02d01fa065c4dd896d022600d400280370c06039c0ed8017097a014c1f08b3880a7001407381b72896036c0c795d0806f00dc0168113006a039c029841d0199014e0168135006e0d24029812b162a065c4d7917107be2c749708eb7082a2cb41308ffe80a70d240168113006a00140738135026e26cc48680530bde0d240ed8035002e0ec420683df16724f0c1ae948b03c207cc3cc80c700fa0ccc2e682b70979014e0168137135e25542f78113006a039c09a80e302ae0d641d881c103e62d2420684f10f32031c1af8333104a0ee201bc02d022600d406d803700a6055c07e8a411629014e00280e703b600b4029879900ae05c40c38105278614bc318931280af52bc58e4053805a04d40298b2d07522c52029c00501ce076c32c802d022604d40c383b1037a06fc9e1840d1692104c1cf883303e6014c2f14037805a036c089803501ce04d40668cad17a633a401b83b1163900de01682b301c62cb2016c083006e036c0c480d3005a08dc0fb81f907c2075450781bb0e3213b402b8cce805b00dc06d818901a6037401680e7021a2d140668cad17a601ba086c18901a600b40738b29006e036c09a81bf04ba35445e5882f018d0376041803701b606240698a6b026a0f845c88035001600140ea809d014e08e45a293f3021a08045e581f301b9020e01b80db01ae0624069803501ce1964002849f08fa215c42988491a46398c8228083165216ac94583951f1d035e11e82370b5602a620481b280df2f2c1598b90806f06240698037036e00141f4802c806f035c0c480d3026a00d4073800503aa01f42cf80a900de103401b8b4507be10545c8406f96520d240eb8fff168a01bc21a801f1795075e59481bf06923ffc0eb8b912bea35441308bca83af0f5c4ce807083ab0014073801703b608420e8c1db0049063e20b8415169103d60e880f5026a01e40ea818f01fe105c1d8812b036628c4204818523f202420c7c0b91956103c0c7812c83ab055c07e41d1831216e407f81d101ea04d420b81d524da495a0eac1b301f9074607a8135082a16e4af980fe8203040407b40f581ee03d4080c3e1025503d607a8101002e03dc1ed9301025a10f404181890be20242080c0f712360402010c02103cd03b6a7281e6813f027c0f3403d807a079a074c0ed03cd001600280e903cd039e0f3800501cd03ce07981e681c7038c0f3406780ce079a0e7c00506cd07360028466828b05140f34025800a00920e5c0050ba9008e00280228393079c00284ca8373161c0f341b18542079a069c0d303cd06be47281e6835b079c002883a834f13940f341a58a6a079a0ccc35303cd065e2f281e6832b00146d44191872e079a0c7c2e703cd020604081e6831b3d040f34189800a2ed20c3cdad03cd0616002942a83073dbc0f34179892e079a0b9c86f03cd05c646381e682db33140f3416b9992079a0b4c00514c1059613e81e682c32ae40f34159aa7a079a0abc87303cd05564fd81e682a7001439e414da482079a0a5d4b303cd052645781e6828f4c240f34143992e079a0a0d44703cd04fe8b581e6827b001434441398f4e079a09bd12b03cd04d61a281e682630d040f3412f8ede079a096c005176504ae0028b22825314dc0f341278a92079a08fc7b103cd04763d581e682371e940f341178a9a079a08ac55103cd044e2ac81e6821700145d841078f66079a081c55303cd04060ec801081ff00145dc40fd800a2cfa07bc005171503d60ec8079259200b2042c07d010a184a03cc1e7000a15442ac95ab176901ce8ed88070962277a035c3c70421017643181b2805b08dc07b802c80a718b43178078809b0f845c840338c6600ca00dc005152d00661f0804908790036179832703110016271805d000a09c4525804d060a0c3c009400589c6192c029805d00362a1c00c842f00d6221c446862d03ba003403980050e6501ae40b80528033014c00c86e5102e138c325897900ba2234293894a8033017427180530c960064282881703a5017602e80f501b609c403540f587ca014a010c79d0041027e3ce8766807b1e7401e4011813e0042077d22f002103b63ce84dc81d31e742c440e78f3a0aba071c3ed0f3a186a033c79d07da019a06ec259002100be017801081a71e742a740d191e20042066d5090021032e2a38010818f53e400840c591de004205dc7ed002102e69168010816f53a400840b587da448a059ca27002102c68dd8010815732cc008409b8a1e0042045c7d5002101ee435801080f31014008407786ee0042038c423002101be214801080db0fb421b406b80a6091400d806f07ce014a02fc65b1935017600b805d00a500869d384dc803b38cc7ac848d1eb90016002838507ca211c42c80208037006c2bc801d01ea005c02ec817148d016e04d873280a3036c1f38048809f07dc11d404d8056077a00dc4e30035010e30183ab0971006e07a894d00361422019c481023e14a200dc02b060d005607286ad11d9004e009800780360d343a8894d002e)))) (q (q (ReplayFast.packedGroup 6 0x394796890b032620043f78f608077004c00e82a501b5007600e8023002604e417982f1003e00ec83f8ef920ea0c84826806100b63d32030c01f05e200ec00e804b82b6033a01dc01d002604e417881751fa600740ba802305e23f2c190801d02ea004c17982f100763f0402d8eda80770bc400e817502be3cc200ec01302720bc4176801d0076005c039896a8077004c09c82f1003e00ea00ec01302720bc400f801d0077019483f401d802604e417982f105da1be400b801d00760c8473e804b1c5e39bc70f8e6500b701041668c5480971be4510804b1d923d1c4de8f4a80972aac46f88e1166223ac62a88aa807704e483b8e751e9e3bfc02082a91556443c62a401d85e20bb40b18733065a3f4a009c2f305e20bb400f86f90026417400b905b003a39a4246853302a600ec0b1805a8077005c82d8e69091a06a4833887d20ca3bd40208d2f1a621be47a4817b1a7a0184476918f11c600ec6d9952b011a16647c882951386076402588810c6e0124a1981b5073e08641ed8e72809721e4833401d85da004c178801f20ba05d47e2401385e6004c176801f1e1a007471081751dc10076176801305e6007c78680171e16123415385c900c23b3c0b18ee080270bb437c804b003a122c0328012803b012c17882ed003a1ad437c8d590f6a33044e18391070e0e4c7218e8f1d36064c1df87c0803b0bb40258017017e01a400e8f5902c64002034c2f105da1be415389c3063e38ca00ec0bf00121be4176804b002e01a4246801d02c63942034c2f305e20bb42e48e3300af058c06d858b0595012e176803f003e012c00480bf0982015c0af806880af3d6c18f909280970bb4025887d11061ad43da8cc1052a0a8c14d8385070e0eac84d86f907d620cc1df83cb073e01bc6cb8d990bc5012e35a82ed009602fc63b87b5070a0a54151829b07560fac1c9838721320efc860404b803e0bb401180570d6a012c7ad806982ea3cd2025c03f05e60bc4176824f02be035486c83930506330448f800f031601a453e8fa1009600c40c990bd0fde0da42bf81a280af43240af8f58803f047c00f805705da0bc4179807d00464344785905b00f21ad40428c771eb2056c80040858726213c867407d80ae0bcc17882ed023e046c298807900ca3c448318e991ab200243ba406585da003202bc11f023a019402b801f219a00ac298818d00e71be403a4057823e007c08e8065219a00ac183853100f2059c02b8103039e049c397818880af019408f801f023a43340158531031a01e402b906080cb007c17582e9061e046c08e85310df2442479381af00f21ad40328c7719823de4004815d0eea0512032c39107263ee409e911e806f17440e4401f803e1224359811b023a00dc03282eb05d23c9c77e83151e060a6c12181150f15019603c801f023a047c3598489006e3c3c17790610a62063437c84490e32015e05680db0642207a00fc4890d66047c08d82ed05e600dc78882f3023e0bc417686b3091200dc77a80570a621be400f887d1e123c4c1c9892b26ae247c492811502520dd447a840b064e10440888ece806f01e426d8041006d015e78a9067007e01e426d803788a24644072402180ca130200fc8a7003e0e7c012401f878e076c04f40119a9e1ed2002c00507d20042002c00501b60044964801707ce025446088c90c8a17fc32b801f005a021c0768c6523b607ac010402d805a01cc25684b104f500b603784bc803f07dc4644011800a007c01b8b2d005a036c00882b30812230c58e402d917600142048010803f00142fe85b9005a1be403c81350c8a4b2446080f5002e4c0400f8bc700ae01bc25e807d010a02440da8e1501f62ff43fe82c51ae1021600285b92592005c9808bc70bd609b41ed83e519d22e542ed80da80af03d415193050881007e00292c9002e4c0407a802d026a007c1518c0101b60f7c5c783e5260a024200fc0052592005c46086450bfa00b437c813500de12f403e805704da104c00f4057800a23042fe802d0df2025402b8e39110e217443487650fad015e00292c9002e4c040da8091005a1be42fe8645118201bc25e807d00ae03d432b87fd01f62eec0aa8a0d171e3eac06083c080df25641e38817102605fa02bc5fb0ac60742016c079005a00440024053aa2e16ec45b86cb01a100de2dc8004805b130c01680050b7217f45968a7301fe191422e88c1178e17ac4ce83db102e32445ca88890eca57a4433811903fe243c42e89830962112c0bc402d805a036c159841310c62244002813508761d3c4b38969138231c4932890d112a170c2db85bf225e52e40d28b15163a076c2b181c2805b104c43181350876259c4e09257005a0f7c58e402d826a10ec4b389c1112a170c4b4890d0e9e04bc002833f23fe0f7c5c68563010900a66f68b94800b035c0168113026a00d40738005002e076c01b86030052014c2cf83e307ba12f404882c705821d7a029c1c701b6002c09986ff045618cc0494029806e0f840168113006a001401b860301ce076c00b80290b3e06dc25e402980a600b40ab80f7005a014c06d815714aa044c01a8005006e180c07381db026a065c4d7806f14fe015c014802d022600d4073805302ae065c4d7806f136a27948b8800b000a00dc30181db002e04d425e86f902e61d04041852f020a0c5c18694f32a0e) (q (ReplayFast.packedGroup 6 0x2bcc02dc0151652003400280030a6632d44d78a2d0a622cb4521860b29e62c740828020802b001432292c90ad600544608284802b016c2dc820f165a2c940228023163a26441ed87630e0e024400a8b2680b700140d492c880b315ac0014041817e34f407080411d2500561e4801480af06c400a405591ba0052029c5ed002901462d08014809f380400a404782ca0052022c1590029010e0848014806722e400a4031828e0052015d3170029009e5198014804b050400a4023827e005200ec44b0029006e2628014801b18f400a4009822e0052001c0050046000c4a6800d00a6036c004826301520242004c00d003a2534004842f060e09fc0b3807480130054001894d001a014c06d8127003a008c11783e501220254092802501b2016c09c800905fa03c40b3801b1d9a1ccc1959104804b024443e88151afa06d47d9400d8006049400680510d86285a006c0150006049c092800d0a22215c14a8f73022223dc1608853230242044f8911680470074001800d00464b2411d4023846a2d140118b430b56092400a40238c9247e40489301102a465c015836500b2006c07c401d802a0114001c125129a174430f800303da008c0c080470039008e09285d1099e25340128023032a184c09285d1004a1bb44a6800300460bec267819501e214b406d869f049a2682011c0af004e008c06d813100ad009600181250ba218ac0ed894d00620bfc05780a51e0e0e7c29d8845004900c609285d1099e065442b860e80074b24001813100c2036a001c00d035a04940ed894d21b6000c1d58043015e0154031401d801a2d1407880eb003a36ec53580310066097a006c00d002a017c06d8131000a013c078820f25920124031812700a6215c86d40638c0a076c1d58043004a072c36384b111b6215c4f1405f80be013c002829080bf017c0028061815a184a02fc20f00be0fa40bb405f802a049c10783e90005013e002820f259204940c0804f015d016e28a90d880af30fc00a4053802a049c09882a321a5014637480e88097065c00a4047802a045c01a4045824e00d200cc015022e1444022894d003101160738044807f1a6c40d885d0e821be4083403b8072031a017c6030b3e00ba01cc01508364d940cb4037802a18f42628142805f06ec00b84bc805b2244add843d19d10086038807b011612440f986230c6601dc1aa8585111a1e4434d401d82460074319856b2926094200ec56b02463274128401581ea0074090801d007203dc00a812b038e08bc01781692b0e02ac311862f0c6618d40108037135e270492b80ff0076109405080f102fa005c302882f11664c8c02f8523027600b201dc0970c0a0f9c4894021803a005409581c7045e00840554039803a005401c812a806f0624096818526de32d42988036807308bc1124015807203fc0178189003a02e49ba80148073007401c802f031206cc09081b900ce042c07b85f50a6618cc2e84039805e062407980db005e062400e81b307be0052017c8c9003a03d4119401d81fa007400281690312159c09581bf0072014c07f826d08ba094c964802f012204b408581a901ee163c0ce84e6807300740c48e8b123a282401c80f70b72495c07f4039837e00740c48005005f07641ef82532592036c08581a70351007600e802f00ce102446180f6805f03f400e802f01ee44fc07780fe805f007407e802f013603fa017c1d9007204b40fa8071005d007600e8100807344c44d7800518e2258ca79876d020a25340594021a3f2267200ec01d004203f46b28cab0259008600e80fd0c3203fa00ec3af0cbe03bc00280fd0256522c07f89150c160534298801d0392181406d83ab036e180200fc1c7045e02c200ec1270206062200ac06701ed004e092852e80230f94028400f800a06a2006c005129900260f9800d003a1ad400982a50012004409c82f3003e21f47928f29002e3c84190804700423c12006c00f003a0e4c006400f803a1ad400982a500120044179800d070a0e441c3800e802302fc3da400f9db23c5c0c980b508723c6a006c2f30012004c00e82a50d6a007c63b825b123e2cc41ce800d08720c941908f00801b0a9435a825b124e239c63b81391e46005c78f8047001a05d46b98e28801b04e4776400980120034009801d054a05d40af86b51e8a21f406d80ad02ea057c0078391070e0e4c79782551ec5003e43e8f43002e3cec1798ec70022096a004c00d002e004c00e82a502720bcc007803b0012005424686a3123e2cc419080c91ea50056006800905e6003c00b80130df21edc43e801d054a1ad470d8e371c7a1e041c98011924a00548e1844b10090026179801302720074152800d002e003c01d86b50642004470d8e31007e1ed400484c080231ad43518039124e239c008808f00c63b2a01dc6f91c763dac7ba8ed50f123562007c013003a0a9417982f105da1be402b400d8026007415286b50272007c01d804b0f0200fc49388e7001a00440328eb4801b004c09c82ed003e003c0069104801f004c00e813900961e0449289050d6a0a943da800f007e007c366801b039a01642cc80651f620e440d0404b85e6007c0328f228077004c00e82f305e2007c12780230076026405680a300960a9435a87411da63dcc7b487810f6a21f44928927017a003c0618f712386466c0188a7d0726) (ReplayFast.packedGroup 5 0x240088b9527520f9470a400b80120044098800b0026007ca45801503662d2200ac1b31bd9004e004801117962e44afa927100ba2d12005c009002233a400f800b10c62f2a004c91b03660022005c007026200445e580050e9e0cfc0c880890015002600d800908121d3400381bf002900265a2800700360014008800906ba004c005840901e6110200fc007001204c41d8401b801a08ec006800507b6024400f801b201a0d3c0cf401f826210f200dc00d000600d400b930100f602440da801f0a16006c3b2887d0e260bdc4c088571bbd007e0068003006a005c98081b50122188c43f871307be031406d82e90091006e0068091002e4c040da809500f6142c3b2887d01761c4c08c898110ae01aa001c53100060722008c021105e22cc4328e71089e004200ac1311aa100360ec8007801a001400a800b164a006c5948007162a06cc01b92bb16590056006801b1652001c58a8005029226bc4c789c1003e2cb40118b250006048c00b9301164e25340d98015082656ec92b80db0eda4a8c58e401f801a001c95d8b14803700340038b1500330014306400d800e00142b3877100322d140068149136a27945228605003600fc9928b410eda00ca00dc00d0ee200645a28149135e263c5a480231682000c00b9301168600144a68125002a1a72006c77100322d1400681ad000a002c5a0801b01de2d240979449008622640cc83e100510066002801e802b000c00b801d029226cc932800d02620a8c0c1816d00a6432c3b6874108e2020c2974013969200dc5a0400b8a66000a003c0150016004c003804d177a00645e583e7004326740774019882a01140a5882b12ce00840184007809626ec4b689af131e072400c83e12916001c1098bc1006600ac010c14d08e2036c0db802e800f0f840e4876d000e4c040108bc7172a020434e40218c1604bc5c64019809626bc4c7802107c20062010d2290072098200cd3250eda48a4206800d171a00ac077820113dd004e0058015041e2ca4592804b135e45c40a58b2d01de006475b8b1c8017005401d8003002e0014298803d2602002c0098bc714ce290c305812500422e3a009c69d000a000c29980270ffa05244d99265001a04c4151816d0306014c3a0876d08e2074c009400b8006005c0028533260214445e1801d129a04941f480db0262002c7ac816f02ea3c2c7498041017e01fc087403d8c0a0014001853307ce4c94459882f012a1e343c983e90d36206c42e8765007900ee00280030a6600545948a2d001a32d44da89e500b600ec01fc0030a624c94459882f0eda1e343c9803e8077016c00a8b290b9a017c01d8b1c80bf))) (q (ReplayFast.packedGroup 3 0x9b41ed806c80170004003800908324b2400b930102d6052c012826d12fa242404881611a76036c1ef8b8e80130004003800500064b242dc801716922f0498081bf178e013c00e809100aa0d1a002c00500b20002001c01900030014006800700120044001800117962e4400a8091081206cc11d8b45006a24449708017071626649808051178500060038013009626bc4aa8003001200540488001232e10240d993c311f60e240ce81ab171d0006006800700120054009804b136624344d789c10bde002c06d834f033606d49d4923d26022ce400081b30eda00b200ac00b068d004e003804b136624342f7800b01b6) (q (ReplayFast.packedGroup 1 0x400492c9002e4c040058b431682015c0ce804701220f6c59c400b800a001c00080032592005c98088c10012224420c800b1776013c00e809121ea) (ReplayFast.packedGroup 0 0x192c90001000e001800f0001000e00280070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36654 : (runProg 6 (evenMask 217) (s36654,get4 s36654 0) p36654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h32 h64 h78 h87 h92 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2970 u60 60),(R Z7336 u16 16),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z3882,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),(R Z5473 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6678,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z156,(R u126 Z3198 126),(R Z7478 u64 64),Z156⟩,⟨(R Z959 u23 23),Z4212,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),Z6058,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2493 49),Z6800,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3412,(R Z7816 u64 64),(R Z298 u78 78)⟩,⟨Z1144,Z4834,Z1144,Z1144⟩,⟨Z1988,(R Z6246 u16 16),Z1988,Z1988⟩,⟨Z2651,Z6951,Z2651,Z2651⟩⟩,⟨⟨Z403,Z3654,Z403,Z403⟩,⟨Z1305,(R (R Z5122 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2095,Z6428,Z2095,Z2095⟩,⟨Z2818,(R Z7176 u16 16),Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z2990 126),(R Z7374 u16 16),(R u65 Z25 65)⟩,⟨Z756,Z4008,Z756,Z756⟩,⟨Z1591,Z5818,Z1591,Z1591⟩,⟨(R u109 Z2316 109),Z6719,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z178,Z3241,Z7553,Z178⟩,⟨Z999,(R Z4356 u22 22),Z999,Z999⟩,⟨Z1870,(R Z6108 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2516 113),Z6837,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3489,(R Z7850 u64 64),(R u87 Z334 87)⟩,⟨(R u87 Z1187 87),(R (R Z4912 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2022,(R Z6288 u16 16),Z2022,Z2022⟩,⟨(R u124 Z2674 124),(R Z7021 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z484 u14 14),Z3719,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1342,(R (R Z5144 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2178,Z6468,Z2178,Z2178⟩,⟨Z2843,Z7232,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3080 124),(R (R Z7394 u16 16) u64 64),(R u1 Z42 1)⟩,⟨(R (R Z829 u78 78) u96 96),Z4108,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5978,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6748 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z200 1),(R u126 (R u124 Z3302 124) 126),Z7641,(R u1 Z200 1)⟩,⟨(R u92 Z1030 92),Z4628,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1889,Z6156,Z1889,Z1889⟩,⟨(R u49 Z2532 49),Z6878,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z360,Z3525,Z360,Z360⟩,⟨(R u32 Z1219 32),(R (R Z5066 u14 14) u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2057,Z6334,Z2057,Z2057⟩,⟨Z2734,(R Z7065 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),Z3769,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1389 92),(R (R Z5177 u14 14) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2223 43),Z6514,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2870,(R Z7293 u16 16),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3117 45),Z7430,(R u1 Z89 1)⟩,⟨(R Z908 u22 22),(R (R Z4158 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1774,Z6022,Z1774,Z1774⟩,⟨(R Z2456 u64 64),(R Z6777 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3352,Z7680,(R (R Z268 u14 14) u22 22)⟩,⟨Z1077,(R (R Z4761 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1962,Z6206,Z1962,Z1962⟩,⟨(R u49 Z2588 49),(R Z6920 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z387,Z3601,Z387,Z387⟩,⟨Z1255,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1255,Z1255⟩,⟨Z2079,Z6384,Z2079,Z2079⟩,⟨Z2776,Z7122,Z2776,Z2776⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3826,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5257,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2240 107),(R Z6628 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2888,(R Z7313 u16 16),Z2888,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z2975 124),(R Z7340 u16 16),(R u1 Z8 1)⟩,⟨(R u109 Z663 109),Z3886,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u32 (R u30 Z1520 30) 32),(R Z5493 u22 22),(R u32 (R u30 Z1520 30) 32),(R u32 (R u30 Z1520 30) 32)⟩,⟨(R u45 Z2299 45),(R Z6686 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z161,(R u126 (R Z3207 u94 94) 126),Z7483,Z161⟩,⟨(R u87 Z968 87),Z4240,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,Z6074,Z1849,Z1849⟩,⟨(R u49 Z2500 49),(R Z6805 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z315,Z3432,Z7827,Z315⟩,⟨(R u87 Z1175 87),Z4876,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1992,(R Z6262 u16 16),Z1992,Z1992⟩,⟨(R u124 Z2659 124),Z6974,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3671,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1313 30),(R (R Z5129 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2099,Z6436,Z2099,Z2099⟩,⟨(R u87 Z2822 87),(R Z7182 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u43 Z3016 43),(R Z7378 u16 16),(R u65 Z29 65)⟩,⟨Z774,Z4036,Z774,Z774⟩,⟨(R u87 Z1612 87),Z5843,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2321 109),Z6728,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z183,Z3258,(R Z7560 u64 64),Z183⟩,⟨Z1008,Z4492,Z1008,Z1008⟩,⟨Z1876,Z6116,Z1876,Z1876⟩,⟨(R u113 Z2520 113),(R Z6862 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z341,Z3496,Z341,Z341⟩,⟨(R u87 Z1191 87),(R (R Z4916 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2044,Z6296,Z2044,Z2044⟩,⟨(R u49 Z2688 49),(R Z7035 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z495,Z3735,Z495,Z495⟩,⟨(R u92 Z1349 92),(R (R Z5159 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2201,Z6478,Z2201,Z2201⟩,⟨Z2850,Z7246,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 (R u92 Z3087 92) 124),Z7399,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4126 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z5986,Z1731,Z1731⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6763 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z213 1),Z3318,Z7667,(R u1 Z213 1)⟩,⟨(R u92 Z1035 92),Z4692,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1924 109),(R Z6166 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2552 113),Z6886,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z369,Z3550,Z369,Z369⟩,⟨(R u87 Z1228 87),(R (R Z5072 u14 14) u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2061,(R Z6348 u64 64),Z2061,Z2061⟩,⟨(R (R Z2759 u22 22) u62 62),Z7070,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u107 Z547 107),Z3794,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1393 92),(R (R Z5183 u14 14) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2227 107),(R Z6530 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2874,(R Z7299 u16 16),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 (R u109 Z3139 109) 126),Z7436,(R u65 Z115 65)⟩,⟨Z923,(R (R Z4168 u14 14) u78 78),Z923,Z923⟩,⟨Z1779,Z6032,Z1779,Z1779⟩,⟨(R (R Z2460 u16 16) u64 64),Z6781,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3372,(R Z7684 u64 64),(R (R Z273 u14 14) u22 22)⟩,⟨Z1122,(R (R Z4767 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1970,Z6216,Z1970,Z1970⟩,⟨(R u113 Z2604 113),(R Z6927 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z391,Z3616,Z391,Z391⟩,⟨Z1279,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1279,Z1279⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,⟨(R u126 Z2780 126),Z7152,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u92 Z594 92),Z3831,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5346,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u43 Z2244 43),Z6640,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2892,(R Z7317 u16 16),Z2892,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2982,(R Z7347 u16 16),(R u1 Z16 1)⟩,⟨(R Z746 u16 16),(R (R Z3978 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u32 Z1575 32),Z5662,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 Z2308 45),Z6694,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z165,Z3211,Z7496,Z165⟩,⟨(R u87 Z981 87),Z4272,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1858,Z6092,Z1858,Z1858⟩,⟨(R u113 Z2508 113),Z6821,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3437,Z7835,(R Z324 u23 23)⟩,⟨(R u87 Z1179 87),Z4885,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1996,(R Z6270 u16 16),Z1996,Z1996⟩,⟨(R u124 Z2665 124),Z6979,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3682,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1324 30),(R (R Z5133 u14 14) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6444,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2829 87),Z7190,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 (R u107 Z3033 107) 124),(R Z7385 u16 16),(R u65 Z34 65)⟩,⟨Z810,Z4056,Z810,Z810⟩,⟨(R u87 Z1616 87),Z5962,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2325 109),Z6734,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3263,Z7618,Z188⟩,⟨Z1021,Z4530,Z1021,Z1021⟩,⟨Z1881,Z6126,Z1881,Z1881⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3503,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1195 87),Z5032,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,Z6304,Z2049,Z2049⟩,⟨(R u113 Z2713 113),(R Z7053 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3759,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1371,(R (R Z5165 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2205,Z6488,Z2205,Z2205⟩,⟨Z2859,Z7280,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3092 124),Z7408,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4138 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z6005,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3322,(R Z7672 u64 64),(R u65 Z227 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4751 u14 14) u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1936 109),Z6174,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2556 113),Z6893,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3559,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1234 87),(R (R Z5077 u14 14) u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2065,Z6356,Z2065,Z2065⟩,⟨(R u126 Z2768 126),(R Z7081 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u107 Z556 107),Z3813,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1400,Z5197,Z1400,Z1400⟩,⟨(R u107 Z2232 107),Z6610,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2879,(R Z7303 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z3147 109),Z7466,(R u65 Z125 65)⟩,⟨Z930,(R (R Z4176 u14 14) u78 78),Z930,Z930⟩,⟨Z1784,(R Z6040 u16 16),Z1784,Z1784⟩,⟨Z2482,Z6787,Z2482,Z2482⟩⟩,⟨⟨Z285,Z3378,Z7727,Z285⟩,⟨Z1128,Z4791,Z1128,Z1128⟩,⟨Z1979,Z6226,Z1979,Z1979⟩,⟨(R u113 Z2614 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z395,Z3632,Z395,Z395⟩,⟨Z1287,(R (R (R Z5098 u14 14) u22 22) u78 78),Z1287,Z1287⟩,⟨Z2087,Z6402,Z2087,Z2087⟩,⟨Z2801,Z7161,Z2801,Z2801⟩⟩,⟨⟨(R u92 Z603 92),Z3848,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u30 Z1468 30),Z5372,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2251 43),Z6654,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2921 113),(R Z7321 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z2986 124),(R (R Z7352 u16 16) u64 64),(R u65 Z21 65)⟩,⟨Z751,Z3988,Z751,Z751⟩,⟨(R u32 Z1582 32),Z5738,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2312 45),(R Z6708 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z173,(R Z3236 u64 64),Z7510,Z173⟩,⟨Z992,(R Z4336 u22 22),Z992,Z992⟩,⟨Z1864,Z6102,Z1864,Z1864⟩,⟨(R u113 Z2512 113),Z6826,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3464,Z7843,(R u87 Z329 87)⟩,⟨(R u87 Z1183 87),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2017,(R Z6278 u16 16),Z2017,Z2017⟩,⟨Z2670,Z7010,Z2670,Z2670⟩⟩,⟨⟨Z455,Z3707,Z455,Z455⟩,⟨(R u92 Z1335 92),(R (R Z5140 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2155,Z6452,Z2155,Z2155⟩,⟨(R u87 Z2833 87),Z7200,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3042 107),(R Z7389 u16 16),(R u1 Z38 1)⟩,⟨(R Z825 u78 78),Z4076,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u32 (R u30 Z1627 30) 32),Z5970,(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,⟨Z2329,Z6742,Z2329,Z2329⟩⟩,⟨⟨Z192,(R u124 Z3295 124),(R Z7629 u64 64),Z192⟩,⟨Z1025,Z4596,Z1025,Z1025⟩,⟨Z1885,Z6144,Z1885,Z1885⟩,⟨(R u49 Z2528 49),(R Z6873 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,Z3519,Z354,Z354⟩,⟨(R u87 Z1199 87),(R (R Z5061 u14 14) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2053,Z6322,Z2053,Z2053⟩,⟨(R u113 Z2720 113),(R Z7060 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3763,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1384 u28 28),(R (R Z5171 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2214 43),Z6504,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),Z7287,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 (R u92 Z3097 92) 124),Z7423,(R u65 Z70 65)⟩,⟨(R Z904 u22 22),(R (R Z4146 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1769,Z6010,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3328,Z7676,(R u65 Z237 65)⟩,⟨(R u87 Z1070 87),(R (R Z4756 u14 14) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1955,Z6186,Z1955,Z1955⟩,⟨Z2575,Z6915,Z2575,Z2575⟩⟩,⟨⟨Z383,Z3578,Z383,Z383⟩,⟨Z1243,(R (R Z5082 u14 14) u78 78),Z1243,Z1243⟩,⟨Z2069,Z6374,Z2069,Z2069⟩,⟨Z2772,Z7111,Z2772,Z2772⟩⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,⟨(R u92 Z1442 92),(R Z5214 u22 22),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2236 107),Z6618,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2883,(R Z7307 u16 16),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 Z3186 126),(R Z7473 u64 64),(R u65 Z130 65)⟩,⟨Z934,(R Z4196 u22 22),Z934,Z934⟩,⟨(R u107 Z1815 107),Z6050,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2486,(R Z6792 u64 64),Z2486,Z2486⟩⟩,⟨⟨(R Z294 u78 78),Z3388,Z7804,(R Z294 u78 78)⟩,⟨Z1137,(R Z4800 u22 22),Z1137,Z1137⟩,⟨Z1983,(R Z6238 u16 16),Z1983,Z1983⟩,⟨Z2628,Z6940,Z2628,Z2628⟩⟩,⟨⟨Z399,Z3641,Z399,Z399⟩,⟨Z1299,(R (R Z5118 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2091,Z6420,Z2091,Z2091⟩,⟨(R Z2811 u23 23),Z7167,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u92 Z610 92),Z3868,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1504,(R Z5439 u22 22),Z1504,Z1504⟩,⟨(R u107 Z2272 107),(R Z6670 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2937 113),(R Z7329 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2971 u62 62),(R Z7337 u16 16),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z3883,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1515 u94 94),(R Z5480 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2277 107),Z6680,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z158,(R u126 Z3201 126),Z7480,Z158⟩,⟨Z960,Z4220,Z960,Z960⟩,⟨(R u107 Z1830 107),Z6060,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2495 49),Z6801,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3415,(R Z7817 u64 64),(R Z299 u78 78)⟩,⟨(R Z1145 u94 94),Z4838,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1989,(R Z6248 u16 16),Z1989,Z1989⟩,⟨(R Z2652 u60 60),Z6955,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z404,Z3656,Z404,Z404⟩,⟨Z1306,(R (R Z5123 u14 14) u78 78),Z1306,Z1306⟩,⟨Z2096,Z6430,Z2096,Z2096⟩,⟨Z2819,(R Z7177 u16 16),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z2991 126),(R Z7375 u16 16),(R u65 Z26 65)⟩,⟨Z758,Z4016,Z758,Z758⟩,⟨(R u87 Z1609 87),Z5819,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2317 109),Z6723,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z179,Z3242,Z7554,Z179⟩,⟨Z1001,Z4455,Z1001,Z1001⟩,⟨Z1873,Z6110,Z1873,Z1873⟩,⟨(R u113 Z2517 113),(R Z6838 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3491,Z335,Z335⟩,⟨(R u87 Z1188 87),(R (R Z4913 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2028,(R (R Z6290 u16 16) u64 64),Z2028,Z2028⟩,⟨Z2677,Z7024,Z2677,Z2677⟩⟩,⟨⟨(R Z485 u14 14),Z3721,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1343,(R (R Z5147 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2196,Z6472,Z2196,Z2196⟩,⟨Z2844,Z7233,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 (R u92 Z3082 92) 124),(R (R Z7396 u16 16) u64 64),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4120,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5980,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2357 109),Z6752,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z201 1),(R u126 Z3304 126),(R Z7642 u64 64),(R u1 Z201 1)⟩,⟨Z1031,Z4636,Z1031,Z1031⟩,⟨Z1890,Z6158,Z1890,Z1890⟩,⟨(R u113 Z2549 113),(R Z6880 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z363,Z3545,Z363,Z363⟩,⟨Z1220,(R (R Z5067 u14 14) u78 78),Z1220,Z1220⟩,⟨Z2058,Z6338,Z2058,Z2058⟩,⟨(R Z2755 u62 62),(R Z7066 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u43 Z531 43),Z3773,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1390 92),(R (R Z5178 u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2224 43),Z6518,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2871,(R Z7294 u16 16),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3121 45),Z7431,(R u1 Z91 1)⟩,⟨Z920,(R (R Z4160 u14 14) u78 78),Z920,Z920⟩,⟨Z1775,Z6024,Z1775,Z1775⟩,⟨(R Z2457 u16 16),(R (R Z6778 u16 16) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z270 u22 22),Z3353,(R Z7681 u64 64),(R Z270 u22 22)⟩,⟨(R u87 Z1082 87),(R (R Z4762 u14 14) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1964,Z6208,Z1964,Z1964⟩,⟨(R u49 Z2591 49),(R Z6921 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z388,Z3602,Z388,Z388⟩,⟨Z1258,(R (R (R Z5090 u14 14) u22 22) u78 78),Z1258,Z1258⟩,⟨Z2080,Z6386,Z2080,Z2080⟩,⟨(R u126 Z2777 126),Z7126,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3828,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1453 92),Z5267,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u107 Z2241 107),Z6630,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2889,(R Z7314 u16 16),Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z2976 124),(R Z7341 u16 16),(R u1 Z9 1)⟩,⟨(R u109 Z664 109),Z3898,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62),Z5604,(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62),(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62)⟩,⟨(R u45 Z2300 45),(R Z6688 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z162,(R u126 (R Z3208 u94 94) 126),(R Z7485 u64 64),Z162⟩,⟨(R u87 Z969 87),Z4252,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,Z6076,Z1850,Z1850⟩,⟨(R u49 Z2505 49),Z6812,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z318,Z3433,(R Z7829 u64 64),Z318⟩,⟨(R u87 Z1176 87),Z4878,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1993,(R Z6264 u16 16),Z1993,Z1993⟩,⟨(R u124 Z2662 124),Z6975,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z411 1),Z3672,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1314 30),(R (R Z5130 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2100,Z6438,Z2100,Z2100⟩,⟨(R u87 Z2823 87),(R Z7183 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u43 Z3018 43),(R (R Z7382 u16 16) u64 64),(R u65 Z30 65)⟩,⟨Z775,Z4048,Z775,Z775⟩,⟨(R u87 Z1613 87),Z5954,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2322 109),(R Z6730 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3260,(R Z7587 u64 64),Z185⟩,⟨(R u92 Z1017 92),Z4512,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1877,Z6118,Z1877,Z1877⟩,⟨(R u113 Z2521 113),Z6863,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3498,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1192 87),(R (R Z4917 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2046,Z6298,Z2046,Z2046⟩,⟨(R u49 Z2694 49),(R Z7037 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z500,Z3741,Z500,Z500⟩,⟨Z1353,(R (R Z5160 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2202,Z6480,Z2202,Z2202⟩,⟨Z2852,(R Z7247 u64 64),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3089 124),Z7403,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4128 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,Z5998,Z1742,Z1742⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6764 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3319,Z7668,(R u65 Z221 65)⟩,⟨Z1038,Z4708,Z1038,Z1038⟩,⟨(R u109 Z1925 109),(R Z6168 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2553 113),Z6887,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z372,Z3553,Z372,Z372⟩,⟨(R u87 Z1230 87),(R (R (R Z5073 u14 14) u22 22) u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2062,Z6350,Z2062,Z2062⟩,⟨(R (R Z2760 u22 22) u62 62),Z7075,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u107 Z548 107),Z3800,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1394 92),(R (R Z5186 u14 14) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2228 107),(R Z6532 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2875,(R Z7300 u16 16),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 (R u109 Z3141 109) 126),Z7442,(R u65 Z116 65)⟩,⟨Z926,(R (R Z4170 u14 14) u78 78),Z926,Z926⟩,⟨Z1780,Z6034,Z1780,Z1780⟩,⟨Z2475,Z6782,Z2475,Z2475⟩⟩,⟨⟨Z276,Z3373,(R Z7686 u64 64),Z276⟩,⟨Z1124,Z4773,Z1124,Z1124⟩,⟨Z1972,Z6218,Z1972,Z1972⟩,⟨(R u113 Z2605 113),(R Z6928 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z392,Z3618,Z392,Z392⟩,⟨Z1281,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1281,Z1281⟩,⟨Z2084,Z6394,Z2084,Z2084⟩,⟨Z2783,Z7155,Z2783,Z2783⟩⟩,⟨⟨(R u92 Z597 92),Z3842,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R (R u92 Z1460 92) u96 96),Z5348,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u43 Z2246 43),Z6642,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2893,(R Z7318 u16 16),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u124 Z2983 124) 126),(R Z7348 u16 16),(R u1 Z18 1)⟩,⟨(R Z747 u16 16),(R (R Z3979 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u32 Z1576 32),Z5692,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u45 Z2309 45),Z6696,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z166,(R Z3232 u64 64),Z7506,Z166⟩,⟨Z986,Z4280,Z986,Z986⟩,⟨Z1859,Z6094,Z1859,Z1859⟩,⟨(R u113 Z2509 113),Z6822,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3439,Z7837,(R Z325 u23 23)⟩,⟨(R u87 Z1180 87),Z4894,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,(R Z6272 u16 16),Z2006,Z2006⟩,⟨Z2667,Z6980,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z440 65),Z3683,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1325 30),(R (R Z5134 u14 14) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6446 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,Z7191,Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z35,(R u124 (R u107 Z3035 107) 124),(R Z7386 u16 16),Z35⟩,⟨Z812,Z4060,Z812,Z812⟩,⟨Z1617,Z5964,Z1617,Z1617⟩,⟨(R u109 Z2326 109),Z6736,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,(R u126 (R u124 Z3291 124) 126),Z7619,Z189⟩,⟨Z1022,Z4540,Z1022,Z1022⟩,⟨Z1882,Z6128,Z1882,Z1882⟩,⟨(R u49 Z2525 49),Z6870,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3505,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1196 87),(R (R Z5057 u14 14) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,Z6306,Z2050,Z2050⟩,⟨(R u113 Z2714 113),(R Z7055 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3760,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1381 u28 28),(R (R Z5166 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,(R Z6490 u64 64),Z2206,Z2206⟩,⟨(R Z2861 u64 64),(R Z7282 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 (R u92 Z3093 92) 124),(R Z7410 u64 64),(R u65 Z67 65)⟩,⟨Z883,(R (R Z4140 u14 14) u78 78),Z883,Z883⟩,⟨Z1755,Z6006,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6768 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3324,Z7673,(R u65 Z231 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4752 u14 14) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1939,Z6178,Z1939,Z1939⟩,⟨(R u113 Z2557 113),Z6895,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z380,Z3560,Z380,Z380⟩,⟨(R u87 Z1237 87),(R (R Z5079 u14 14) u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2066,Z6358,Z2066,Z2066⟩,⟨(R u126 Z2769 126),Z7088,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u107 Z557 107),Z3814,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1401,Z5207,Z1401,Z1401⟩,⟨(R u107 Z2233 107),Z6612,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2880,(R Z7304 u16 16),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z3150 109),(R Z7467 u64 64),(R u65 Z126 65)⟩,⟨Z931,(R (R Z4186 u14 14) u78 78),Z931,Z931⟩,⟨(R u43 Z1789 43),Z6044,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2483,Z6788,Z2483,Z2483⟩⟩,⟨⟨Z286,Z3380,(R Z7732 u64 64),Z286⟩,⟨Z1131,Z4792,Z1131,Z1131⟩,⟨Z1980,(R Z6230 u64 64),Z1980,Z1980⟩,⟨(R u113 Z2616 113),Z6932,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z396,Z3635,Z396,Z396⟩,⟨Z1290,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1290,Z1290⟩,⟨Z2088,Z6404,Z2088,Z2088⟩,⟨Z2804,(R Z7162 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u92 Z605 92),Z3854,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u30 Z1471 30),Z5392,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2269 107),Z6658,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2924 113),(R Z7324 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2987 124),(R Z7371 u16 16),(R u65 Z22 65)⟩,⟨Z752,(R Z3991 u22 22),Z752,Z752⟩,⟨Z1584,Z5789,Z1584,Z1584⟩,⟨(R u109 Z2313 109),Z6713,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z174,Z3237,(R Z7511 u64 64),Z174⟩,⟨Z993,(R Z4338 u22 22),Z993,Z993⟩,⟨Z1866,Z6104,Z1866,Z1866⟩,⟨(R u113 Z2513 113),Z6827,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z330,Z3465,(R Z7845 u64 64),Z330⟩,⟨(R u87 Z1184 87),(R (R Z4908 u14 14) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2018,(R Z6280 u16 16),Z2018,Z2018⟩,⟨(R u124 Z2671 124),Z7014,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨(R u92 Z1336 92),(R (R Z5141 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2175,Z6462,Z2175,Z2175⟩,⟨Z2834,(R Z7201 u64 64),Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3044 107),(R Z7390 u16 16),(R u1 Z39 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z4088,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),Z5972,(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,⟨(R u45 Z2330 45),Z6745,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z193,(R u124 Z3296 124),(R Z7631 u64 64),Z193⟩,⟨(R u92 Z1026 92),Z4600,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1886,Z6148,Z1886,Z1886⟩,⟨(R u49 Z2529 49),Z6875,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z356,Z3521,Z356,Z356⟩,⟨(R u87 Z1200 87),(R (R Z5062 u14 14) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2054,Z6326,Z2054,Z2054⟩,⟨(R u113 Z2725 113),(R Z7061 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3764,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1385 u28 28),(R (R Z5172 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2217 43),Z6506,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2867,(R Z7289 u64 64),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 (R u92 Z3098 92) 124),Z7427,(R u65 Z71 65)⟩,⟨(R Z905 u22 22),(R (R Z4148 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1770,Z6012,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6774 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3333,(R Z7677 u64 64),(R u65 Z239 65)⟩,⟨(R u87 Z1071 87),(R (R Z4757 u14 14) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1956,Z6188,Z1956,Z1956⟩,⟨(R u49 Z2576 49),(R Z6917 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z384,Z3579,Z384,Z384⟩,⟨Z1246,(R (R Z5083 u14 14) u78 78),Z1246,Z1246⟩,⟨Z2076,Z6376,Z2076,Z2076⟩,⟨Z2773,Z7112,Z2773,Z2773⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3820,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5221 u22 22),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2237 107),Z6620,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2884,(R Z7308 u16 16),Z2884,Z2884⟩⟩⟩,⟨⟨⟨Z139,(R u126 Z3189 126),Z7474,Z139⟩,⟨Z936,Z4204,Z936,Z936⟩,⟨(R u107 Z1818 107),Z6052,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),Z6793,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3392,Z7805,(R Z295 u78 78)⟩,⟨Z1140,(R Z4805 u22 22),Z1140,Z1140⟩,⟨Z1985,(R Z6240 u16 16),Z1985,Z1985⟩,⟨Z2641,Z6941,Z2641,Z2641⟩⟩,⟨⟨Z400,Z3651,Z400,Z400⟩,⟨Z1301,(R (R Z5119 u14 14) u78 78),Z1301,Z1301⟩,⟨Z2092,Z6422,Z2092,Z2092⟩,⟨Z2815,(R Z7169 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,⟨Z1509,(R Z5442 u22 22),Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R Z6672 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2942,(R (R Z7331 u16 16) u64 64),Z2942,Z2942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2972 u60 60) u62 62),(R Z7338 u16 16),(R u1 Z5 1)⟩,⟨(R u109 Z659 109),Z3884,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1516 u94 94),(R Z5484 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6682,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z159,(R u126 Z3205 126),Z7481,Z159⟩,⟨(R Z962 u23 23),Z4224,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1833,Z6070,Z1833,Z1833⟩,⟨(R u49 Z2496 49),Z6802,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3417,Z7820,Z300⟩,⟨(R Z1146 u94 94),Z4848,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1990,(R Z6250 u16 16),Z1990,Z1990⟩,⟨(R Z2653 u60 60),(R Z6958 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z405,Z3658,Z405,Z405⟩,⟨Z1307,(R (R Z5126 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2097,Z6432,Z2097,Z2097⟩,⟨(R u87 Z2820 87),(R Z7180 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2999,(R (R Z7376 u16 16) u64 64),(R u65 Z27 65)⟩,⟨Z772,Z4020,Z772,Z772⟩,⟨Z1610,Z5828,Z1610,Z1610⟩,⟨(R u109 Z2319 109),Z6724,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z180,Z3244,(R Z7556 u64 64),Z180⟩,⟨Z1002,Z4468,Z1002,Z1002⟩,⟨Z1874,Z6112,Z1874,Z1874⟩,⟨(R u113 Z2518 113),Z6857,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3493,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1189 87),(R (R Z4914 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R (R Z6292 u16 16) u64 64),Z2032,Z2032⟩,⟨Z2681,(R Z7026 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z488,Z3722,Z488,Z488⟩,⟨(R u92 Z1347 92),(R (R Z5157 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2197,Z6474,Z2197,Z2197⟩,⟨Z2846,(R Z7237 u64 64),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3083 124),(R (R Z7397 u16 16) u64 64),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4122 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5982,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6758,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u1 Z206 1),(R u124 Z3307 124),Z7661,(R u1 Z206 1)⟩,⟨(R u92 Z1032 92),Z4648,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u45 Z1892 45),Z6160,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2550 113),(R Z6882 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,Z3546,Z365,Z365⟩,⟨(R u32 Z1221 32),(R (R Z5068 u14 14) u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2059,Z6340,Z2059,Z2059⟩,⟨(R (R Z2756 u22 22) u62 62),(R (R Z7067 u16 16) u64 64),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u107 Z542 107),Z3774,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1391 92),(R (R Z5179 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2225 43),Z6522,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R Z7295 u16 16),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 (R u109 Z3134 109) 126),Z7432,(R u1 Z100 1)⟩,⟨Z921,(R (R Z4164 u14 14) u78 78),Z921,Z921⟩,⟨Z1776,(R Z6026 u64 64),Z1776,Z1776⟩,⟨(R (R Z2458 u16 16) u64 64),Z6779,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3355,Z7682,(R (R Z271 u14 14) u22 22)⟩,⟨(R u87 Z1083 87),(R (R Z4763 u14 14) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1965,Z6210,Z1965,Z1965⟩,⟨(R u113 Z2602 113),(R Z6924 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z389,Z3613,Z389,Z389⟩,⟨Z1275,(R (R (R Z5091 u14 14) u22 22) u78 78),Z1275,Z1275⟩,⟨Z2081,Z6388,Z2081,Z2081⟩,⟨(R u126 Z2778 126),Z7146,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z592,Z3829,Z592,Z592⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5297,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨Z2242,Z6634,Z2242,Z2242⟩,⟨Z2890,(R Z7315 u16 16),Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z2978 126),(R (R Z7342 u16 16) u64 64),(R u1 Z11 1)⟩,⟨(R Z665 u78 78),Z3906,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,Z5621,Z1572,Z1572⟩,⟨(R u45 Z2301 45),Z6690,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z163,(R u126 (R Z3209 u94 94) 126),(R Z7487 u64 64),Z163⟩,⟨(R u87 Z979 87),Z4264,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,Z6084,Z1853,Z1853⟩,⟨(R u113 Z2506 113),Z6813,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3434,Z7833,(R Z321 u23 23)⟩,⟨(R u87 Z1177 87),Z4879,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1994,(R Z6266 u16 16),Z1994,Z1994⟩,⟨(R u124 Z2663 124),Z6976,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3675,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1316,(R (R Z5131 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2101,Z6440,Z2101,Z2101⟩,⟨Z2827,(R Z7186 u16 16),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 (R u107 Z3028 107) 124),(R Z7383 u16 16),(R u65 Z31 65)⟩,⟨Z776,(R (R Z4050 u14 14) u78 78),Z776,Z776⟩,⟨Z1614,Z5956,Z1614,Z1614⟩,⟨(R u109 Z2323 109),(R Z6732 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3261,(R Z7611 u64 64),Z186⟩,⟨Z1019,Z4520,Z1019,Z1019⟩,⟨Z1878,Z6120,Z1878,Z1878⟩,⟨Z2522,Z6867,Z2522,Z2522⟩⟩,⟨⟨(R u87 Z343 87),Z3500,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1193 87),(R (R Z4920 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,Z6300,Z2047,Z2047⟩,⟨(R u113 Z2708 113),Z7047,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,⟨(R Z1358 u94 94),(R (R Z5161 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2203,Z6484,Z2203,Z2203⟩,⟨Z2853,(R Z7271 u64 64),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3090 124),Z7405,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1743,Z6000,Z1743,Z1743⟩,⟨Z2382,(R Z6765 u16 16),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z225 65),Z3320,Z7669,(R u65 Z225 65)⟩,⟨Z1042,Z4720,Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R Z6170 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2554 113),Z6888,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3555,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1231 87),(R (R Z5075 u14 14) u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2063,Z6352,Z2063,Z2063⟩,⟨(R u126 Z2762 126),Z7076,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u107 Z551 107),Z3810,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1395 92),(R (R Z5189 u14 14) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2229 107),Z6604,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2877,(R Z7301 u16 16),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3143 109),(R Z7443 u64 64),(R u65 Z117 65)⟩,⟨Z927,(R (R Z4172 u14 14) u78 78),Z927,Z927⟩,⟨Z1781,Z6036,Z1781,Z1781⟩,⟨Z2476,Z6785,Z2476,Z2476⟩⟩,⟨⟨Z277,Z3375,Z7710,Z277⟩,⟨Z1125,Z4783,Z1125,Z1125⟩,⟨Z1975,Z6220,Z1975,Z1975⟩,⟨(R u113 Z2612 113),(R Z6929 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z393,Z3619,Z393,Z393⟩,⟨Z1284,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1284,Z1284⟩,⟨Z2085,(R Z6398 u64 64),Z2085,Z2085⟩,⟨Z2787,(R Z7157 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u92 Z599 92),Z3845,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1466,Z5352,Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z6648,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2898 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R u124 Z2984 124) 126),(R Z7350 u16 16),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),(R (R Z3980 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u32 Z1578 32),Z5733,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 Z2310 45),(R Z6698 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z167,(R Z3234 u64 64),Z7507,Z167⟩,⟨Z989,Z4284,Z989,Z989⟩,⟨Z1862,Z6096,Z1862,Z1862⟩,⟨(R u113 Z2510 113),Z6823,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3460,(R Z7839 u64 64),(R Z326 u23 23)⟩,⟨(R u87 Z1181 87),(R (R Z4904 u14 14) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2012,(R Z6274 u16 16),Z2012,Z2012⟩,⟨(R u124 Z2668 124),(R Z6981 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3684,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1326 30),(R (R Z5137 u14 14) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2831 87),Z7194,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3037 107),(R (R Z7387 u16 16) u64 64),(R u1 Z36 1)⟩,⟨Z821,(R Z4064 u22 22),Z821,Z821⟩,⟨(R u87 Z1618 87),(R Z5966 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),Z6740,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z190,(R u126 Z3292 126),Z7620,Z190⟩,⟨(R u92 Z1023 92),Z4552,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1883,Z6138,Z1883,Z1883⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z348,Z3506,Z348,Z348⟩,⟨(R u87 Z1197 87),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2051,Z6318,Z2051,Z2051⟩,⟨(R u113 Z2718 113),(R Z7056 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3761,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1382 u28 28),(R (R Z5167 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2212 43),(R Z6492 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),Z7285,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 (R u92 Z3094 92) 124),Z7418,(R u65 Z68 65)⟩,⟨Z898,(R (R Z4142 u14 14) u78 78),Z898,Z898⟩,⟨Z1756,Z6007,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6771 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3325,Z7674,(R u65 Z232 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z4753 u14 14) u22 22) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1943,Z6182,Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z6898,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z381,Z3572,Z381,Z381⟩,⟨Z1239,(R (R Z5080 u14 14) u78 78),Z1239,Z1239⟩,⟨Z2067,Z6370,Z2067,Z2067⟩,⟨Z2770,Z7101,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z558 107),Z3816,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,(R Z5209 u22 22),Z1412,Z1412⟩,⟨(R u107 Z2234 107),Z6614,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2881,(R Z7305 u16 16),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 Z3151 109),Z7468,(R u65 Z127 65)⟩,⟨Z932,(R (R Z4188 u14 14) u78 78),Z932,Z932⟩,⟨(R u43 Z1802 43),Z6046,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2484,Z6790,Z2484,Z2484⟩⟩,⟨⟨Z289,Z3382,(R Z7802 u64 64),Z289⟩,⟨Z1133,Z4794,Z1133,Z1133⟩,⟨Z1981,(R Z6234 u16 16),Z1981,Z1981⟩,⟨(R u113 Z2617 113),Z6934,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z397,Z3637,Z397,Z397⟩,⟨Z1292,(R (R Z5115 u14 14) u78 78),Z1292,Z1292⟩,⟨Z2089,Z6406,Z2089,Z2089⟩,⟨(R Z2809 u23 23),Z7164,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u92 Z607 92),Z3861,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u30 Z1475 30),Z5398,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2270 107),Z6660,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2928 113),(R Z7326 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z2988 124),(R Z7372 u16 16),(R u65 Z23 65)⟩,⟨Z753,Z4000,Z753,Z753⟩,⟨Z1585,Z5791,Z1585,Z1585⟩,⟨(R u109 Z2314 109),(R Z6715 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z176,Z3238,Z7541,Z176⟩,⟨Z995,(R Z4340 u22 22),Z995,Z995⟩,⟨Z1867,(R Z6105 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2514 113),(R Z6828 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3467,(R Z7847 u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1185 87),(R (R Z4909 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2020,(R Z6282 u16 16),Z2020,Z2020⟩,⟨(R u124 Z2672 124),(R Z7015 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z475,Z3712,Z475,Z475⟩,⟨(R u92 Z1337 92),(R (R Z5142 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2176,Z6464,Z2176,Z2176⟩,⟨Z2840,(R Z7214 u64 64),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3045 107),(R (R Z7391 u16 16) u64 64),(R u1 Z40 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z4092,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1678,Z5974,Z1678,Z1678⟩,⟨(R u45 Z2331 45),Z6746,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3298,Z7637,Z194⟩,⟨Z1027,Z4620,Z1027,Z1027⟩,⟨Z1887,Z6150,Z1887,Z1887⟩,⟨(R u49 Z2530 49),Z6876,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,Z3522,Z357,Z357⟩,⟨Z1201,(R (R Z5064 u14 14) u78 78),Z1201,Z1201⟩,⟨Z2055,Z6330,Z2055,Z2055⟩,⟨(R u113 Z2726 113),(R Z7062 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z3765,Z512,Z512⟩,⟨(R u92 Z1387 92),(R (R Z5173 u14 14) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2221 43),Z6508,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2868,(R Z7291 u64 64),Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3099 124),Z7428,Z87⟩,⟨(R Z906 u22 22),(R (R Z4154 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1771,Z6016,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z244,Z3339,Z7678,Z244⟩,⟨(R u87 Z1072 87),(R (R Z4759 u14 14) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1959,Z6190,Z1959,Z1959⟩,⟨(R u49 Z2579 49),(R Z6918 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z385,Z3598,Z385,Z385⟩,⟨(R Z1253 u96 96),(R (R Z5084 u14 14) u78 78),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2077,Z6380,Z2077,Z2077⟩,⟨(R u126 Z2774 126),Z7113,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z587 u16 16),Z3823,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1447 92),Z5247,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2238 107),Z6624,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2885,(R Z7309 u16 16),Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z141,(R u126 Z3195 126),Z7475,Z141⟩,⟨(R Z957 u23 23),Z4206,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1819 107),Z6054,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2491 49),Z6794,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z296,Z3395,(R Z7811 u64 64),Z296⟩,⟨(R Z1142 u94 94),(R Z4809 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1986,(R Z6242 u16 16),Z1986,Z1986⟩,⟨Z2647,Z6942,Z2647,Z2647⟩⟩,⟨⟨Z401,Z3652,Z401,Z401⟩,⟨Z1302,(R (R Z5120 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2093,Z6424,Z2093,Z2093⟩,⟨Z2816,(R Z7173 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1510,(R Z5456 u22 22),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6674,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2946,(R Z7332 u16 16),Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 (R u124 Z2973 124) 126),(R Z7339 u16 16),(R u1 Z7 1)⟩,⟨(R u109 Z660 109),Z3885,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1517 u94 94),(R Z5487 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2298 45),Z6684,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z160,(R u126 (R Z3206 u94 94) 126),(R Z7482 u64 64),Z160⟩,⟨(R u87 Z967 87),Z4232,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1837,Z6072,Z1837,Z1837⟩,⟨(R u49 Z2499 49),Z6803,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z309,Z3418,(R Z7822 u64 64),Z309⟩,⟨(R Z1147 u94 94),Z4858,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1991,(R Z6252 u16 16),Z1991,Z1991⟩,⟨(R Z2654 u60 60),Z6965,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z406,Z3660,Z406,Z406⟩,⟨(R u30 Z1312 30),(R (R Z5127 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2098,Z6434,Z2098,Z2098⟩,⟨Z2821,(R Z7181 u16 16),Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u43 Z3011 43),(R Z7377 u16 16),(R u65 Z28 65)⟩,⟨Z773,Z4032,Z773,Z773⟩,⟨Z1611,Z5838,Z1611,Z1611⟩,⟨(R u109 Z2320 109),Z6725,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z182,Z3246,Z7558,Z182⟩,⟨Z1005,Z4480,Z1005,Z1005⟩,⟨Z1875,Z6114,Z1875,Z1875⟩,⟨(R u113 Z2519 113),Z6858,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3495,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1190 87),(R (R Z4915 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,Z6294,Z2043,Z2043⟩,⟨(R u49 Z2682 49),Z7031,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,Z3733,Z489,Z489⟩,⟨(R u92 Z1348 92),(R (R Z5158 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2199,Z6476,Z2199,Z2199⟩,⟨Z2847,Z7240,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R u92 Z3085 92) 124),Z7398,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4124 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5984,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2360 109),Z6759,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3317,(R Z7666 u64 64),(R u1 Z211 1)⟩,⟨(R u92 Z1033 92),Z4680,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 Z1918 109),Z6164,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2551 113),(R Z6885 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3547,Z366,Z366⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5069 u14 14) u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2060,(R Z6346 u64 64),Z2060,Z2060⟩,⟨(R Z2757 u22 22),Z7068,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u107 Z545 107),Z3793,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1392 92),(R (R Z5182 u14 14) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2226 107),Z6524,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,(R Z7296 u16 16),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 (R u109 Z3137 109) 126),(R Z7433 u64 64),(R u1 Z104 1)⟩,⟨Z922,(R (R Z4166 u14 14) u78 78),Z922,Z922⟩,⟨Z1778,(R Z6028 u64 64),Z1778,Z1778⟩,⟨(R (R Z2459 u16 16) u64 64),Z6780,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3357,Z7683,(R (R Z272 u14 14) u22 22)⟩,⟨Z1093,(R (R Z4764 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1967,Z6214,Z1967,Z1967⟩,⟨(R u113 Z2603 113),(R Z6926 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z390,Z3614,Z390,Z390⟩,⟨Z1276,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1276,Z1276⟩,⟨Z2082,Z6390,Z2082,Z2082⟩,⟨Z2779,(R Z7151 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z593,Z3830,Z593,Z593⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5298,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u43 Z2243 43),Z6638,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2891,(R Z7316 u16 16),Z2891,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z2979 126),(R Z7345 u16 16),(R u1 Z12 1)⟩,⟨Z724,Z3910,Z724,Z724⟩,⟨(R u32 Z1573 32),Z5656,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2307 45),Z6692,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z164,(R u126 (R Z3210 u94 94) 126),(R Z7488 u64 64),Z164⟩,⟨(R u87 Z980 87),Z4270,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1856,Z6090,Z1856,Z1856⟩,⟨(R u113 Z2507 113),Z6818,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3436,Z7834,(R Z323 u23 23)⟩,⟨(R u87 Z1178 87),Z4884,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1995,(R Z6268 u16 16),Z1995,Z1995⟩,⟨Z2664,Z6978,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z3680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R (R Z5132 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6442,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2828 87),(R (R Z7187 u16 16) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 (R u107 Z3031 107) 124),(R Z7384 u16 16),(R u65 Z32 65)⟩,⟨Z808,(R (R Z4052 u14 14) u78 78),Z808,Z808⟩,⟨(R u87 Z1615 87),Z5960,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2324 109),Z6733,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z187,Z3262,(R Z7617 u64 64),Z187⟩,⟨(R u92 Z1020 92),Z4524,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1879,Z6124,Z1879,Z1879⟩,⟨(R u49 Z2523 49),(R Z6868 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z344,Z3501,Z344,Z344⟩,⟨(R u87 Z1194 87),(R Z4954 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,Z6302,Z2048,Z2048⟩,⟨(R u113 Z2712 113),Z7051,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z505,Z3758,Z505,Z505⟩,⟨Z1360,(R (R Z5164 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2204,Z6486,Z2204,Z2204⟩,⟨Z2856,(R Z7277 u64 64),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R u92 Z3091 92) 124),Z7406,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1745,Z6002,Z1745,Z1745⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3321,Z7671,(R u65 Z226 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4733 u14 14) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),(R Z6172 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2555 113),Z6889,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3557,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1233 87),(R (R Z5076 u14 14) u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2064,Z6354,Z2064,Z2064⟩,⟨Z2764,Z7079,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z554 107),Z3811,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,Z5196,Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z6608,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2878,(R Z7302 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3145 109),Z7463,(R u65 Z118 65)⟩,⟨Z929,(R (R Z4174 u14 14) u78 78),Z929,Z929⟩,⟨Z1782,(R Z6038 u16 16),Z1782,Z1782⟩,⟨Z2481,Z6786,Z2481,Z2481⟩⟩,⟨⟨Z283,Z3376,(R Z7711 u64 64),Z283⟩,⟨Z1127,Z4788,Z1127,Z1127⟩,⟨Z1976,Z6222,Z1976,Z1976⟩,⟨(R u113 Z2613 113),(R Z6930 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z394,Z3620,Z394,Z394⟩,⟨Z1286,(R (R (R Z5097 u14 14) u22 22) u78 78),Z1286,Z1286⟩,⟨Z2086,(R Z6400 u64 64),Z2086,Z2086⟩,⟨Z2795,Z7160,Z2795,Z2795⟩⟩,⟨⟨Z602,Z3847,Z602,Z602⟩,⟨(R u30 Z1467 30),Z5366,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2249 43),(R Z6650 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),(R Z7320 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R u124 Z2985 124) 126),(R Z7351 u16 16),(R u65 Z20 65)⟩,⟨(R Z749 u16 16),Z3984,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u32 Z1579 32),Z5737,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 Z2311 45),Z6702,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z172,(R Z3235 u64 64),Z7508,Z172⟩,⟨Z990,Z4312,Z990,Z990⟩,⟨Z1863,(R Z6100 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2511 113),Z6824,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z3463,(R Z7842 u64 64),Z328⟩,⟨(R u87 Z1182 87),(R (R Z4905 u14 14) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2015,(R Z6276 u16 16),Z2015,Z2015⟩,⟨(R u124 Z2669 124),Z6990,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1327,(R (R Z5139 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6450,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2832 87),Z7197,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3041 107),(R Z7388 u16 16),(R u1 Z37 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4072,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1621 u96 96),(R Z5968 u16 16),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2328 109),Z6741,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z191,(R u126 Z3293 126),(R Z7622 u64 64),Z191⟩,⟨(R u92 Z1024 92),Z4592,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1884,Z6140,Z1884,Z1884⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,Z3517,Z353,Z353⟩,⟨(R u87 Z1198 87),(R (R Z5060 u14 14) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2052,Z6320,Z2052,Z2052⟩,⟨(R u113 Z2719 113),(R Z7057 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z509,Z3762,Z509,Z509⟩,⟨(R Z1383 u28 28),(R (R Z5168 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2213 43),Z6502,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R Z7286 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 (R u92 Z3096 92) 124),(R Z7422 u64 64),(R u65 Z69 65)⟩,⟨Z899,(R (R Z4144 u14 14) u78 78),Z899,Z899⟩,⟨Z1768,Z6008,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6772 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3326,Z7675,(R u65 Z233 65)⟩,⟨(R Z1068 u23 23),(R (R Z4755 u14 14) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1950,Z6184,Z1950,Z1950⟩,⟨Z2574,(R Z6900 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z382,Z3575,Z382,Z382⟩,⟨Z1240,(R (R Z5081 u14 14) u78 78),Z1240,Z1240⟩,⟨Z2068,Z6372,Z2068,Z2068⟩,⟨(R u126 Z2771 126),Z7110,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z559,Z3817,Z559,Z559⟩,⟨(R u92 Z1441 92),(R Z5211 u22 22),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2235 107),Z6616,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2882,(R (R Z7306 u16 16) u64 64),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 Z3185 126),Z7471,(R u65 Z128 65)⟩,⟨Z933,Z4192,Z933,Z933⟩,⟨Z1807,Z6048,Z1807,Z1807⟩,⟨Z2485,Z6791,Z2485,Z2485⟩⟩,⟨⟨Z292,Z3385,Z7803,Z292⟩,⟨Z1134,Z4795,Z1134,Z1134⟩,⟨Z1982,(R Z6236 u16 16),Z1982,Z1982⟩,⟨Z2626,Z6939,Z2626,Z2626⟩⟩,⟨⟨Z398,Z3639,Z398,Z398⟩,⟨Z1293,(R (R Z5116 u14 14) u78 78),Z1293,Z1293⟩,⟨Z2090,Z6418,Z2090,Z2090⟩,⟨(R Z2810 u23 23),(R Z7166 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u92 Z608 92),Z3866,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1503,(R Z5431 u22 22),Z1503,Z1503⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6664,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u113 Z2934 113),(R Z7327 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z2989 126),(R Z7373 u16 16),(R u65 Z24 65)⟩,⟨Z755,Z4004,Z755,Z755⟩,⟨Z1588,Z5797,Z1588,Z1588⟩,⟨(R u109 Z2315 109),Z6716,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z177,Z3239,Z7552,Z177⟩,⟨Z996,(R Z4355 u22 22),Z996,Z996⟩,⟨Z1869,(R Z6106 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2515 113),Z6833,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z333,Z3488,Z7849,Z333⟩,⟨(R u87 Z1186 87),(R (R Z4910 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2021,(R Z6284 u16 16),Z2021,Z2021⟩,⟨Z2673,Z7019,Z2673,Z2673⟩⟩,⟨⟨(R Z480 u14 14),Z3716,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1341,(R (R Z5143 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2177,Z6466,Z2177,Z2177⟩,⟨Z2841,(R Z7226 u64 64),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3079 124),(R Z7392 u16 16),(R u1 Z41 1)⟩,⟨(R Z828 u96 96),Z4100,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5976,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2334 45),(R Z6747 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R u124 Z3301 124) 126),Z7638,(R u1 Z195 1)⟩,⟨(R u92 Z1029 92),Z4624,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1888,Z6152,Z1888,Z1888⟩,⟨(R u49 Z2531 49),(R Z6877 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z359,Z3524,Z359,Z359⟩,⟨(R u32 Z1218 32),(R (R Z5065 u14 14) u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2056,Z6332,Z2056,Z2056⟩,⟨Z2731,(R Z7063 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z519 43),Z3767,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1388 92),(R (R Z5174 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2222 43),Z6510,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2869,(R Z7292 u64 64),Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z88,Z3105,Z7429,Z88⟩,⟨Z907,(R (R Z4156 u14 14) u78 78),Z907,Z907⟩,⟨Z1772,Z6020,Z1772,Z1772⟩,⟨Z2435,(R Z6776 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z247,Z3351,Z7679,Z247⟩,⟨Z1076,(R (R Z4760 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1961,Z6202,Z1961,Z1961⟩,⟨(R u49 Z2587 49),(R Z6919 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z386,Z3599,Z386,Z386⟩,⟨Z1254,(R (R Z5087 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2078,Z6382,Z2078,Z2078⟩,⟨(R u126 Z2775 126),(R Z7117 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3825,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1448 92) 124),Z5251,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u107 Z2239 107),(R Z6626 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2886,(R Z7312 u16 16),Z2886,Z2886⟩⟩⟩,⟨⟨⟨Z151,(R u126 Z3196 126),Z7476,Z151⟩,⟨(R Z958 u23 23),Z4208,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1827 107),Z6056,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2492 49),Z6798,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3399,(R Z7814 u64 64),(R Z297 u78 78)⟩,⟨(R Z1143 u94 94),(R Z4812 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1987,(R Z6244 u16 16),Z1987,Z1987⟩,⟨(R Z2650 u60 60),Z6943,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z402,Z3653,Z402,Z402⟩,⟨Z1304,(R (R Z5121 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2094,Z6426,Z2094,Z2094⟩,⟨(R u87 Z2817 87),(R Z7174 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z631 45),Z3881,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1513 u94 94),(R Z5463 u22 22),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2275 107),Z6676,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7335 u16 16),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36654 ok36654)
