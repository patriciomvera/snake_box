import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s19883 : Store4 := (N (N (N (N (N (L 3589 33325903896 3589 3589) (L 23800925833 8314800625960972 23800925833 23800925833) (lf 8600134121530564) (lf 128635)) (N (L 37558923 32256352296 37558923 37558923) (L 10700453749739536 12942926962724 10700453749739536 10700453749739536) (lf 114335) (lf 214297)) (N (L 23798817421 25818595386 23798817421 23798817421) (lf 50690747) (lf 33483510501) (lf 218459)) (N (L 38124660748 31197053032 38124660748 38124660748) (lf 15970887895176) (lf 15195230801) (lf 8737563386861584))) (N (N (L 9705989 7895888303269912 9705989 9705989) (L 87595 25274948622 87595 87595) (lf 111255) (lf 16809519725)) (N (L 23257750149 8882977021943848 23257750149 23257750149) (L 13217941246096 16243074062378 13217941246096 13217941246096) (lf 118501) (lf 199973)) (N (L 76309 33344778336 76309 76309) (lf 21861400081438) (lf 62772939) (lf 207209)) (N (L 7824008820894862 96339 7824008820894862 7824008820894862) (lf 22829382800452) (lf 32408707761) (lf 32250060816))) (N (N (L 10228231 30106239006 10228231 10228231) (L 14641550885 16789606033444 14641550885 14641550885) (lf 56994457) (lf 13449173914926142)) (N (L 10877042234502 114784 10877042234502 10877042234502) (L 91797 54622288 91797 91797) (lf 62247653) (lf 207153)) (N (L 6565383 8953897938382906 6565383 6565383) (lf 83919408) (lf 34020383405) (lf 199555)) (N (L 15418974875792 42012680 15418974875792 15418974875792) (lf 8389164117101710) (lf 16271067733) (lf 8953892301238288))) (N (N (L 9291426235945476 8879264827995166 9291426235945476 9291426235945476) (L 6626779844921484 31993184366 6626779844921484 6626779844921484) (lf 128723) (lf 200969)) (N (L 9573450028423176 33336389696 9573450028423176 9573450028423176) (lf 127641) (lf 61198023) (lf 220481)) (N (L 40185481 8954173621598272 40185481 40185481) (lf 30657317508) (lf 32409243343) (lf 6554757911556112)) (N (L 86569 11014211902476 86569 86569) (lf 63292113) (lf 33354359) (lf 23125317656)))) (N (N (N (L 69253 8457051554477080 69253 69253) (L 31317118601 12942920671244 31317118601 31317118601) (lf 8600133718083732) (lf 33355371)) (N (L 44899979 28498241576 44899979 44899979) (L 10703754299199504 16243072489508 10703754299199504 10703754299199504) (lf 47270116432) (lf 212253)) (N (L 28093784713 32261070906 28093784713 28093784713) (lf 66419387) (lf 65397481) (lf 213345)) (N (L 74459148 15348108648484 74459148 74459148) (lf 40523) (lf 6633282059200667696) (lf 25807585296))) (N (N (L 37032581 8882974874460184 37032581 37032581) (L 25144153739 11291507836948 25144153739 25144153739) (lf 102039) (lf 26130210416748)) (N (L 23123270282 25814925356 23123270282 23123270282) (L 16518490706064 14318930272304 16518490706064 16518490706064) (lf 124647) (lf 197927)) (N (L 22295061 33887942776 22295061 22295061) (lf 34276212383) (lf 8812479994762410) (lf 209263)) (N (L 30241275545 16797532743742 30241275545 30241275545) (lf 106063) (lf 16593399685296) (lf 6768200607888400))) (N (N (L 43848327 34132786206 43848327 43848327) (L 14642600461 43597862 14642600461 14642600461) (lf 127705) (lf 17557085600958)) (N (L 14177456166022 130174 14177456166022 14177456166022) (L 96933 62486638 96933 96933) (lf 64346853) (lf 208179)) (N (L 41759383 8880643780942912 41759383 41759383) (lf 50691761) (lf 16524545476780) (lf 213919)) (N (L 20079520532996 22047377416 20079520532996 20079520532996) (lf 21274129) (lf 66448115) (lf 21246262296))) (N (N (L 22720877189 8457464676646942 22720877189 22720877189) (L 8316454338906252 51462212 8316454338906252 8316454338906252) (lf 128667) (lf 197903)) (N (L 21647138445 32266313806 21647138445 21647138445) (lf 8471209515) (lf 64868007) (lf 216397)) (N (L 56963721 14521856968712 56963721 56963721) (lf 60661447) (lf 17487022118118) (lf 21244165136)) (N (L 6587436553 19095624716 6587436553 6587436553) (lf 16522794081424) (lf 66973427) (lf 77848)))) (N (N (N (L 75399 7261195211407384 75399 75399) (L 44386953 14318920835084 44386953 44386953) (lf 61011) (lf 66451179)) (N (L 7118946179815563 8738528680768552 7118946179815563 7118946179815563) (L 32392960681 12942927487014 32392960681 32392960681) (lf 15491736383648) (lf 220445)) (N (L 7329364009621640 27699223616 7329364009621640 7329364009621640) (lf 34007775917) (lf 28628555) (lf 220075)) (N (L 10069198377858062 58542116 10069198377858062 10069198377858062) (lf 21272133) (lf 32409246441) (lf 33323806736))) (N (N (L 39131781 6766965536346142 39131781 39131781) (L 31452124810 12942922768404 31452124810 31452124810) (lf 31765077) (lf 17419646130364)) (N (L 4165213707 34136456236 4165213707 4165213707) (L 41100538931 49373232 41100538931 41100538931) (lf 28627557) (lf 208167)) (N (L 28628560531 7472306008916026 28628560531 28628560531) (lf 17480567059614) (lf 16806894125) (lf 199029)) (N (L 30241272465 64077428 30241272465 30241272465) (lf 6020685853485732878) (lf 64874163) (lf 7894512839983120))) (N (N (L 43855495 28495620126 43855495 43855495) (L 31856089771 15966582919216 31856089771 31856089771) (lf 63003) (lf 197891)) (N (L 10876100109 32261070906 10876100109 10876100109) (lf 125605) (lf 64342693) (lf 203071)) (N (L 78361 8881056097806400 78361 78361) (lf 50690721) (lf 122479) (lf 221565)) (N (L 15691170269828 12942919622664 15691170269828 15691170269828) (lf 29663761) (lf 66450165) (lf 7469964983286808))) (N (N (L 44380809 8458839066191902 44380809 44380809) (L 6588486161 61948012 6588486161 6588486161) (lf 66435797) (lf 208143)) (N (L 23794622089 32271032416 23794622089 23794622089) (lf 25416259227) (lf 16267922985) (lf 221519)) (N (L 13835 15971274248200 13835 13835) (lf 61190853) (lf 17486886587598) (lf 8736601314180112)) (N (L 14105727525 25274947596 14105727525 14105727525) (lf 109267) (lf 25854794590312) (lf 32252157976)))) (N (N (N (L 5509637 8738938850148376 5509637 5509637) (L 61170345 25538100236 61170345 61170345) (lf 60951) (lf 66975419)) (N (L 8717 8457466018824232 8717 8717) (L 25950507665 49368102 25950507665 25950507665) (lf 54885) (lf 217375)) (N (L 7330465535301768 33873262656 7330465535301768 7330465535301768) (lf 8740697631) (lf 65919723) (lf 209251)) (N (L 25677344399 15972895346736 25677344399 25677344399) (lf 28615237) (lf 32409244337) (lf 25807585296))) (N (N (L 51718789 8948396622106654 51718789 51718789) (L 6588487205 12116681580580 6588487205 6588487205) (lf 31765017) (lf 17418838718652)) (N (L 21378702987 95290 21378702987 21378702987) (L 63796915 49374258 63796915 63796915) (lf 28625477) (lf 208171)) (N (L 55913093 8950049647657018 55913093 55913093) (lf 42966744112) (lf 32408721069) (lf 214393)) (N (L 15414813339792 19899885576 15414813339792 15414813339792) (lf 8389164252632262) (lf 16808995443) (lf 8950044010512400))) (N (N (L 4757210232804084740 34132786206 4757210232804084740 4757210232804084740) (L 23801973389 25550733374 23801973389 23801973389) (lf 128733) (lf 207763)) (N (L 6581131785 27699223616 6581131785 6581131785) (lf 98969) (lf 27577895) (lf 213313)) (N (L 19253271211016 8882980243169344 19253271211016 19253271211016) (lf 100933) (lf 12885191691914318) (lf 219519)) (N (L 60379303 49352712 60379303 60379303) (lf 54894225) (lf 66448101) (lf 8877339877325848))) (N (N (L 11279883 23129511976 11279883 11279883) (L 8737018385 22323153956 8737018385 8737018385) (lf 48671) (lf 212243)) (N (L 28097979023 33348972656 28097979023 28097979023) (lf 8809175004832922) (lf 33483510503) (lf 218453)) (N (L 41760395 15349983509524 41760395 41760395) (lf 61186697) (lf 15195757105) (lf 6766963657297936)) (N (L 44388005 42014732 44388005 44388005) (lf 15725791765) (lf 25854794059864) (lf 25004373016))))) (N (N (N (N (L 5637 33862776856 5637 5637) (L 31319216807 6204150601765900 31319216807 31319216807) (lf 7755433910044820) (lf 33356411)) (N (L 40704651 34135407656 40704651 40704651) (L 10703754299201576 8174890991509540 10703754299201576 10703754299201576) (lf 115297) (lf 218393)) (N (L 28093784717 27697650746 28093784717 28093784717) (lf 25953662637) (lf 63296229) (lf 221531)) (N (L 74462228 82003 74462228 74462228) (lf 15971964259464) (lf 15195230769) (lf 8948669620967440))) (N (N (L 18094597 8458838260885528 18094597 18094597) (L 20492646373419 23659569166 20492646373419 20492646373419) (lf 126675) (lf 26130210416748)) (N (L 11839114384516 8953895522463784 11839114384516 11839114384516) (L 16518490708136 16792829880362 16518490708136 16518490708136) (lf 120549) (lf 202021)) (N (L 6564371 33881651296 6564371 6564371) (lf 21869721580574) (lf 62772907) (lf 209257)) (N (L 7824008685366414 108220 7824008685366414 7824008685366414) (lf 22825623128076) (lf 32407659185) (lf 33323806736))) (N (N (L 10231303 32253730846 10231303 10231303) (L 14641550861 43073572 14641550861 14641550861) (lf 115417) (lf 13449173378055230)) (N (L 14175577117830 122992 14175577117830 14175577117830) (L 125619 60913768 125619 125619) (lf 64344805) (lf 197939)) (N (L 8138259 7473268886903872 8138259 8138259) (lf 50691773) (lf 34019330733) (lf 201607)) (N (L 20079520534565 5851894024521736 20079520534565 20079520534565) (lf 107089) (lf 13096848487663700) (lf 8954167179147280))) (N (N (L 22720877191 8949633572697118 22720877191 22720877191) (L 8316454742348964 32798490740 8316454742348964 8316454742348964) (lf 108187) (lf 201993)) (N (L 9575649051678728 33873262656 9575649051678728 9575649051678728) (lf 65372825) (lf 61197991) (lf 222127)) (N (L 21649238665 8883531878035534 21649238665 21649238665) (lf 106183) (lf 34288819919) (lf 6765864145661968)) (N (L 6587436581 7328126371634188 6587436581 6587436581) (lf 59089553) (lf 65400563) (lf 23125317656)))) (N (N (N (L 71301 8738526533284888 71301 71301) (L 46486181 8315625259687948 46486181 46486181) (lf 61017) (lf 33355323)) (N (L 53288587 30108860456 53288587 53288587) (L 5480322201191206928 49367076 5480322201191206928 5480322201191206928) (lf 30255981217) (lf 215325)) (N (L 28097979017 33334816826 28097979017 28097979017) (lf 34006726317) (lf 63296169) (lf 215393)) (N (L 81439 15349987703844 81439 81439) (lf 38411) (lf 12955629021863984) (lf 28491950096))) (N (N (L 39129733 8883524630278168 39129733 39129733) (L 31590275755 25274951700 31590275755 31590275755) (lf 126615) (lf 51035564140)) (N (L 23122482308 33868019756 23122482308 23122482308) (L 8457467242565776 15968197726256 8457467242565776 8457467242565776) (lf 124651) (lf 200999)) (N (L 22292997 34156379256 22292997 22292997) (lf 34275686047) (lf 121453) (lf 216433)) (N (L 25946308241 58555454 25946308241 25946308241) (lf 14919441935) (lf 16593398636720) (lf 8738525459543056))) (N (N (L 52236935 25005945886 52236935 52236935) (L 14641547789 25277579306 14641547789 14641547789) (lf 111257) (lf 17557083503806)) (N (L 74257 25818595386 74257 74257) (L 96917 64059508 96917 96917) (lf 62245573) (lf 210235)) (N (L 40185479 8951012525644864 40185479 40185479) (lf 50691745) (lf 17349582640300) (lf 215421)) (N (L 45437605 6203875186985992 45437605 45437605) (lf 15187877393) (lf 64349909) (lf 21246262296))) (N (N (L 38081157 8738939655454750 38081157 38081157) (L 8316454742345868 15970877886544 8316454742345868 8316454742345868) (lf 8811378329097370) (lf 200975)) (N (L 23794622093 30120394836 23794622093 23794622093) (lf 11056284949046298) (lf 60657319) (lf 218445)) (N (L 7610840062175368 15346490689544 7610840062175368 7610840062175368) (lf 61181637) (lf 16524813913294) (lf 21244165136)) (N (L 14105727527 12939162560524 14105727527 14105727527) (lf 43603) (lf 66973415) (lf 25004373016)))) (N (N (N (L 75403 7472301445513240 75403 75403) (L 61166245 16243066198028 61166245 61166245) (lf 42519) (lf 66451131)) (N (L 72205 8879266170172456 72205 72205) (L 25950509713 8174891259944998 25950509713 25950509713) (lf 15491736379552) (lf 210207)) (N (L 7330463521249416 28504533056 7330463521249416 7330463521249416) (lf 66419373) (lf 28628523) (lf 221537)) (N (L 25677872795 15348109172774 25677872795 25677872795) (lf 21272077) (lf 32409246417) (lf 33860679696))) (N (N (L 43326085 7470652983365662 43326085 43326085) (L 16105367230090 23661142036 16105367230090 16105367230090) (lf 23374361) (lf 17419646122172)) (N (L 10611335695 8738529217639468 10611335695 10611335695) (L 41100535314 26352846896 41100535314 41100535314) (lf 27576901) (lf 197931)) (N (L 55913107 8457468434743354 55913107 55913107) (lf 17480567059614) (lf 29678125) (lf 209269)) (N (L 30249665177 11013942417416 30249665177 30249665177) (lf 32132931215) (lf 65922739) (lf 8457462797598736))) (N (N (L 52252295 30106239006 52252295 52252295) (L 23264578189 46219312 23264578189 23264578189) (lf 12182189156897818) (lf 203659)) (N (L 6581132809 33334816826 6581132809 6581132809) (lf 125589) (lf 60132005) (lf 205119)) (N (L 19244814706696 8951424842508352 19244814706696 19244814706696) (lf 25953657505) (lf 17075330639) (lf 210303)) (N (L 85543 8174887233413128 85543 85543) (lf 15192072721) (lf 65399525) (lf 7892177451498520))) (N (N (L 5921439234722948 8742238190362654 5921439234722948 5921439234722948) (L 8737020433 64045172 8737020433 8737020433) (lf 49759) (lf 211217)) (N (L 28089589385 33344778336 28089589385 28089589385) (lf 25684698795) (lf 16270021161) (lf 211285)) (N (L 30235 15972884860936 30235 30235) (lf 61180553) (lf 123505) (lf 8877338803584016)) (N (L 14103628297 13078212148236 14103628297 14103628297) (lf 124627) (lf 25854794590296) (lf 33325903896)))) (N (N (N (L 9703941 8879676339552280 9703941 9703941) (L 31319216777 31712139276 31319216777 31319216777) (lf 111315) (lf 65922747)) (N (L 11805197 8950047231737896 11805197 11805197) (L 32397157033 12942928535594 32397157033 32397157033) (lf 54887) (lf 218399)) (N (L 13380115 34141699136 13380115 13380115) (lf 17062723131) (lf 62248651) (lf 199017)) (N (L 7821947101064334 58548272 7821947101064334 7821947101064334) (lf 21269005) (lf 32409232049) (lf 27686640656))) (N (N (L 51726981 80926 51726981 51726981) (L 6588487181 25276006436 6588487181 6588487181) (lf 59093717) (lf 130687)) (N (L 21378702983 98368 21378702983 21378702983) (L 32529540754 49903678 32529540754 32529540754) (lf 28625445) (lf 198961)) (N (L 14588969297028 8742241948459066 14588969297028 14588969297028) (lf 83919422) (lf 34019333805) (lf 215971)) (N (L 15418974878872 12116138418184 15418974878872 15418974878872) (lf 7825252091006094) (lf 16271074901) (lf 8952243033784336))) (N (N (L 9290325648739332 6768202486936606 9290325648739332 9290325648739332) (L 31856089765 26356039748 31856089765 31856089765) (lf 113307) (lf 209815)) (N (L 10876099081 28504533056 10876099081 10876099081) (lf 127681) (lf 29150759) (lf 215361)) (N (L 19253271209992 8953348987871296 19253271209992 19253271209992) (lf 60140229) (lf 34288819947) (lf 5569595485728784)) (N (L 30914203270 26342361096 30914203270 30914203270) (lf 32405562063) (lf 66448085) (lf 22588444696))) (N (N (L 11286027 86056 11286027 11286027) (L 15183667753 6204153822991396 15183667753 15183667753) (lf 115423) (lf 198933)) (N (L 21647137417 33887942776 21647137417 21647137417) (lf 8809175004828826) (lf 63296231) (lf 221525)) (N (L 49102491 58533908 49102491 49102491) (lf 61190793) (lf 15195755089) (lf 23123220496)) (N (L 22726658697 5992632050796556 22726658697 22726658697) (lf 11970669802988612) (lf 65400553) (lf 25809682456))))) (N (N (N (N (L 5639 34131213336 5639 5639) (L 44387977 12942115361804 44387977 44387977) (lf 8600134121530516) (lf 32831083)) (N (L 44898955 25008567336 44898955 44898955) (L 10703752284622864 8315628480913444 10703752284622864 10703752284622864) (lf 24202299617360) (lf 220441)) (N (L 28097979021 28502960186 28097979021 28097979021) (lf 34007775931) (lf 32407669417) (lf 207763)) (N (L 74462220 114336 74462220 74462220) (lf 15971964258440) (lf 15195218481) (lf 73744))) (N (N (L 9710085 8740313239693336 9710085 9710085) (L 20492642702858 49355790 20492642702858 20492642702858) (lf 126687) (lf 51035567220)) (N (L 19364385924 88108 19364385924 19364385924) (L 16516476129424 49370154 16516476129424 16516476129424) (lf 124645) (lf 207141)) (N (L 22293011 34150087776 22293011 22293011) (lf 25954186911) (lf 65918635) (lf 197999)) (N (L 21650813585 96351 21650813585 21650813585) (lf 22829382800396) (lf 16593399697616) (lf 33860679696))) (N (N (L 37556871 33327476766 37556871 37556871) (L 6588484109 25276530726 6588484109 6588484109) (lf 65389273) (lf 34290392767)) (N (L 14177456430730 127096 14177456430730 14177456430730) (L 49637029 16799277049964 49637029 49637029) (lf 61196997) (lf 202035)) (N (L 8138247 8458431312731200 8138247 8138247) (lf 25954187953) (lf 17349582640356) (lf 211325)) (N (L 10280714513697284 6203737748031496 10280714513697284 10280714513697284) (lf 25469519) (lf 34022484723) (lf 5921852599843864))) (N (N (L 38081159 7261196016713758 38081159 38081159) (L 8315629705185420 96416 8315629705185420 8315629705185420) (lf 128715) (lf 206089)) (N (L 9575653213215756 34141699136 9575653213215756 9575653213215756) (lf 33336414360) (lf 64872167) (lf 211277)) (N (L 42283657 8741145926484052 42283657 42283657) (lf 118471) (lf 34288293583) (lf 8454714018508816)) (N (L 5513169417 8313288797461516 5513169417 5513169417) (lf 63283857) (lf 66974455) (lf 6556133374842904)))) (N (N (N (L 75397 8879264022688792 75397 75397) (L 23800924809 23659044876 23800924809 23800924809) (lf 45591) (lf 66976507)) (N (L 44906123 33866971176 44906123 44906123) (L 25950509737 31181557796 25950509737 25950509737) (lf 15491736383696) (lf 217373)) (N (L 28097987217 33871689786 28097987217 28097987217) (lf 50690733) (lf 8742248285587624) (lf 217441)) (N (L 10069194215795726 15971281588260 10069194215795726 10069194215795726) (lf 61710027) (lf 12955629020815408) (lf 30102568976))) (N (N (L 43324037 8954168252889112 43324037 43324037) (L 25009673866 42018836 25009673866 25009673866) (lf 8670640303869078) (lf 34021431997)) (N (L 23123270276 34136456236 23123270276 23123270276) (L 91699 16243075635248 91699 91699) (lf 32542149860) (lf 202023)) (N (L 9716662359303172 34157427836 9716662359303172 9716662359303172) (lf 25819968670) (lf 32823915) (lf 218023)) (N (L 30241275537 60931688 30241275537 30241275537) (lf 6020685853485732934) (lf 16593130201264) (lf 8949631693648912))) (N (N (L 39657095 25811255326 39657095 39657095) (L 23801976485 44646442 23801976485 23801976485) (lf 63051) (lf 17556546632894)) (N (L 2285640201 28502960186 2285640201 2285640201) (lf 125629) (lf 62245541) (lf 212283)) (N (L 41758355 8458843629594688 41758355 41758355) (lf 25954181793) (lf 17349179197612) (lf 217469)) (N (L 60117669 8174200038640648 60117669 60117669) (lf 29672017) (lf 34022484709) (lf 6555171302161432))) (N (N (L 40182409 8879677144858654 40182409 40182409) (L 90673 54607952 90673 90673) (lf 59095765) (lf 203023)) (N (L 28089589389 32267886676 28089589389 28089589389) (lf 11056284949042202) (lf 8671741968485542) (lf 210255)) (N (L 79387 14523467587592 79387 79387) (lf 61186757) (lf 17487022118094) (lf 6555170228419600)) (N (L 14103629321 19900934156 14103629321 14103629321) (lf 58963) (lf 17488097961190) (lf 25809682456)))) (N (N (N (L 19632032900 7894513913724952 19632032900 19632032900) (L 31317117577 16792822016012 31317117577 31317117577) (lf 60999) (lf 66975475)) (N (L 4463115 7261197358891048 4463115 4463115) (L 32397157037 23665860646 32397157037 32397157037) (lf 15491735330976) (lf 213279)) (N (L 7330465535302796 32262643776 7330465535302796 7330465535302796) (lf 17343127581868) (lf 29152811) (lf 197987)) (N (L 21650812559 15972892725286 21650812559 21650812559) (lf 19696141) (lf 32409246385) (lf 34129116176))) (N (N (L 51714693 8737290388000798 51714693 51714693) (L 31455794826 16243068295188 31455794826 31455794826) (lf 31769177) (lf 17419644025020)) (N (L 9501844199707654 8949635451745324 9501844199707654 9501844199707654) (L 21043475932690 31184703536 21043475932690 21043475932690) (lf 27576869) (lf 199979)) (N (L 40184453 8738943413551162 40184453 40184453) (lf 34141732510) (lf 32823853) (lf 203659)) (N (L 30249665169 12938087766024 30249665169 30249665169) (lf 32132404879) (lf 8813030826419378) (lf 8738937776406544))) (N (N (L 70153 33327476766 70153 70153) (L 31855040165 25279676466 31855040165 31855040165) (lf 113363) (lf 204035)) (N (L 10876100105 33871689786 10876100105 10876100105) (lf 16792832002196) (lf 118375) (lf 209815)) (N (L 9857674860046344 8459668263321664 9857674860046344 9857674860046344) (lf 50684577) (lf 17074802255) (lf 211867)) (N (L 20217226874374 23657996296 20217226874374 20217226874374) (lf 59089615) (lf 65399509) (lf 8455127409114136))) (N (N (L 3938827 8882975679766558 3938827 3938827) (L 15183667757 6203878945082404 15183667757 15183667757) (lf 48719) (lf 216337)) (N (L 23798817423 33881651296 23798817423 23798817423) (lf 6697975103968410) (lf 6489413298765219880) (lf 212309)) (N (L 15482395 58527752 15482395 15482395) (lf 61190865) (lf 15195757161) (lf 22586347536)) (N (L 14105727497 16239308101644 14105727497 14105727497) (lf 108179) (lf 13237654830239832) (lf 33862776856)))) (N (N (N (L 18092549 8950045084254232 18092549 18092549) (L 61166217 32785885196 61166217 61166217) (lf 111303) (lf 65918651)) (N (L 23053 8458428091505704 23053 23053) (L 32392958609 8315629286219818 32392958609 32392958609) (lf 58987) (lf 220447)) (N (L 4938833749578622995 32266313806 4938833749578622995 4938833749578622995) (lf 17062723103) (lf 62248619) (lf 201065)) (N (L 7824008820896918 15349991373874 7824008820896918 7824008820896918) (lf 28615181) (lf 32408720081) (lf 28491950096))) (N (N (L 69127 25005945886 69127 69127) (L 14642600491 13491071125540 14642600491 14642600491) (lf 111317) (lf 13449173917031518)) (N (L 27824824975 105550 27824824975 27824824975) (L 96947 16244152522820 96947 96947) (lf 30722597) (lf 201009)) (N (L 77335 8882979437862970 77335 77335) (lf 42966744112) (lf 34020383461) (lf 217465)) (N (L 15418974878864 25274945544 15418974878864 15418974878864) (lf 8389164252632206) (lf 16808995429) (lf 8953342545420304))) (N (N (L 9291425160367108 8457052359783454 9291425160367108 9291425160367108) (L 31856089741 31187877992 31856089741 31856089741) (lf 128735) (lf 222127)) (N (L 10884489741 30115151936 10884489741 10884489741) (lf 86681) (lf 62771943) (lf 217409)) (N (L 40185493 8883529998987328 40185493 40185493) (lf 55937669) (lf 32409245391) (lf 20438855696)) (N (L 30914203270 27952979976 30914203270 30914203270) (lf 30253883025) (lf 8883537143515348) (lf 22588444696))) (N (N (L 19682827 25813876776 19682827 19682827) (L 15179469329 12942121653284 15179469329 15179469329) (lf 114383) (lf 206101)) (N (L 23794621065 34156379256 23794621065 23794621065) (lf 8809037429298330) (lf 32407670441) (lf 210267)) (N (L 49100435 29973626916 49100435 49100435) (lf 15971964259524) (lf 15195755057) (lf 23123220496)) (N (L 31317118629 6203738284902412 31317118629 31317118629) (lf 11968745254193172) (lf 65393369) (lf 27688737816))))) (N (N (N (N (L 17732043541508 6768201681630232 17732043541508 17732043541508) (L 61166247 8315212942824460 61166247 61166247) (lf 8599858840176788) (lf 32831035)) (N (L 53287563 25813876776 53287563 53287563) (L 10703754299201552 23665336356 10703754299201552 10703754299201552) (lf 47270116440) (lf 211229)) (N (L 23798817417 30113579066 23798817417 23798817417) (lf 49641133) (lf 65393381) (lf 211297)) (N (L 38124660748 15346766466084 38124660748 38124660748) (lf 104011) (lf 15194169905) (lf 25002275856))) (N (N (L 18106885 8741137873420312 18106885 18106885) (L 20492646372874 8598062579612686 20492646372874 20492646372874) (lf 126663) (lf 51035567212)) (N (L 11839114384516 25009615916 11839114384516 11839114384516) (L 16518490708112 13494296545328 16518490708112 16518490708112) (lf 120551) (lf 208165)) (N (L 6564357 33885845616 6564357 6564357) (lf 34276212411) (lf 61707947) (lf 205711)) (N (L 25946308249 114364 25946308249 25946308249) (lf 22829381224460) (lf 16593399697584) (lf 34129116176))) (N (N (L 39654023 33864349726 39654023 39654023) (L 14642600485 14315973287974 14642600485 14642600485) (lf 59093657) (lf 17557085609182)) (N (L 14177456430726 129148 14177456430726 14177456430726) (L 64317093 61962348 64317093 64317093) (lf 61196965) (lf 207155)) (N (L 40185491 8739906291539008 40185491 40185491) (lf 25954187937) (lf 8882986311862444) (lf 212349)) (N (L 20079519484420 8174062599686152 20079519484420 20079519484420) (lf 29663823) (lf 65399539) (lf 6062590089247768))) (N (N (L 40178311 7472302250819614 40178311 40178311) (L 8316454742348940 49889342 8316454742348940 8316454742348940) (lf 104091) (lf 210187)) (N (L 19499129481 28508203086 19499129481 19499129481) (lf 95803) (lf 62770855) (lf 212301)) (N (L 56967833 8954181137791096 56967833 56967833) (lf 102023) (lf 34288291535) (lf 8736188997316624)) (N (L 14103629349 8594763776269324 14103629349 14103629349) (lf 32405562001) (lf 65400551) (lf 8948670694709272)))) (N (N (N (L 71303 8949632767390744 71303 71303) (L 31319216805 13494287108108 31319216805 31319216805) (lf 42567) (lf 66451187)) (N (L 53302923 34135407656 53302923 53302923) (L 23801975441 31986867236 23801975441 23801975441) (lf 7931769028452512) (lf 218397)) (N (L 6203464102779016 34140126266 6203464102779016 6203464102779016) (lf 66421437) (lf 29153899) (lf 218465)) (N (L 10069198377858070 15972892200996 10069198377858070 10069198377858070) (lf 31461054090) (lf 12955628752379952) (lf 32250060816))) (N (N (L 51712645 22590017566 51712645 51712645) (L 31455795371 12942117458964 31455795371 31455795371) (lf 25473621) (lf 17419646130396)) (N (L 73231 25009615916 73231 73231) (L 41085855250 16792831453232 41085855250 41085855250) (lf 117349) (lf 207143)) (N (L 40184467 7261199774810170 40184467 40184467) (lf 34141732538) (lf 32825965) (lf 219505)) (N (L 30249665183 61980268 30249665183 30249665183) (lf 6020121941324106766) (lf 30729779) (lf 7261194137665552))) (N (N (L 43851399 27690310686 43851399 43851399) (L 23801976461 25279152176 23801976461 23801976461) (lf 38427) (lf 8989227831901374)) (N (L 6581132813 30113579066 6581132813 6581132813) (lf 84629) (lf 64342725) (lf 201023)) (N (L 41758343 8740318608402496 41758343 41758343) (lf 50690737) (lf 17349582637228) (lf 219517)) (N (L 60119717 22315813896 60119717 60119717) (lf 25469457) (lf 34022484693) (lf 6766277536267288))) (N (N (L 44376713 8950045889560606 44376713 44376713) (L 8737020457 60899432 8737020457 8737020457) (lf 66437853) (lf 206095)) (N (L 21647138441 33878505556 21647138441 21647138441) (lf 11056284544029722) (lf 119401) (lf 216399)) (N (L 15899 15348101308424 15899 15899) (lf 54889097) (lf 17487022116046) (lf 6766276462525456)) (N (L 6587435529 12116139466764 6587435529 6587435529) (lf 42515) (lf 127609) (lf 30104666136)))) (N (N (N (L 3412485 8457463871340568 3412485 3412485) (L 46486153 49354764 46486153 46486153) (lf 36375) (lf 66975467)) (N (L 11805197 7894516061208616 11805197 11805197) (L 32392960657 15968195104806 32392960657 32392960657) (lf 52837) (lf 215327)) (N (L 7330465535302792 33336389696 7330465535302792 7330465535302792) (lf 97855) (lf 62773995) (lf 207203)) (N (L 25677872783 58543142 25677872783 25677872783) (lf 28612109) (lf 32409244369) (lf 25002275856))) (N (N (L 43330181 8878027877404702 43330181 43330181) (L 88621 49358868 88621 88621) (lf 25473561) (lf 8918858818762940)) (N (L 9505142734590982 8953896059334700 9505142734590982 9505142734590982) (L 49112723 32795322416 49112723 49112723) (lf 30726757) (lf 203051)) (N (L 55915157 8879680902955066 55915157 55915157) (lf 98881) (lf 34020383467) (lf 213369)) (N (L 13215790084240 11014210853896 13215790084240 13215790084240) (lf 32132402831) (lf 125557) (lf 8879675265810448))) (N (N (L 5509489161 33864349726 5509489161 5509489161) (L 31855040141 46743602 31855040141 31855040141) (lf 113355) (lf 206083)) (N (L 10884489743 34140126266 10884489743 10884489743) (lf 98985) (lf 29151847) (lf 211265)) (N (L 19253271211028 8742242753765440 19253271211028 19253271211028) (lf 13288409751712) (lf 12886153900119142) (lf 213375)) (N (L 44125830 13081969196040 44125830 44125830) (lf 63283919) (lf 34021427925) (lf 8736602387921944))) (N (N (L 11278859 8883525435584542 11278859 11278859) (L 15179471377 8174203796737060 15179471377 15179471377) (lf 65119) (lf 220433)) (N (L 28093784719 34150087776 28093784719 28093784719) (lf 8809175004832938) (lf 12674084653025320) (lf 214357)) (N (L 41760403 58529804 41760403 41760403) (lf 56992393) (lf 15195757137) (lf 22586347536)) (N (L 23800925861 16789063919628 23800925861 23800925861) (lf 109141) (lf 25854794584152) (lf 34131213336)))) (N (N (N (L 5511685 8739900922829848 5511685 5511685) (L 8174891678910600 12116139991054 8174891678910600 8174891678910600) (lf 126681) (lf 129661)) (N (L 23257750155 8459665042096168 23257750155 23257750155) (L 32397157009 13494294972458 32397157009 32397157009) (lf 24342023425124) (lf 198949)) (N (L 7400970914441363 32267886676 7400970914441363 7400970914441363) (lf 17062196767) (lf 65920747) (lf 202089)) (N (L 7824008820896910 58549298 7824008820896910 7824008820896910) (lf 28609037) (lf 32408720049) (lf 30102568976))) (N (N (L 3936775 25811255326 3936775 3936775) (L 6051088909 14315704852516 6051088909 6051088909) (lf 65385173) (lf 13449173917023294)) (N (L 27824823947 108628 27824823947 27824823947) (L 91813 51476548 91813 91813) (lf 26511909) (lf 203057)) (N (L 8139287 8883529193680954 8139287 8139287) (lf 42966744112) (lf 32408717997) (lf 219513)) (N (L 7894515137982608 15964429144072 7894515137982608 7894515137982608) (lf 8389164252630158) (lf 16808995413) (lf 8883523556536336))) (N (N (L 9291426235945478 8738527338591262 9291426235945478 9291426235945478) (L 31855037069 31724748908 31855037069 31855037069) (lf 114331) (lf 198921)) (N (L 10884489737 32262643776 10884489737 10884489737) (lf 127657) (lf 64869095) (lf 219457)) (N (L 42283671 8953898743689280 42283671 42283671) (lf 30791797381) (lf 34288819943) (lf 20438855696)) (N (L 60378758 32784836616 60378758 60378758) (lf 32401366673) (lf 126583) (lf 7470652178059288))) (N (N (L 4794436536768141323 30108860456 4794436536768141323 4794436536768141323) (L 15183667729 8315216164049956 15183667729 15183667729) (lf 130783) (lf 213273)) (N (L 28089588361 34157427836 28089588361 28089588361) (lf 8809174868251802) (lf 65393383) (lf 212315)) (N (L 49100427 29974151206 49100427 49100427) (lf 14871376267400) (lf 15195742769) (lf 8456088408053776)) (N (L 46486183 12941310052364 46486183 46486183) (lf 11970669802988564) (lf 17144231350488) (lf 30104666136))))))
set_option maxRecDepth 524288 in
private def p19883 : Prog := (q (q (q (q (packedGroup 6 0x5e0480b2ed880960ec27e0ab583702b82b13bec1323be5833090830560bc896036823208b8102055806a01886fe60ac8520b5580f2fb8aa66038e7937cce2237c4cef3718ced376ceaa376582730986122e88c65051c052051582323782b723d835222389210a9c2b620682a5607c8a20c1581b0ab98175dd8db55cac7e25ca581304c879207258072399805603cb1a395ce5a3954bcf04c831127ccbce27c8bfd5ecc8e65ec580b23f8bca324564b1f888e22ed96495cacb9e5ca579f219979d202c7e22388809387d79a36fce1e3888dbe1a058075c397995ecd7b25e657eb3038bc25fa580309483055aec8f25ae57e31f888093a3d7e23a356b718c827e19d96b65b957ff5ba8db15fac63e56bc8ee56b55cf21c97e9340c13234095ce0c057fb21c87d60948b7e1ff97f75ef8be55bdc8ee5bd57cf1f582525f357f309c826600a57ef2388c6d5e5c8e630197955fac2ae3418be55f9cd0e0c257e33a48e6d5f7cd1e3888e9d5f6c25209f96d956bd5ae0c757a323f97a15f5c8b222d85f15f4c7d65f3cb7e1ff57cb21c8b7e5c857c72f086365bd4d3734d831d5f0c766062579323d97915efd5d239b56c7239886a5b14d9b3a48d995eece6e2f957b72f48bd625657b35c2867d5ebc8f61f088862464dc33718dc1377ce5a37757ab0948b7e5b657a7043889e0c257a33068c9159bcbb659b579f09482ad5e6c86a243579731f970224357931f389255e3c90219595a1202c26e202577318297715e1c9025e1578b21288565e1c64a568572b2388809349cdae36f8eaa3888d26387972a0c756771f896755e0d6fa09f8e260c78d3b3718d395dfc86e5be82ae5dece165ddce763404bc72f38bc625656bb5ae831d5dccc26319576f36f8e22387890d5d3c8ee5d3576b23f86520ce88d232457175c58d255d9cc2e30a89595c1c7e630a8b6934dcd365c186795d8c8fe30c8656327575f05e87755d6c7e220257570498309200c7e220057533888e1d5a3ca2e2c8968d5d3c86e5d2d70e24357470b983055d0c30633fcd1233f56af0b7827e5ab831d5cfc29e5cec6ce21657372378c652e6ca022e65733054972f04c942d5cac81a24357272e38ba6256572309496cf1f596cd5c7cc0e312571b2ad8abe25656d723b96d55c5ceaa38356d72438e0e3aa8d263a996d55b6c8661f596d95c4d59e5c3c6765c2ce1e5c1ce2236f570338396ff3aa8ea55bec86e24356f731f8ea63aa8dae19d56d323d96d15bcc6c61c156ef5708c495bace923a356e723c86320ba831d37bce7637b56e31f5885e1ff95d656756df3a38e923ab56db1ff82ae37acdea3a48cfd5b5c31e20c8c7d5b4c88a5af56cf1ff8dee39d8d160c156cb26e8c8d5b1cc4a24395c35708e8d2e6cbca23f89f22568c2e2ad8c8d2e2cb8a2e689595b0d5c60c14d133a48d115afc8de2484e7f3878e2239f56bb19d96b73498eaa36b56b33018c495abc3063498eaa3434a9f23d8a9d5aac04e0e256a721c82b15a8c10a5814d5302e8d523a08cbd275c9d627488595a7ca462b440a727580a5341ce7e3888d055a6c10a05156973618d3d5a4c982286568f2608a915a2c1d6051563b58e8d41316cc5a2648a99056c9923194153054801605656172738a4658583bd5a1ca3a117568328a967959fc9c6101963d57ac83a20f95e959ec0f21125677236880959cc112118566f2388c65041c106055566b1b38029599cd4258e8505399c87a21640a702983b932dccb63994e3f39a8e3d598c2fe0be8029597cd6e3299601328cca2003565b0678501595c2fa17c56533548e8235d8501593d62a144564b21e880933dccf6361ce823614d0b0ac8cbb32e8d09591cd8a39a8d6d318cc6222c8c71590c9ba286563f02783b558ece8635e4d5b3a08d51329cca63564e3324f8cb638c56372a2963328c8a36235562f141962b3548e8235d56273558d6b3a18d69586c3ee58983a22508946586562700480160ed894e118562328e8461587c2361574cfb0968cb332c8cf9359ce82359561b0ed96170078461584c07626983a1351ce6a351560f25d804a0e4560b293811e119560729184612a7c8da21d891d2a5ca962518a9d580c0860ea55ff3aa8d25063c996317418b062801e06355fb02095f726c83a957cc11e23555ef2f08bee19f8e7239d8db557ac8f62458c8e2328771579c8f622187c6247538f0f583c64e3477f23e877d578c10a1278145577c6e21b58859576ca462b54c3b292846130dcc3a30d895956ad5aa0d1870b0bc80291c0c70a20e870128fca4228f88d5575ce12574ce9237a41230bc8121573ce7634555cb0c0890a571cd12570ce9238455bf1c4874556ec88623d87aa56d88ae246477f1b1877d56dc6c623d87aa1dd55b330c8c952b7ca4611a4adb2b7894e2b655af31f8d363888eb117bc2e617545e3178811a11945eb17b88d217a55ab0a682ee0d155a729d8a8625655a30bd8339567c8e6217890d043c79e1d14107041810e235559b0188149) (packedGroup 6 0x22187c224a59ef2f097f967ac9562a44cf333c8e9d679cc2e32759e329a8c4d285ca161f28701677ca8213559d367499e26779535678c4721229409677c47e50459d354099d253e59db11c848e55059d71209559674c4764ff597741d863e45c504321a90414b2ca8213150432188872410504b412886e4b249872619975673c47225f59cb2f08f4d66bcbc266b59c72f09009670cbc24924c3b17c8c3a17a59bf005846166ec27e42a49271ed892566dc4ae5885953042995166cc45625659af2188b7e5fd59ab221892150fcd6a35e53c30b983094dbd3c24db81b250f59a71e98911662d98a38b59a33248c962f4989e5c6999f2ec8c615b7cc0618f971e5b78c7d666caa22d359971878c61664c0ae0a9598f2df8be5662ce123448305661ccce34359835ba8c4965fc11200a597b0948e7565dc98231856db09496d965cc2525b0c2de5b096f965bd5c65be596b2d08919659c8ae24659630428461629c092629595f2158345656ca4e0478461655cbc22f959532518461653ca2e256594b30c85f1651c9e62fc58fb2278749559c2ea63e4acf55987f25194acb2b38aca25659430b7831d3accdd63ac593f3038ccd64ecd0e57f8dda642d90a0c659376048af21d259335d4890d64bcc32327592b1b18771649c89a1d243070b78305627ca7a62759231c48ccd647c83e21582d5612d84a1ff591b02783bd31bcc261848c6d645ca22333591307487755c5d716242590f30694d72f28c8d523c27a0c649a726986c151fd4d652383ce51f590b20b875d641c62e2a88c9d640ca2e2a458ff26e8ad55fdd7f61ff58fb18f987d63dc10205358f3215833963bc15e0d158eb1d298e73748d19635cc062f098d5638c656637cc323244ddf3778d315cec09a5ce58db20c8be5635caa631e41c705781c5634c8a231f4e8721d8e85633cc062f08c79632c2f60d156070449605631cc1628fcbc231f476b28f876a1c758c31b187755e5cbc25e558bf222892962ec88a246588f09f82de0c64c473018c45575cb7e56795d61fd586324382de38395fe0c657035c0890d612d5d2384890d5face1224257bf0a680295eecbc23018c7d5e6c3360bd865d5dfce96312576f5ef87f55b6c8662df87fe5b695d220c97b958ec38a58e85155cfc7121d756af24295d61ff56ab0a6823d57ec9ce0ef4caf32b8df9572d7763818872612979d56ac5ce18a41df07780d2396538f3068c8d1d6c7121d64eab1b186f9025c0962164e93090880d3a1c8da2464e833768dc939dc8e65df4e73239976d39ac8f25ab4d272398d25396c90256a4e5323995c9393c8966234e4b0ba97e9391c2ea618497f25f96a938bc8e65e64e2b240973d388c3d24e34e0b0f695f90c8c8f20c8475f23a875d1ffc7d61ff47f71f587f5244c8e62444c7f23b8c7d0c6c8f20c64c8323b8c8131ec8ee31e475b23a87591d8c8ea1d84cf33888cf1347ce223474cc739a8cc5350ce863504dd33968dd133ace5a33a4e0739d8e7132ace9232a423b3a48239373ce923734ccf3aa8ccd03fceaa03f4d973aa8d9536acdaa3944e0336a8e45337ce0a3374ccb3828cc9369ce4e369493f3a0893d328ce823284dff3a08e49334ce82334493f38a893d37ece2e24f48a738188a533cce022294ccf37e88a532acdfe229423b33c823903fccce03f400f32a800d0c7c8f20c758b721b890b2398909321c8ee32156cb23f96c961bc89661b55b327395d92dac8fe56c47eb1f98b6908fc7ea08f492723d8925248c8f6248491f23d891d246c8f624648131f88811201c7e2201480f1f8880d1ddc8fa1dd492b23d89291dec8fa1de477323e87711e0c8fa1e04c9f23f8c9d323c8fe3234c9723f8c950d0c9020d043372408335568c902568433b24083390cfc9020cf4c9323f8c91326c8fe326580b30698095c1cbd25c1561b126961962cc28e0b543472408345342cd0a38958af22498ab2848bfd629c05203958a32548a195b2cbd65b2589f29b97b531cca7a2ec8c71626ce9e375ce22375589737c8e9d5bec8e65be417705c817600a57cf21c97cd270c7021bf89862708a19624c2925e3490f239890d623c7ca03682d62148705622cc0e5b158875d082a55fac27e5fa4d070ac8d062fb4b132ff8c5e2778a562c458831658c6561fc8f209f831d61ec2525d14e1f2398e1d61dc2420a94c1f3088c1e256577b5de82a519cd84619c4dc73899746348cdc6348587318d974d61bc2920d280da0b5574b30586365d288165bd57c723b8c165f14ea73aa88ee3a98c7d5afc8f65af574b23986365d24d8b39a8d8961acbc239fce7e2fb586730596d70b9863e56bd6d6206881656b586321a8c1618f96d55d7c9021b187b25d7480b22088091fec7d61fe585f04c8309616c88623d892224687c60db585723d892224698531f3836d613c2525b65827237982534dc8f234d584b20c8bed611cd1236c584323797ad339cdda339572b21f972960fc4f619f4caf0038e0a32b57830b788f2)) (q (packedGroup 6 0x4d6466719b88fe24086666bd93554cfc0666a4533325183a14cac10a11652ef263906301983a125ec1ea062444728a8445010d30a19b88f62409afe4c2866e4ca93366bc80410dfc9c60ec40434bb866e0df92ea00b935601090624d3884b164859615e859a4c892f64cf93622d7823625e856a5a5838d010c66e4d59b1e4d3866e0df92ea4bb88be22e884a164857a16693221fa85fe0109332125935d0dfc8f624082ca083837d4ccca3a0f983ca4d6932e271898225640434bb80424d3859615e859a4bd933e4d882362d7897a6cb532b4bb930a19b934e4bc88f624085924c8848a43c93520dd531f263842a01683a14c4c4124ca40b33528cca02c53033328d494bfccd205b52e711d9aa14b5d2d64b983de4c752d70f892d54bec3c24be83c60f892fe4ca93014b7d3124b783e64cc5b334cd93534c293220b283de4ba533b18f92014c5ca2611252f324088fe4d3861a183866611b8592165857a1669b1e4c593524bc933a25e804a2d782366cbc39234f8d861594d0709f8d054b5c3ea4b55b2b27383b16c9c57e17c5b2302783ad6c7daf623f89026c591c96c6d07e46c81663c45b1741d9b1318e91756c3c63218d90916c2c0920ed5b0702483ad6c0d43e143532b024932727183b54c3d3266c0930e0f893296c0c3d60f1931d4c9d3124cc83ce4c95aff16e83756bdc9026bd9afb18e86364255af723f91916bcc8fe240866941cc3764c2506323f890241c906218f913541cc8fe240863218d90716bbd19641f863e47256d730396d56b5c0826b55aeb100809227383b56b9ca2a1125ae32be9adf26b89ed6b6c0866b5c9b60ea5ad323e88fe2c88ad96b3ca2a6a555f702195f56b2c1122b75ac70b783016b0ccc635f5abf3808d616a5c0f26a585016aec9ce58f5ab711c9ab300d83896abca3a12896716aac9ae6aa5aa303b9aa16aac96a68a9aa701083896a8ca2a1429a9750f844958ac50a58a83a96a3c0ee1125a5b01481ce6965a7b28b8a892b0c87e2388b9e20046d32b086d21dc5a4f0368e4e0b58a0621486c21bf57a302783bd55dd70e2435573504950212595594e5c45e11a810a135538b28e899a12a8a914e1c4a60198155270c9c20f883d60fa9385270d38a0f983ce4e5417f306861e270894632597a22f48bd655c85ae69e86ae21388562ec8c6631888ae22d88de569989e2b585b2452817e55d96a253ada4e558538b53a9389693d516122942d05fc372693834605f846169ec5a23188a2e6a5557318797a22f58bd22709572569999d644c1323c7557364495726a359132709aa2306861e3258b2a6675573270894618797a22f5884e3068c9611b9912627899231988ae69e95720545a7b187991226489462669aa669e95156a9cc1a1878c6622b846e5e88bd62138c9659c8ad61dd9a9e6a8c5ae1525a9f08694c9644c61e66755736448ad5270c9c218797a23068c965ed8a2e318858655c5a8f14991490e1c3ce0e15a872668c61693c15215299d1644c1d6082877555dc6ae67482066444023004802209d49c3306861e15697a232595762708c6a31897d62ec9a8e6a19171270d7a22f58c1a325980a27085ae6a649c316b97a22708c1a3258a2e55d855a187980a69385ea5619a86442921662789e64845a9b2c89691693da4e69a42c70b180e56a5c99a5ed5a9326683a1270c61e5e88bd22f58c1a27095a631a49c318797a22f58bd227095a66a2c5a231849c33068c965e889c228b8a865ed49c318788de5e88bd220f8c1a325980a3188bb26a297b65c68aca29184c6134851a149805201a87d22705a8b187855a5f58c1a3259a8a13184d6291810a11a5a8b146852a1499a896a3ca465ed5a8b5e88bd6602861e69c8c622ec88e21b088de2f4884e20f8c1a3258aca1f486f95abc85e5ab557718795756a1c5d25525a8333b8e2569fc34e0ce5a7b50b847e5525a770d996bd69cc9862865a6f04b8f552ebc19e06e97160c6418f2388bae06388015fad5c60c2560b34497e9178d60a29185e22355a6b291845d53ac3da53a591b21a89e639f890d2f6c9ce64649bf26f8bd9671cc766719001699cc963268bd65d95a631948175697c06a696c10205257a73848dce34497a5695c10a05246871a194c9694c9462b543bf0ef8bd62738c9d693c5ea17c82fe11842af21c82ad692c87623689213acc7122a9874a3ac8c79691c6a22485a4313b93dd68fc8b222d85f5018c06201a880505dc29a05d5a3b260843d05dc1761c2c29a0d0833e0a7870968dd7b63265a3303480c600a5a2f040818568ac9ee689ce023534a170d5864a1ab42ef0bd833d037c0de285429b0bb829a0ce5a231f282315aac2ee5aa5a1f2f98e8e3155a1b27b80ba390ccca3905a171d987d1684c0520525a0f1c4876163cca8231a57bf0a797bd5dad8f2248883e2109769682c8861f1870563cc8b622c865263c8652324599b2959999681c83e3245a0322187c624a59ff0b7987d67eca8231859f72978c0e31359f3) (q (packedGroup 6 0x3d0921220787aa48e42630b78cf64828d8e0988a9d363d23e61f8f39098c88e0a888da09b88065d68b6e2e586de09885761668a4e363520b1f18a9e48295ee48f4efb13f8679157ccf6223937a0b7855e3be89290a3c6b20a34efb4fb87ce0548efa4fc455f223892a1fb8b7e21896ce092855d4fbc60e532455f1738bde1f1855e531860e05493ee3bec13a3be455f6a68586168859a52a947652f855e3618d3e29a960d4deda4a45f4d8f52a937a515961e08d803233eccfa3635ba304b830913ac4ea1a04ac70188149249c9262b187b622b88b21dc884e323587f29781321e8830a3468d223748ea261f55ef0b7863257b99f61368e8a3a795fe34783220c2815e049822933dc66e2f78cf621c96b60c1824e532857a166859252b94e6521961e2de8d8634f838e0f085c933dd4ca15e8596166859252b945a539948608d8b7e2dc804a0968cf615947471c498e61d1430760e8cfe0c14a3f21a8a3e383890d636c2de0c2831a1a081266d3481b20698d96d5db565ae564759184496e7ccce6e6c72e3134743313889a1d05b975f783096e4c7ca2d6538352993820f794856e3cbbe637593b059871264e83096e2c4fe3c25b5736d881a6d55b8704c84fe0c298461a05b8313d86816dfc7ce24a58eb04c98ea6175b7b1ac87016ddc63219d573f2f099191e2c78a5cf5b531c49b516dcc8621fd471f1c788d5511d41a4ea819a511569b12996996dbcb2a3235b4f0579b4d6dacc1a6d9c65a3245b632ec8b922565b5f0ba86326d7881a5ae5b5f18c82ea19d96ba6d58db54faca664fa5b5b22195f31ea89192f8c9e62f84a4f18c971e5ff86751c7cc3257c85f6293871d6d1c4fe1a055bf1e495bd1c3c2ea18c971e3a295fe1da870e6d183215eec63a5ee481f059871223c82ea18c8c0e0c8881e34a882632a5b5738198d957bc63257b474f626874d6d4c7921d75b436d0874d6d3c4da087567721d96756d2c8861b187aa1bf515b139915957ac7a204d8a661d249272b187b624995ea246481f23c881d377d71a323481f1c481661e48dde0c6881e32a8d296d1c15e56d5b431ac8b6e4d75b3f11c9515354ce0a0208d516cec4de1a04c4b2df8c496cdcbd63275b3330698f16cbc7123768cce20787596c7c9d60ee494f250894d5fdc8625fd5b0f0228181688c0da68849a701d89a569cd6ca69c4d0702b8d056bfc3ae0ec80a22754e6729984ee04d94151b3c6ce39959eb25299e9119ca3a1194b1f2798b1d6bec8625f45af71289a3d2fcce062fc494f2538a89573c27e5735af302280e5255c9462558bb9268c9a212c90616a6da9a25289562a24f3723c8f356adc45217d5aa329584cd1efc7be1de5a9b2648bb9267c99e1be5a93570971d29cca7225658c718f98c5071c0aa0714c472df8a6a3115a7f29a81361d25a7705e833d1e0c6c61e059e769e99e62a255f323f8c3257c85f5693ca6a315593f27787053a3ce8e2f858b318c921d431dafa6c390c557bd9f65ff867919fc63a19f881a57b4ddf1c481660c68dde1d74a3f57f96fe28f587f6498c4d19fcbc218e867e34d8dae2288ea560aca5e3154a3f18e8a3e228987d5dbd5fe5bf83222288a3d397c8722fb4d0721c8d05375cdd6397554f27e8a0a5d94b172f09235050ca662c5413f04f814200a4263220826262c428f218976d08fc56e0a3823d518d54e55787f2518483b20e9829603c7061bf898a1b040c32f0980d02fc0be00080c12f8cbe22058bf15dbd76e2fc4f370ba993d0a5c8f23cb8f363d08f4a67d8c0e0ba871233c40cf0a580ce0b559d71ec98c1247c7ba247883a2108776233833560dc87260d594721c99454beca3a4be59b711d9a8d0b1c0560b1576b0f79ab50e1c96a0e155d711c99d5412d04241247df21795d508ec7de08e572326e9a995a5c29269f538704293852d9c11211649532d889562548ad62d98c9d201c876201562b2239a7556bc35e5da552723798b9541cc1618d8a3d53bcc26184966d4e9c5725c1455b15685de11084ce16284c94e6cc0618e95ad4e5cbd62f497665c68c95399c7e2399476b57f88f230396e60ba8826333411723581161da53632e88c613acc78e3ac535f21d88da20053236258c55388c41a0e849c3270932238894ee0f793994d6c63e31f935720c831d4d4d39613153373098c694ccc896693532f2a08626318532327093a654183ca549530b10792ed4bec4a22a44a3369e8a8a28c8c8d3aac7ae3aa480723688054bdc8665c848bb0df88b94bac06a4b7c9961b052d7116845e005933141cc10a66d48bf1fa8959010c66e23d804216e890241c46670219629010c666010866e4bc85420809309212c0920394667212933622f85c24bd866601093220f792ea014809203981f64be48bf199884a19b9b3217248bb4b592dd199c66601092f222f88ba164806615f83a265485f9212c66617388494bdc666173932e212d34e2128592165932201292f54cbd2f24cb93360f183d20f593224ba931e) (packedGroup 6 0x2da88565818345520c13258293c1514c07e00b819a02e53ff25889b22c089ed11ac11211a4d3751493fd1c7c6560bd8c3223f871d045c11665743bf0ef97a20a78345321c8825f8467b301863a0b78d3619e88323214cc334496ea330547b3438e8a330d7465c78242330545351495721229425514c49612394114ffd5124ff95714d8d48251487f251e4d333069735292ca4a1174d2b1899361339c79e244491f3399811214c8e23068c5d1d8c17a247835a22b88b61dd88520cd431b1c4879205981320b7831a1d88d2a34c8dce33a9935524cc3232345e71798add4d6c7ce62f4dbf36f99a5482ca3a59c4a0f2df96c50c8c25239a42eb0ba86320c849ff28389fe5d950c748290c5247c35a24753576a4890d34ec2ea5bf95fe30593591d8c16634e87613a9d98236c4c873a98dad320d5fe5bf8c8232188a24d553ff12493fd523cc0631353ef4b787014e5c99a0e58a91493ca0649353330199699493c9f6256523b1e9890948acd466a9521309f82ad44dd5c23134e5318c917137ecc0e32cca6231344ef32c8df9050c4ee0504e332dc8e31393c7120599909225d11a279924d033c0ce45d47ff09487fd20eda065d6438f09096490c7c87a5d642bb4e58c9109acbbe641425f52183c6524423f5bd822f48e8675088cdaa35840db18e8675033c0ce44d8221033d1820e380ce08f8e2e38395fe0b7886a22580da5ec83220c784da057827a08b821e0b587860498242394423f18e9191033c38e48a8222184880a309883a16e8e2e38395fe3868e560b788fe22580da033826a64782d609e831e18b992e43d91862a8879a15a40cf088861238b8e0e57f8e263708e1234482de22580da30980ce090825e0ae85826b1812608f97b26d3832108fc62e17c90f646188c60bf991a59a8bbe21640cf18482de2258c2608f80ce0b5827a0c7862e461966200a84ea17d8452452483b22580da1f2921209a991e20e8e4e32386fe2cc806a68852131f28896036933260385a621392126db8c614ded8325d6522b0e3922a48380da18c82ea22596ba19d827a36c82d6344923f090974548ecdb2344981d48ad17221a8a9d484c7ca4cb982d482c63a62c467f13d89e619f438f088838e44dc8de579502b23797913d0c6125324de32ed9675330cb6e59d438f0e3918123cc3d26b5438f0e38fd115ac9e613d8b190e3c2225be827e21a8e165dd983a090964a65e917d0a3cbb65fb422323c82222e5856a330838e2df888e1f180da48a8a5e378883a64f828d378c8622df8de10a3c83a0a386fd378c2424c897d10e3cb960e391b5330c2220a585690e3da4a088d1360e382222f78b9633094e66a694e22979229330cb962df91b5088c38e2e5856a21a890e38495d221a889608882425f492252c5cc8e4e997190e3d20a2f78de23308b960e3902a16e8a5e44b94e2279894e3d047b32658992200438f378920a2e5838e16e92122c5991a1ec52132e5910e29789e664694e25378bbe2608a31482cde2482456b33085690e3ccc22e5838e40a4de32e591ba21a890e3308b963fd888209b82233848d1238395fe0b780da08882d6057948d330cb9633091c534ecde234e8319330c2de5f28b9646d9a4a330520b2e591bd47ad12a2fc98e664951372e591b9330cb9633091b944aca6a2fc91135f78c4d330c8f20a8838d23ccb9647147b321a890e38396fe44c91361e698d653687b244a438f2e5838e3f6456b2e58fd90e3c38e23c42231f29756088438f21a890e385977609f82b20b78e0e57f831a01f978218b8e7609382460658b96173886a2438e163818bde17283c202e8cbe3308d86350838e2f98bbe6378b150e3cb722de856a0e394ae15f948523cc86a2438b964c188f24804f435a494dd23cce1234482de23c8c0e28893c13ced96e4f04d8f2df988933ec67a61183090bec27e401423f0be823d2fcc13a0c2426309891e92e5d18e098c2624c197ba3ab96ea3448c0623c82de0c29b9a32a45d76d58675098c2624608b9621a890e3898dc21758bf248794ca183916216e9b3a4474bf30b7886a2438e12344830a049998a2fc85d63898dc23858e0619d868218b8cfa63784da2ef8be616e8b7e44484f613c923e6888f3933ec03e0a887ee1f8888233e85ba01090f66bf84de452860e52a948a15f83c651d4cfb5878cf708d8cf92fcc5d645c4b9709891822e58fd12ebc13a3f14b970b7886a2438e12344830a3898dc2385977638395fe09f86825a98bae02a98da3c247eb2e587e9175c86a2438e263708e125ba8e0e36595fe0ba85d52a7c63255d4a4f539859a5324a233838e125ba9b9d207c596532470f218998d157cd8a159426315799f209845d718c8c0e5c7876a5b985da0c8867a1758c4e2dc8a220a180f2159847a59142972239b7d098c2de33d82621f588622df881e2a78a4e61f82961c38f2d293cb7e2934a9f16e8a4e29795ee315910a3a589e62fc4a4f2939211207c2620b787d61f1881e61f87aa0a5481f)))) (q (q (packedGroup 6 0xc4540322788a26268749413c2e661f504b194835669d50434129042217886641353f70b99b965c7531b1aa94c930acc2a30b971a68d404f01396393a3ce8e5c74cf71e697de67d423708d803e33d96714b8c3765324ea73a99b45199c99a68e419f06786654b4d2d20f883de4b852d34b483ea4c64c8f0f595f5322c60e45449b70fd9b0925ec25240648fb3328d8214048c301792dd1f9c96a0f389b227b476f26e876d1bfc98a1bf477322a883665a476f1f9898265341a301f81a602e40870688085088c9b66b682222ac469b5569412121953511cc472122849211d94fd11cc69a5008472503469b11e848e4fd466b19a832e1a6897a07a837a0db87b66b5466b19a832e07a897a23e869a0db837a230888e24688ae22c8772323876e5fb47732138c8a1dc5ad716e855119ac32e1a68669230c8c221188aa1a681ea0cb836e0de888e32397c2246562728a9ad65898449287c02e06d80b9021c08603a8a1d6f9d136242594b0bd9949657c10207687666575be32cd9a1539cc63a39c5bdf5449175698c35669854831e79481612c85e6124a5330b8a511fec8661fe5b5711e9799431c35e4315b2f2f29b552a3ca2e2a34abb0769a5d1ffc8661ff471b1c68ab92e5cc3e2e5530b12c93094cfc4be4cf4b1730c8b1563cc8ea6cb41431e881414cec8de63c511318e93393a6c61e59b489b3a6889e22691126174e9b04c874a63a8dd22288e9a31358f701498f5197c686197556f25d83892b3cace55b470b00581121c242f32d982f16f6c9766ac5bd70b9912964fc79264f42f30cf82f211658a34338b7e435494b25298a16f4d78e21597616f3c64a05e82ed0a5c3620a55bcb1378e1d6f1cc0644a570f237970d6f0c83e4e35bbf21598e1612c2526125bbb2df8c551c3cb7e2f0870e5ac5bb70da9a016ecc2520c45baf30191356eac36a692596f65b9879169c5a62015ba7552956211e958d650c25262557eb04b97e95c5d7166505857237888a615583b5d098396e7cbaa20348832ea831b22083196dfcc266df58ef0b698ed6dfd7d631a480323888016dbc2060544a7329f8a71338c8de2464a1f2878ce16d5c88a2ff4e77646883239d5b4f1cf942d6d0c61a532470f3a58e061c35b3b343985d6cdc59e56684c14d9c19e4d946871a586856a1c5a26a183a1431d8e62109785198c66243194cd6a4da923395ac704c8ce61d7d5c60c4431b09b880d059c16613f831a20b875d1d6c78e2978c065238aa61d68e89372cdca1d25abf18e832133cccf23135ab71ed89296a6c35a4d65a93571985d33fccfe5e74a532ad8a51214cbb62145a830d8935969fc69605f5a73351897d614da4a6148e85688c8b25354a8f2608b222a359db28b8b2a2a44dab26c89ee6af9601338caee26d875605b8ab236a8ce1534cdfe2ac548753285925349485023c08e0b080e55a2c1025a254d3120949952ac7f2534491f26c891d388c05a3885497525847e51d43bb0ee94a9667d98e4fc94a611d9499663c46e05459830d880cd659c8861ea996664a595f027818539ac25218c8e6964fc71269f47fb09487f964ec63a5e0593701f82820aa59332f298dd626d89a313592f3468d223748ea23138c562269b41647cbf222899e132bc9ae32b577f37b88a25df590b1a0981760582a557cc8da21d95f1641c01e05243030948301639c35e5af55bf04c95bd636cbca63858d723888d54e6c2de4e64c7f3438d125bf8e1231f8816243434b0bd82920d28339634db965ac4c872ea8c85072c1ca24458bf0b781321e4993962cc8921c1589f1d98ad959ec2f630c865617d566b26d8a2a59a49eb3568d66580893659e491f0ea9abe27a475f1c4891e1d7577b0ec9b2a6cd570f2a097c9575d77a24347975c396f9030c79603053df4f7819a4dd5513394907553dc48653d45d31749171540c63a0b78c065bd88325ae4d072798d054d7c7c23a145a7169935d53ed4fa67695d654d54fb540951211e94f9625cb7e5c798966be58633069a7160cc64e05f582f00a96635989ab5604ca7a6674abb2ae9929603c34a62457930d4979125ec32e25e57ef0b382be2164c7325d84966a9482b30688de34c8c6a31c8b926278ddd1d6cdda5bf875a20a8c795f8d9323a757df570890917bcc0e17b4d2b2a08d295e5c86a5e557032db96b1541c86a5c0950539ccdae39c8d265bf881663457d3563951612095495f2cc261858c69597d65e59e57bb271963d5e6ca2659e579322389295d5c46e2a454b308281510eed4b21749495029c0a60ee80a221657375e686695b3d47652783c652256a7007801603956732d78565582c03a58280b935ccd6235c966b0ea800a11256470d69a011f1c7c62218919587c65205f4e4f37695fe0b78e4d1eed6764d782421ac87460c447631ee8761583c3ca0f79529253c4d62539691451d866451560b4c0897d57bc74a639830d55ccd12384891122ec8ba6bf54df21a9861536c35a57941cb6a081c952fc6560bd98de) (q (packedGroup 6 0x116c58a11653a70d49891294d38e1899b322a0981222b971a29494914e3cb924e9533730c991d207c81e462508f5e78deb37a87f93a9c17a2f595d9377d45652d87f25314dcb26e9a525904a774e38a765ed4dbb18396792e9c6562da4857638865621598c92e3c6560bd85fd2c4c792372481f170881e2c4893a2e98b8e2f28dde22c97ad326cb3a2c89a2262e4b132c4831636e95123264dbb2f298de18b8c9b0c897123f74b132078b1224e8b6e2e98c9a3f7971218b82b9326c8663264d035bb890d326d2f61ff82e65748e12243920d2c4cbca63898de18b8b112c6cbca1848ba26048b152c4d71242049ff2b291790cdc8b60cd481f170908e3408fd219b825227f836e20749ff461888a2f289fe306980a6439526237862e2a887863c284fe3be8db236e95d239587fe2db8b1127fd8da27f862e3c28efa6528db127fc88a2f28c9a3248aa222c891a1e1994e13f8b1a2f28c9230b8c0232689fe48689ba6cb8b6e3a94b1b61e82e634692f63958b6e4cd8b1927fcbca324972627f9b2d653cf2e61e8d1236c85be1a084f63bb508f4239646340481f2079459340d08e340994e65a8d023f8596b217890e3898dc21a084f616f8fb5653d08e3f78d0334091825be8e12652cd1261e9171340cc7619591824618d025be8e1209496ea344981e64aca5e313508f4238fd2602862e0c89075423d0764238fd20c8862e64c508f64a8f926528d223a8908e41e99f6421594b61e907964acfd260ec2de219825260e4a535ed8456294591f18499a1645d8ce666948d641c2de18c8cf9375c2e66e141430508dd657a58476d1984633658d70d694195ffd7fe13a58c769584c5542c6865424ae31be86ca2b858ab15f84c5626c2de6f14e4f0049905372c1321c48e4e372492b1ea892961fc60653257b334e9b395d0c36a6d05717054942d1e0c7821f456d329787a222656575ba8d1264755f722b88ca3194eaf0dc94c9366c2e62fc423718f98c634e8eae3438e8a366823530ac2f252142bb30a82b9110c4426a855d70b99ba1557c52a18886ad555d0723624f430dd8f41551d83620c991954ec43e1649b25548dba22288cb153ec3566f3542752f9679506dbbe5e3411730c82f6240865663881162da53372779b2d08dc5ee5c7974608d93c14c7c2e6303912940ac61a4d442d722383520a482d52d9d3b254583e656145fb50b958e1219549055c86e5754107309977222d85f9018c7e20188105044c5b214f815618881124b28a826a2421f6c89b06087415718781564cd806660485ae0e8498716b933d11ed64e57d423302089b26864157055811214f99d2452419330985f9055c5ae60483a200483ae05598120e8805a452853e04481961a6941a4e8952254d9555055c11214f89862d993364c782320d5914a40a842608981560e88b221688012005819211e8c6622b9929502d5621a6c69a55242334c7902a08c4cdf05b8cde360533714f81124528d8b5529b3e5584b67044853e2ce8b6608181fe40a85ae53e8d8940ac4264bb4b6714f8b3a044815645241130448b660da91812d9d02a044918127ec56e59541130448fd1163cbc662b445f66f83a1044d42611781121829685044d42611796861f2811108ac9fa2564113509845e29b853e2d9858e11881121a58229163cc261634b6741c845d163d14a53a85a215f97d6319445f509853e1178b661828c621638b525028a466d8458f1828c621e1953a18b9b7e1ab858e08193352d9d42614f9a6a2d9533734d9149117d426117861e2388a4a428c60a4cd445f665853e1178a462d9445f5099546557845e14f8a16428555f182845d551c53e2db82525ab8786551542714f8a821889426285970e5f288e24608fd23188b6e557984a428555f3188b6e5f6917d551d40a6d855431689351509c6222a08c6214f85a2677810a2b78b65292d6862928c69502cb5226e8b5933fc2de09f8cfe0c04c1f23a87120b98c1633346d3557942a11d95451a6c47650b447b23286d230741571a6815611e8476509447b5508157124847a502401b009801a05554f72518ae1529c7e26354d8b4e090f1097c25e5294b671f28b511efc1da054447305e87bd116c472362411b1168b660468335501c8e220453fb18f8321362cd8a4fe849653d53fb4fe848250156bf5be8e2e4054eb32998eb1193c64e1ab56976f096bd54ec27e21b9715542d69622d82b5386c69e5324d03463980a464456b0948d025e7426b38b8e1a39584f6646856a09a97b1505c35a5b44c0b302991631354035d082ad362c472542953a11f9415336c7a204c8a5e500985d335c68a05f4847118995a11782fe2354117211811524ec8922f298a9159c6a252941e71959949022c08a1d981e60448185112ccda3358d8a35a856624e84495fbc8921668bfd5f7cb322cd870555cc96a0f98389556c0121b055370f68d5153fc0ee0f2847e5894d5300b8d5122fc1d668b45e717988bd50fc47a0699b5650f8509503d572) (packedGroup 6 0x21d88da0bd81921e28c0651587b2297958d1ecc60e3bd478b2978cfa563860e3c1476323687c50c9c8da19b8326045836d0c9d18e0d68fd2185918621c90760b7827e50096ba090862e59d8a5e2db9b8e687418f2ed9a4a23688761f888f6306885234c818e1898a9264096320c98c951d6c596166967508bd3f61e4822d1d3c13a64b8bf11aed5fe16388265b946632a88b5108ac65630c82f61838dba0798452115856e15c9a3254e8a0a08a463718995a60a3461701c9189043c4fe3ca4073043861601c88da3214073185810e01c88da19b9859043c0720438636185880a19b837619b94ee1988bca2c69b6918dc10e01c82a646086ba45f85be18d972a090880a1d3993a3f8863a64e8e72202983e3ee474f5b0900918dc80a1d391863e58636417474f5bb90b11aecc1a2eb85c2602862e46085be1ae82de5e08d26411983e3ef46bb43890663e886371e6983e5c298b5043c5c2043411f29a813a44a99e2227874d043c61601c881e18d811e41d86ba04390051aed39a464411f01c8616207863604790a518dc66e2f2887e2ea8bfe27c8a025d98b166d9411f4919502492410f64e925901cc0720a9811e043422f2db87b9043d17e23682b645f935e45f8fd22ea96760908f0a4619492531407304782a604380721ae822e1d6972a090863645c475b08b8f161ec8ce508bc22e20291d508bd1d65ca82423be822e3ff40730a986ba01c917d1aec10e04782a645f9182463887e3c28ce61379ac638486b209096ea5c0880d137c1325e98ce5043c11e18584de1ae810e3d346bb18591ee137c11e46088664619b8a3c28dbe461410f04c887e3399ac638482423448dce617889e04386b26e742671ae880d047c2a604782660d694166a69a4a1d891de476875a473426709984dd18dc6363058c7e5d144df1708fd1099c2a60478266137987245c42db22d82da4de44df45f84de5ca82423be822d137d2463be88ee301920e0b986765bd8dae36c88223338d125ba93c21cb948d099c2a604791825be8e263708e0e376917e21f87e224085be6bf8266461974e137862e09e882e632815e05e878a45e44df5be8e263708e165dd886e0ac868243d83ea13783d24528a12183952d099db8243d422f08b82651ecce26370867618d9199099d6f619d88322059819064c7e21ec9635047d64624e407324088e20bd87e230988d65ca8ac201c8b9e21f861231b826658c87b22f18e2a00a811e160819124ec93a4644cfb5958db213a493b0a9893a45f8c1a2ebc8e22e798825ca493b0a9881e45f88672ea8939207c616170887e219881e1708fdd219cbaa21f918246396fa38496ea3738d1221b8866461481f3f8879a2448e123448dce5ba8fea60a8b6e297881e31348671e68a5e6f9881f1d0981e1ac8e911adc6b620346170a9917d163c8ea64843070b782e642f42a746285c21638616207866e0c18cfa0a988666158bae3ff42a72078616163830633e866e6af82a6615837639a4cfb3fb8dea42c4307185858e0c1866e6158f410c1c58e20783063fb88673e595024634307163881e0c19abe0a9c616219858e0a994b642b48671638cfa429430721982520c190b139ac66e1984deb39a91ad33ed59e38496ea5748d1233e90ae3e5948e09487fa1cf831133ed39a64e900529bc4f2441458f170858d19cd15a3ca458f1638672610861519cc616163881e19c8a6e3fb9a9a16f8ebe04c8ff23ee82e618d84f233e4a6f185881e29b82a61ff8df637b8d223a5987a5ac921929bca6e0a9cb6e0a94a6f4bd82e6487467319c86161638a6e6a68fea16f8a121f0888a3af8fba04c84f21a08db23448dce5ba96560c496b25238fc61fc8b6e295860e56f8bfe2d68b4a50b8ffa21397de69695b929bc6722078fed19cc252185858e6a6881e19c8b6e1ff8df637b8d223a58a6e5ac8bce3d24a6f2f38f4d19cc58e18582a7094888a1f08a122ff884e62c86fa02a86b237a82a5163c6162079512163867229b8baf5678e123448ff24f08d2a2eb4a6f3f7867309486725b8959e2db8e1234495d25d187fa1ac8bce284889262b8f2e21387ca1be46734928d2a16f914a483911618d987a1378671163d5121858ba21848c626048a6e1635513207918e4648fd20948866460890e19ece1234495d25ba83121fe873e52346174618616544867a170972719b9713237985919ed5121859416608881e19e8f09544d51246156ef19b9b15544d1825678e263709b82531467b13f867a40298263fc82e618d813233e467b094949254496ee5d1863619e56ef60985be442551352485be44746171708615524c0ae6059b45185d1861858f0a13f8fd20949492531c5be43d54b74bd977e1ff549302b99093bec636467467b3448db23be4617463861619b949252d9b1219e832246184f643d85ba3f454b746190761d8875a45e54932079191515d7fe32c461717091863f48616094981e460959e38496ea64a918d185cd12384959e460458b18599f9))) (q (packedGroup 6 0xf88721e38e2637086820b98e12344830a06c8f0a02a8ae604984da3038e0e36596ea3138a56156988a2db97460908e16381957618b96b641d8816464846e27783ea43d850a0e5815635d85aa0e98cd203480ea01f8169055c396148843d036cb6e2ed984a45f407301c803e18582a2043866e03682b61e38e1238595d25dd9172077917e65e997209495ca1fe827a41d815627786b219580aa08a41df07790760e3921108ad78e632838207b8701077d38e30686261f888e20a386362a18bd61e2871d036c072189846e00f861621c82b61e38e123858d125748e0646491722f08a3e6558c2639790762db80da46194ee319991a45f88ae43d997a09487fa0e582820558bce3c2960a147975e5438ada2be951d036c61600f878e3858e064648bc239789de28f90763098e125748e0e37686260a8810e19b8a820a3917e65e82521fe827a20b81561ac80aa1c087ca1eb83823c2917a56883265cd40730ad878e3898dc23858e06036803e18582a2043807219b87961a084da4639172096822a077823d08ac66e0dd8b9641d41df0e59172183862e31d846e0a8866e0c581e608a826a19185720e08da20a9947652e8d460e140d300f82a2207917e19b810e0a1839618580d2165859a07788b230088d230b975a3138842295834611a84ca0748339077c3be68182d9034c43e15e859a5c182a5031c0aa03480c60ac817609e81dd0a9c9de1378bbe39742871838c3209a837651097a2522426b30c860e0bd822a0ef8382522422b30c86560bd83be08a425b0a885c9036c03e18582b61e38e0e3848e1638996fe5ba8e0637086824648bc2397918e27784da52398ce2958b062a88b4e461403f3f485ba0ad878e1128e26370861621a90f66f28a9e45c803e4638c26036918619f826a46440db463914a29480da464403f18582b61e3844a0b78e125ba8d120c2803e0a9873e1f7403f0ad878e383844a43d890213d91860b7861621a8e12344830a18c84da00f81260cd810e19b8b960de8e1638196ea2398fd20b284f205794de20988320a1881a3028bee0968b722de89e213b44f31f28225137d54e282971a327444b0cd907509ac79a09a434b1fc917d098c10e09886150cdcfd20cd834a0ad435b64586150d2c34a185950645c434b0d687ba18b834a3c243370ad83361e38e123448fd245c9746090835a61b8f090cdc2b63f483360d6980e3c2435b24084f216e90f50c6c31a1ac84dd0cdcfd20ad878e3898dc20c589021ec85ba29b42b704391810a2cc0632c423f50688566388ba636e8ea60e0416720881631cb8ca9043c2b623787c63c28336059810e058917d059cf0a059828a0cd82b62379b5a13f8316112813264141673c2823e0ad861246497320ad861234c8bb230988de31a938e0ad833629d816627f423f08f8f1e0ad861220a8f4d08fd1860ad970e08f433741d82b660882b623794da043917e3f4828a3c284fe0cd428b0a291850bac5964f6428b61082b5095d5a65f2424b25289bd08fd14a04b86125c54163185886218e82de2f0823e5ae85d65bd8676095824a0a28b762e08c1236b8db6320976e381816232b8bed0b1c0220b142b746382b60438a0245f42b746386160ba866e0ad99820d68f090adcac20ad42eb0ad835a0ba8ac23c282962b2861645c9896090986d0bac2ea0ad835a2078a4e4e98ac60a58acb1858b7e461982a3a58e062f885ba4174ac72078a4e4e98ed1293ceba6358f911ecc6763ca909218b83490d6d18e29391921ec89260d64a4f293918d172c66e1724a4f0ad8ac241d86162df8a4d2b0c81e3f442eb0ba82b61858b7e4248a4f0d48a4d0cdc2521a08db23448bcd0bac2b647f881e3fb42b7043917d063c3360ad410f0ba880a2b1810e2059171043c2ea5c988da53682ea4d7818e2b18ac237882422b28f5a5d18d1236c810d2b2cdd64874ac753b82e92b0d35e461469f66c85f5043c10e1a045671a78565280c70e185493b07c9be1240ce1e18548d70f693fd227cc322e3486700d9571214c1ce63d481f5b68615205d7c618547bb60186151c6c7ae1c6478f38b861501ccbde01c476b07c97c11d3c5966cd45931649a85059c78e05942a76ee82a51aed9ea3184633662861517bd36e4f781a64d945db236887613584c60428ac50bac2ea692422f04c822d088c75608842eb4d782e9112d09662f92050d6d8be45e43270579b510bad18646396d20ba83623c242eb46182ea375832646a98460bac3260ba85da3b290120d6844a3ea45db1ee82eb20582ea0d68eb90bac8160ba8fe9112c6166dd9b5e36c8b6e344923e59d42eb205881e51e8d9657f8c0e0b98f9218c86ba1da96e60ba8a5e1d385ee17687160a1828a112816d207c3263f54817205835a3c98326205835a3c38cc236c9b8a1a048170c988165ad9075205d0960b7827e39496b91eec7ba0d68f1d1eec32646896b642143270c9918e1ecd6d2461478b2b297610c9c7623c987623c7866e0c987620db88f6) (q (packedGroup 6 0xf695862d18b3226395825649a66021848a512454b012942e54c958e15283cb20683ca1f7c4fe4ec43cb0f283da54595861f79592532821a07a95820219449207c6e61cf957d206d31a154454b00f804a50b854a1fac52e14f813a454454b54c854a11a93b1152c03e0f695862d1958206d94ca1aa8f6a3dc8f6221a986a38b41e354c95160f283ce4ec95862d18b325609592021944a078846b53286aa19b426b377917d012c7ea012867e127958e564826a075820a512958265687562bb877a474426b1278549012c7ea01281d608281fa5639532552944a56093b209a852611a95164c2958625883da2c08da911ac48211a426b54c803e07e93b2563881a54584b226891523188269206c3ca43e404b1fa958e552868254c8126136855611b84b2545804a0f288174ec81cb19b94c9012c03e44c912e3bc87a6072940e27a804a34f956d1fac7ea19f849e564803e20581d6082853e512958265687561de91b1205c49e05447eb1fa84b2584958e55f88160828732560481712c81511fad31a5639532552951600f848243e91ba45483ce14b95863c48b461e795811f9c9ba2b68ad229098c11eeca2635c41bb1ee81b91f7c98e59045e72af8ab65ed85e60ae47bb06f81b250847b301688491ebc02e02e418f0d4818d06ed36a06e93b91e5d62e23c44eb2718bfa13a478f3c7879e478478b06f96391dac1a658e471f38f89ed1bbcca638246eb2cd876a132989e27298e11b8ccc61cf8a1e55f86da560469f15486831aa8e1919fca4612799610e4c03625d967e512968235b8d460e4467712996a119cc7522b5466f0b28381088c99a12d99da5649386019933e4c2866a552968a0f083ee561958228a944a54c8af6088466b082865712e8151081c206054464707a94c918ec4966aa46371cf86da55f43ff1d48ab107bc1ee532438b05484b2545849e552846e24193b20ed95821429bda34f8d660e2979a512438b054846e12c95166f68d4e3808d3e3598d5a25d849e552893a564966a54c967e0ff9585000c96a26c87e638d8e3a3568d420ea80020e246336b980060e246174ec957e00e89660688e426b845d70f080524d1934e07f86f256183d654c809202386ee6c7414f558805256381fe1b7957e25c969a5529ba61bc814e561944a2c19b5636a8d6e54c8e3e27b89aa26d45cb2c09581053d58e56189625588b060198102076814e129954a289855a54c995e5648b4e6b889ae1f48e361d494d1156c9b227b8e0235c450b54593b24d1934e0f08b660f295321ba9afd0ffcaea6b743b754593b24d1934e1cc957e0ed83c22d983ca1b89afe54c43b71e193b200d9bda3528d4e3328e021e7850a250898a5618b0223580ba54c807a0ff83b5142c06a4ec86c221e80ba01e807e020944a54c967e5bc88bd137c46e21940ef03b80ea1379549074c1d253244ff08394c913dc1f6532420708194c913cc73a1cf95821b7957d13bd4fe54c44eb2fd80a510dd58e5528a260f0846e10d841a1009586134953269689b25979449139d0724cf8d89137daae51244cb1d995d9122c66a53240e306980e24ec446b0f290f1112c88624a418f0a4818d0ffc3c210c842e10583fe56193b2545953225a9ab268987e5110c47e50b43bf29790d90e9d26a03390b50e5c03e4a8989a433430f6be8df637b8d223a5830e2288c490e1d0262df903108dc03e4f093f608d8d0e2df8d3a435423700f929e08d90cd0ded26249a8b7e49b435b00f92c24fd92710d1c03e04c8edd0cec48a51d43371aa94e90c9c3d253c42b7236887669142a72998a6a414428762f928509aca6629a92b1098ca6a50d425b3488ea2693423f4c6956108ad8be4a341df4a38aa663c416730d869d058c12611041573018c0e4a0410f00f91c5037c03e46f40d300f91c1031c03e46e407300f91c9010cfda00fc03e01080c60ad879665c863218b917e09088e201c8c1a2ed883901cc61600f80420ad878e3898dc21a0866e04382a20c58376033993a01c8671031c616010810e00f82a219b83160dd8b960b7807245580c61e38e120338d126e88f25031c10e010803e0a8866e0c58376098404341d82b601081561e38e123448d9a45c40431e38e26370803e05584ea1e5862e01091864cd804230c803e18581561e5862e0bd83be1e38e26370868213984da6f28e165dd8e0621c8f0a43d918e031881e54e816245f404305582f61e38e26370803e1858682139879618b84ea6f28e12574804201c80d2309861217d995a529917e1fe91863c290f61ac80dd034c78e3898dc213a919246180d246341630a98bd215c87e9055c07245240d3185803e1e38e2637086821368e163818e125ba8e0e5bf8bc20d689de397407300f80720ad878e3848d1261e974645f8242034964a46340d301c82b61e38e125ba80d267d9185034c61601c82b600f878e38496ea3038c4e34482e60c28e165dd8e0621c88e60558e5e03482b22098161055d6ea0598c4d034c0720ad8616) (packedGroup 6 0xb49b1d03dc00213d87b1038c37e00040b758490f255f9b4e4bb906256189420fa9b0a4ec40b3563954a0009516120800a55884c643c80770f783e24ec9312561400b4c6800700f800200183c200283ee0fe83f65589ba64ec915202f84ce51280766578b5a56081be0748f6501dcb4e037400b001958e552803e0009516120915213484c61008522147838a4aa4007552803e563800201d95626e9915213380066ae944a6d58d6635d850614381a606b93b21759581001c0b201d803e6e991521339562552958e4d0934a00095921688c6256580e24aa92b2310814e065850e35f8d763318d666b99b56001800a03e80f65128cce0738e0e4ec96fa02d414f00f800201d9ba645480e2558934e4d18f66532838219b82be0b393b227581a658f9449038c4ce2d38b524c987ca39340770009b2a02c954a0009b2251280de00f958e038942e121915214b807620540e34c284b22d2820a15040b300f800246f803e552958e545848245484c6134852e39383ad021c2ca6294077066804900cc46e118400300c85ae000403300f953256380020f0808656180325588b0601d942e1249152135842200f93b206c85161bb8d7d01dc086561958e00c95622c1803e54c80020f0807602c80e21299332214819611e9449038d58e5588b06258954a6e9814d02cc076021958656380325588b0600f953200083c2545848e086944a07381c901dc086561803254c80020f093b210f938656395622c1803e6e9807500cc00210b80024ec841600c942e021958600f953256380020f095161258c724548d4e148851e1348e0207c88d6512958202c95922ba813200b4033021803e563800200c81fa10680525789516552848210d915100cd58625895320f0803212c80665a2944a36a8b0252c958100cd3b256195320f095160388aea2c09592560867e24e954a00c9449038c0de14e852205440bf558803e563954a6e98a2602f408700f8216558958e021942e124800245484261354087085956256380020218ae62bc8b0a564958210986da55f89ba558803e56380020f09516123897e4548d421318d7a132944a14094ca06580e20e04087109958e54c956208c944a00f83c2545848e45484c6021843a4ec408725d848e00f8036067963a56481be5608b2e021423300f83c208c951610a93b250f81a6552851235f8ca623c8676564423300f848e25d850635f8d466ac897e4ec86e655f421710c800107ccc7207acd4a332945100cc48200c41e359388f102cc6ea6b2408726e84c9016c03602c9bd9012c03e3c4403327a8d3e6f6402f00f8f65000c04a56395320218032561802e016800213c942d000d56256183d643c958e2c1800225884a6552814f2898559016c04a54c808600c958600b95625638002016846e6e984920e8995250b400355883d65638b06545848e000402f55883d65638b0625889b24ec814e078802e0f590f2020958e2c1896226c84a6168954a31895962898d724508e3224741e3558958e11b9ba6124942e6549061053d58e5588b0607a408b00d878a5604033012953200c93b2078958d00cc086558958e053803256086da55f9b4e00c958200f81f2022819e56490f2129954a28980be512876607687d102fc1a66a54033020808a07c803e2c281be44f851635f8cc61b880ba02f80321d796f9053d58e55881f2022814e43c419f2bc8795053c082558958e54584c600d9bda34f8d4a3568cca23c80ba068959206f944a26e84ca560408b0f183d254593b2168859e51b95961b986f655f880e0d240872b9956256380865618b5a2d389b20f5821608c814e50b849243c84ce022819e512423355883d6563803e545848e43c84c6022944a086d62e32342172b9808656189b255883d607a93b25638962085802f50b81b200b8231085d56256183d6563896226c8ae627b9386380954a6e987b907ad3b2563896255895161239a2a2194087558958e00f81ea08593b20868b2e021421b1bc8b51085c1f243c8ae602087965648b2e56081be1458d7e35d8d463318d666f695161b880ba50b8006129931655241f311b8492123942e4bb951507ad56256383d24ec81e31bc808756086e61cc957d01dd62e382404b021803e012942e54c958e01d81e21a7931a44c81ea4ec881e08585ca56141eb065803e44c912e07a8cbe1cf957e584846e126954a27a944a1e681f256041e3021804a50b9532563951631c8d4a33281e206587de07ac0821eb41e31a7807700f804a50b87ea563804a50b8086078951611a8ae650b953256393b200b8076561896207a852a43c812e08c41eb00f90f901dd42e2d181ea56080761cd957d07ac03e2d1898e56083a206d852a3bc41e300f849643c852e14a81323bc4087563804a50b8086532881a086873a5604087078804a54c80864ec84fe16d81c9021d42e56383da5618b462cc9582564808651294ca1aa81ea1708381078c04a50b9532563854a0f29532078848a4ec84fe11a448b))))) (q (q (q (packedGroup 6 0x74409f01d8ae655893b200f80020f0821a0af9592027819606c81be50b95822ae81522ce957e11b84ae12f9586259954a0389515027c2be564803a086809e0f080762b995624ec803e00081ce5618b5626b821600f8a2a4b9851250b8d7604081da37f83fe06142bf0868bda00e421b0f080762b9956200e93b200f944a0698219068d51600d81a108cccca3608511086c51235f8cc606880360fc951501dc03a16b9b2216b95624ec807656183ea00e803e000944a0699b2a5648afa18585122658d7e35180ee081c20600040ef558800255280ee4b9933e50b4217552820b48280fa11b807a545420728e938a2a484de54541f350b846e067c0ea3379659029d56200f800255280f205b8cd235d85024e58d8901dc03a4d3934600089c626080760f084ea286407700e89c64ec80a601d819e58f81cf1038039067d56256495822bf944a1d5840e1df913901dc9c601d944a103963d01dc0a65648002260956200f81a6103814e3328d82140846e01d933e2a48a3a03bd56200f954a3629acd029c00210380a500ed3b2000953200e81ce14f8b2a2d085362cf959256095860f681f25129aae55280ee067942d07cc1aa3ba41cf00e8ae654c93b200f95620f481ce07c95922d588f21e58d5a11b8d7614481b2081942d07cd5324ec803a55881ce56189b20f48ae6020803e0008b2656081be11e944a07c81fd073c3d200f80022c88b3a56481ca56040ef0f6800203b813a589403b4c68039067c002075865500ec5ae54c93b200f95620f481ce067959223c81ca3558d5e35895823508cca380803a5618afa1e5820a2579ae100ed5620f4808200e420b11b87be01dc076000419f54c85ae07393b255883d2020803e000819e56189b207c820a56081be2c385166b081d1082c3d2020803e07f819668541ff59483a907cc46e5818d8a2618699067d5620f4808200f8002260819e56081be06e88fa074c00228780ba50b80364cf9515073d3b255883d200f944a0749586073959223c81ca078cd5e5608cca0534077502807653a41d355893b206983d200f80023238d5e3568cca35d850213993b2514942d073c00228b944a55893b2260972226e81ce2b58a2e1b1877602d9a79073c1a60f4803e000814e3328d82140846e5a341cb06f815906ec00206bc46e640403b00086da55f803a02e81b2532942e41c9b6e55284be6739515067ca2e1d998fd002c00a2a5415b2bf81e1053c6da068803a55f40fb12a920903dc2e663a40a72719692260889228b876e6b48bc602940b72e295f5022c99a0228959024c03e4ab408b6d886b9021daf2224805e1be407b25a803658e405b28e805a5a1407712a8a3a117405b3098845014d3d650787f250a404f06e93a250481b6554400b1e0800a22b88ca056400b2a48a361e0400752593e1000c00200283f20009b2a5638002001800a58695625648af2461958e5868b4e2d4938618d942d002c04e16b804e0f09516563800a558848e001803e0009152135810a01d89ce2b780525a795fa2f6885601e809251293b2069805a0a892e1014c3c25639562123897600f8ae60228b5a2f6944a021810a01481fe0524077002803e56395625648af246f958e00295625648af201383c2545848e00f80022d384124ec96666f6404f545958e002800201d804e5589b2a5648af2440404f563956225d848e6ca95922bc803e013408702193b101dd51601d9561021c0361da404f2d38b525ee86da1bc944a55f93b2069804d002d516002958e001808619f942e00084024ec83c202d40870008406561958e5648aea03e8086146853203d40fb0008406561958e5648aea0f0800603e814e18e942d053d5922ba803e127815265681d6082944a560877a1d5928903ec03e14e852205480be454400b4c6800903dc15202fc49650b400b00f90fa000837e6c18b65001d58e000800600280be5588b0656183fa0df40bf00280062b9958e00083ee0df95862c095824c683ee6a78551002c006552958e0009516120800a55884c62c1958610390f20f793124ec400b5458006563800200283c2101840256193b22ba959202f851a14c815250b80b707c80b502fd516000800a100954a563848200f9152134851e0e291b9002d31a552958e54584820018ae600f800245484d202f912e00295926ba855208283b6560400b120800902fc00202f95926ba837e2d940bf552958e54584820018002002caea2bb958656086f20e493b1001c00200283f200283c2001958e552803e00095161208976021956203880be56440e31418d7e35d8d46359863102fc40a0f093b202f80b72f69449022c3c200f84122cb808a4ec40b335f8d465da4087146853214d97323bf400b552803e563800202c800a5589ba602d84ce03d9aba5129b560388d665618d76141850e0fa81964ec808653240f7002800256380b25589ba602d84ce00f9592038958625889ae03d85061c78d7d03dd5624d3934600083ea4ec80f602482c2) (packedGroup 6 0x8d81a242d400b06383520029a5a4fc41d300f804e065860e454813a05493f20d4839607482de6178d223a88c4647141d345490da62881cb29a943a50d81c72558c59013c03e07292be013926a30582e66178d0e3458d1a3488dee33a88ee40c81c645f8e861e187c21ea81de02441c704c87d61fe88a616386b21c8928e56e81c66d241cb00f8fda072862607441cf05481cd074c03e1d6917e06581524548136073c2520ba41cb013803e47181ce0728e861f087aa413822e4a241cf5b496da49980fb4d7917d013c03e013861218392be4ae8c0640c80fa45441ab454813240c819623d82520c48d1634688865eb99f237b8dd222a88ae22c88b60db87fa06a95b61ac99661b1871a3aa832a0cb9606216924e2d885fd03eca6a04c99e22268e9e1e18d1e3a18312094917d013c60e00f915203e8a6a226804e1e18e8503ec03e03e41cb5b6917d06fc03e4ae41bb00f929106dc03e43641b31669b2d06bc75a45f4143432814243441ab64f928d050c7122a98141013d17e013917e66b82523f641a32f082de06896de63481a704c8f51068cbde30f8b7e0de8f1604c8235022cb7e02240830209201067c03e433419b00f8f51061c03e3b7416f18f93e505acfce6509169056d27e41593fa43b414f1869149040d03245f83861f59b721ca8f35033cf9e033903103ec61247140f34dd94a20f9947103bca5e40d40e318f907d02ed11242640b7406863e3ec40b340d983a43640a758182ed027c612465408b4c897cd020d9423fd85ba2df8e8e279910d01fc6b237396ea1d0407b297948d01dd9ee471404f5b6903900dc2520c3400b16582d5000c07a000800a00e86461544003002807a00e85464ec804e5608076561807a512803601f800a000846e12d95162d988664c081d101dc08256493b201e800a00e854600084ba01d942d020c04e56093b201e944a00d800a00e803e03b89ba000972228b89821f98ad62f299d602d8a31013d3b201e80025128036002803a00f804e6a7807901dc00212884b6552837e13b9515013c5563bc84b6142400b01e93b2002819600d944a022804e56081b61c09a5e50b404f01e8002002866a5cb403701d8001002c07a00e80020029aae55280360fb9516013804900dd53200d9582002807a00e803e19180ed013c03e14781d6110915100dd3b2020807a000800a6ab954a19a942e00d95365614037000866a50b83c24ec841e545847e1b6960a55f400b01e803a00f944a0279532101958600d959200295822bd87561df9289002c03601e809e54c840656183ee545896a5128002013954a1289a9e002403701e809e54c83ee54593b200d944a01f83c20008a2e2738ad61d480a655280f202e92fe32f40a71289615013c07a0f0804e4ec409f0f0808a561944a01e93b226c807e00096023548d5e50b8222332951600d80b9022c43201ec07a558803a4ec803e02295860fa90f9022c07a0df93b255895320f4803a00f90fa01ec03a01e819653285ba0e0407b02283c255893b200f8002029958202795862c3820a02c80a6560956202795862c383c24ec803e0fc9516362807902cc00202780a6560956200e803e4ec870226583c254c843e072959206e915202c84aa552409f103800226080a656083c2558803a4ec803e54c8082072959206e915202c809e55240b3020803e000850207f8d7e35d892e24d8d46359976a66d951612f942d029c08a00e81ee012408b022958655893b251281a601f83c200e803e00080a65648afa18589ae4aa85122658d7e35d8d463598cd237f82065528a2a03c844e2ab986605a40a702c95624ec944a069807e0f0803e00080a656c9072585875207c40a7273800228b9562069807e0f0867202940b3022958655893b251281a601f83c200f800254c866611e89b22be81fe06b9591022d44a0f0956200e93b200f808a56480e20fe80b25608afe46f40b300080b228e898203e84ae2a440fb558803e50b94ea5968d7e331814d038d56251295924ec81a600f95326b6815a078408b55893b251281a601f83c200e803e000808a54c83fa038958202c907208980ef3d9879a3d840b35459562069803e5528d8a6a5850224c80b1038c002558803e03895b241c875250b94ea06740e3545956200f8d8a1b6850255f9a7235f408b00095624ec944a069807e0f080e226e800228b956200f954a03b846e362808a2a340ef07f89366a540e35a3809f00f800211b84ae12a81fe140942e545892e48a8d7d00ed31a00e407706a819a560866a50b400b0028001013c00219a942e11f81ea6a9403b4ec803e000956201d8ae6027803a0f783ea54595864cf8b222ce942e564958201380e251280fa552869a28a9b026a340e32b9803e01f80ea1d5816e3348d7604e850d00ec09e00e80e26c89449038c09e01d8ae655893b200f800206980e256480ee1448d7e3318102561861606884aa584410301f80022ce81d256040e3069807e2b9803e0008b265608232)) (q (packedGroup 6 0x3a78d1e37c87f61f582de00f8bf20c291521ca860e3cd8199018c05e0c597121fb805e0b78bde010803e0188b7e5f6902e03b8c563a28e9e3478df22fc830a4548102183900d018c31600f80b1017c1ae01780b600f805e59180424348f9e5c4803e06d83be022405f010803e01790d20618062237861218990b645295d63468dd257a871205b40635b481b5017c042002805e608803e47180de4e9803e020405f01888de6d6806200f8fda189914a04e800a30688de010825202183122218b6e3468ce23178dd21e18a5663e803e09491864888712017406300f8062454860e01e819a3b199423db407b010803e02e902e5b49035018c042002846e18a81522a594be153845a2274043010814e04c803e470803e0109152189860e002892601880f60a581164d78079045c00a018803e0109152189860e03d82a206e8b7e1fb8296223831624987c25eb88b26c6818a6d99bde196884e2f4944e2ee8a0626740f70c5892600f985245f87d6218983a40d90224038b7e1c48c0e3cd8115018c03e0109152189860e002892603d829601881b643290b60d181861e4815a067826e20193c21ac8745056c2e61c488ea1f5804e5f940f706b803e0109152189860e00289261f587ee21880f640d90220e1900e23a8712303804e045cd0e3798e8a1fd8c521cf93c103dc7d600f80424548626183800a24980f606d90ca42d97ce23a87120138de503dd64600f8042454862602ec03e0218b7e48c40631f09791010c0f611b81a2010813a11b800a249803e184806204582964e981520629b1a02e81ba29a93ca0568c9a06c415b00f822a3da411700f813240c406300282a2045917e0a8800a184804211b803e018983a02e4063635806102ec03e04c90d5018d8da06f81aa3da404311b81a2063813a11b800a249803e1848042018831602e8296054815901ec03e01e40bb0459025018c18e18480420028c3204e846e249803e23d81a602e8f9e067888e0a588da018815b0629b1a4f440430028bde04e846e249803e1fb815a0c581ba29a8b7e0108296054818a6c693ca07193cd06ec92600f81ba40d98be0a58f6d056c46e24981a602e90ca3e7829605481860629b1a1f0815902ed3a663588562e990223b1815e2a8879202e41a706d93a640d418f11b818e068d84218a418f0a8800a184811645f813a00d810d045c8da045985104cc00a04c81b105bdb5a432416b1889149056c7924f1415706c990e2e8968e31741332e6859a15e9705017c13a01740f71a899f1013cc0e01340bb64f8e8268340730a99435013c2e6333400b00285b600f804e48d405f29995ed013c07201788de013985901cc00a01788de6d698425059822549878600f9826189875a454813a01c929a3c592864988a661c480f501cc8ee00f87d601c8f5e06687120b98c166618d9901cc7d600f807209483123438d1a374922200f871257a8c1e499407323b803e408900e1c482e63059986575405f017807101ec2863c5405f00285c200f8ff600f805e01dc75a489405f002805e01d803e02e860e454813a01e40bb00f80ba0c8909901dc0760db99f1017c05e591803e3fd803e04c875a4a88f165b4929904cc07a00f81323cc407b094803e0c48d223a8923201e9185021c7fe37d8d22094803e4bd83120b9813a454860e069405f002875a6a6888a1f08a1216f859a5fb89f221386fa1c1805e23080861b08b4a56e94f501dc88a6a69a8261487ce4d68a125fb884e1be9a0a230820e6e4404f170800900bc136098400b0139bb6013861e00b800a3df802e0028f82301804e180861a3d59bd63c0404f034802f00f800a013861e237802e1f18f7100bc04e002802e23787c500bcbc2189914a184861e00f819a04e8c1623798426d6802e3ac8f5d013c04e6ed8076013803e4b0875a4a9815602d9039055c03e022994229a8c8a49c40770139bb601d870e06b4077013803e01d87624a84077013807602dc362680407700f807640d404f002804e180861a02d8f863d6931e3c140b700280b61d68f1502dc70e0028f25013c03e3c4800b00282b60028196186815204c93f202d800a0138602186914a055835e0c19129050d45a52a94e502dc04e00280b658a92ce58a81320d9888e0658602186927e054914a54290ee62f816e4b1868a6ad9a4247c40b7013917e1f5800a187860218692ce056927e4528d9a0d78c160b98d0e163844a4b1404f00285b2002861e04c917e0028196180861a05480b60508b7e0138169050c18e41640b7065800a186815204c917e0508196002861a054860206393f20d7868e02d9431063c19618681cd050cb7e452804f04d81c9002c0d2013888e00f8142002982233890de62f87aa4a5400b4b0800a4a98e86692835243798be4a587b65b492b5002d2c22df81324b0800a0d690de18382de454825a2fc4143013818e00f861218991522238ce260898421ea814262f82de5ec925d063c75a013803e07481320a88196471800a) (q (packedGroup 6 0x16c9195012c03e012804d00dc60200d907d013c02e0138086465404f00b8036013919616d80823b08f9a40582de03d404f00d800a013807a18386024548376033886e2438e125ba8a6a523407b013803600b800a01e80860dd83a5021c61a453407b00b80823f5403700f807a1808036021407b00d802e00a91ad00dc03e01086021839152301803629a80b100dc0421808036470404300b917100dc03630180421838602454804e22086b2047404f010804b180860e45480821808fd9010c02e16d919500dc03601280421838602454804e3c581024a7404f1808c062178d022df91c1010c04a00d8c0600b8042013818e3d44043301802e186917e217807a0a4834e5678d023848b7e5ba8042459407b2178c065678d023848b7e34490164599a6e6ec404b01e860e1809152012917d01ec036301802e01e926a0de96c501ec02e186917e3018a0e459959e0469bad013d00e4988f520949ac500dc5c200b85b600d860e454804e0209025013c60e454804b01e959d00dd00e498825219e96f900bc03e00a8036472803e00d96d600b804e43580e25e5402f00d804e00b82e6012886a6a48f6900bc13600b404f170802f00f802a013803e00d802e619907d00bc03e00a802e013c036472402f00f800a00d802e0e08fda21b890e38496ea523886e2438e0e4c188e602e8f3900bc03e00b8036037804e3f6852e21b890e38496ea5238a5638396fe47098ce1f28661013d74a01380363cc82e66a4404f5d28bde00d8c0e239802e3f6886e4d5890e2db8e0e38496fe5ba948e25b996e3ce8092489824221f975a22b8a5a1cb804e20887da31e8b862a88e6211c893e2aa9221037d5aa00dc14e173846e18a85b200d4043037948d00dc122303804221b890e38496ea00d8c4d046c3561a18119048c46e56a404300a8fee11b85ce0108629046c46e30a40df11b80dd010cc0e0b98fd221b8f3a5be996e34080923838e120918d965ba948e25b848617796722d78d9232d80422e1411700280c500bc00a460802e46340df046948500dc0363ce408700a91c900bc03e00a802e02180de186860204591a21868602171914e0a28e9e5d496fa3f5411745a85c2020901d037c02a00b808647280de1708132454828a3a797525be8fd9021c02e16d8085024cdc6243408700b918604885c23fd402f00a8086024802d02dc5b23e6402f021802e00a80b648b91863019202183818902dd2b649c90de18382de05a9151021c02e00a80b6045815a0219185056d86642a4117186811621a815a45841174c7916d02dc5ce00a802e6bb92365e5922d00bc02a045802e024c09218091a1024c61a18080920618c0646980b616c8fc9061c5b2407409318686020248c0606180b6457418745996fa5708289024c61a180916a020c07a5be402f045818602092023fd860e454813600b8f31020c092499860e0209151063d26a21a8d022db831a0de418b02d9151061c11600a80de21b8186062860e4548a625f8948d062cc0649a8a5e02c418749c81575be860e0558e11045d186462808721a8cf500ac03e04580861718029045c02a170811505bd97e396402b00a85b6021402b00291ba00a8ff505aca6204e879a47a402b48c800a00a8376045930621b890e38395fe05a920264c862e67f909905ac86e2438e125ba8d1238388e630393c26e6804d055d656454412321b8cf500ac02a0458bca5fb402b00a81162f298e2480402b3f6811615e85965aa859a28485962fe81562f288fe1f8975a20388ae22c96ca5358c9257786da38a80d21b583321dd95da00a81220498f39045c116470415b2438e125ba8dfa46141570b996fa3848d1260091b504dc59661b411700f811504cc60e465404b5208049045cbde0219175043c33e0d088420b6410338b8e123738a6a04d879e64980b103dd7ea38b40ef09c80d321e826502ec72e0134087021814d02dca6202cd13638b4087021918d022d4865384087021808246240874c78075020ce2e01ed6563844077002860246740735718d99017c87a1ad404338b82e63038e1234496ea0c28c4e00dc492159402f6698e1234496ea548400b01785b60179bb6002805e23d802e2378c1a18286221a88cd605a89225a58836178999d00bc05e16c805e0ad805e18681520108a9600295ae01c80363ec8eb600b8f8d00dc05e18681520108a96180917e00295ae01d8036452813a4fa4037010800a01795ae45f860201d861a0548a961a9914a399813a3b980363b8407743990ea65090b901cc05e186815201080762a5914a04e807101dd83a45f406300f9175017c06201786260028c1a2378155018c062170805d018c06201d405f01780d1018c06200f983a3f64063018964600f909901dc03e01d406300f8f3201896d204340630109185017c1ae01782de010803e018888e01e88de1898ce2452878604e830a3468dd246f8a661d287126d691b101ec06201799820438b7e218805e01080de29796d23158e8a) (packedGroup 6 0x3c240cf3e98faa6468f8902cc52618186ad029d9c2573409302986be01a8091029c14a0318996024404f16c8fd200a8906013809b21b827e34296f9024c4c213584562a2407f463809201f802a38b8e1234493c22398e0e303809a02c407f01f80cd024c06241e807f16c802a0b7806224188e601f8c0e532803a4d0837208481f6560942e1ce872633c407f02485b601f8fd65af9782384862e595914e14a80aa0ae407f3f585b65af80a64688e123858e060348a5e1e68046651807e39d40a716d91a501fcb6e21e807d024c02a16d803e45c8c0e5b5823e49584da21a8e2e62280b22dc900a0248cf65208e0e3848a6a091850e3658d125ba916235f855e029407f090807e20340d316b90f5033c06216d908902dc90e38390aa34e9215011c5b200a804624180620658ead011cf0a01185b616c918a044917e5678e12574918e5f38fd1011c5b602d80da16c917e46185ce01140bb00a89f9011d18a0118fd102dc5b645f80ce02e80b63cb85b2044917e5678e165dd80ea49f901a25e82fa0ab40b70188eda018811243085b642f8b7e61280b502ec5b203380de2418062044837202e40cf16c80e203480ce03d817e18b97823fc40f716d80ce45f80e25678e1257480f6404927a5f3927503dd17e03d927e011901903dd17e03ad59e38495d23f597ce46940cf03380e316c80da03480de05f862e5e08fd1037d17e16d996e4018d8e40040db0189075034c0d203691ad011d59e385977638495d23448e0e57f82de2178252612827e62383021fe8e7601140db03491a216c917e16d80d203680de46940472dd82aa64d80ea0119451037d59e383885e385977638495d234495fe0b78fd6094984a09f988e5cf83021fe8b760aa993603a87ae011c04632f8d86328856208e40db03380d316c80d245f99726198fed034d17e5678e12344806261e8f91033d07a018c05e01840c763184d5017c5b201740bb00a94c9026d34202e405f0038061010cc1a020400f16b8042017809a003961e044932e2db8bb645f8fee09487fe37d8cba44799923d340ab00a89460e78a7e4d4409b017804200a800e2a0932e026864a1619b7d026c042017800e34a89064cb8bb6410917e2db8a8214a802a16892ca40a8a462d48b4e1e189de24296ae385825238199c62fa8fe5017d14a010802a003811201782f61928c2605485f217d858615f8c6258883361c2405f010800e04485b600a805e0368c625a181521a6823d017c05e3f9400f003918d017cfc238b8e123448fd65758eb9003c5ae00a931a003404f02a8039003c04e3f480420338e2e38495d25f3917e003809a464802a1928c32079967a2da8586160845201785e5026ce1257497ce45f864a00a94260318e165dd911e3d3809a45840c7192802a0bd83560bb817605c827230e8586034400f0338fd201380de11b80c638b8e0e5bf98ce5e58e161929776173831600f8f0a19090f66648d9e3699836093824635a827a0a08446632800e05782e21c5812a03f40df0338fd238b8e1257497ce45f8e165dd8e06013864a21b80de38597763c290f6452809b02b983609e8099037cbc2192803600a82f60d597860bb8176210827a05c82722fb99560ac8c3a2778b6e02a857e270975a20390f268f806a5888d35033c5b646240c700a8a15026ce2633b8e12344812e6e884e263b81c1013c02a45c88e60b98c0e4d08fd25be8a223ce40434618042194817e02685b603187a616b900662d8e165dd804d031c09a1e989123848d1233640a70b993c23038c4e05885dd026c5ae0108fd2029809a194817e00a85b60318f223cb8dba079845215b96fa3858e0638495d23bb8f4a6468e7665197ce2ef82422db917e21e80d21f88e2a5ef816d031c0423f480a6026865205f886e33d8f49026c02a19485ae149835616d80c6037829a05f809a0339109037c02a194835616d829a149817e469809b36e81e653e9bd25e382ee5e2857e576809a250813e67984d5031c6520d5817e03191f65be8e16381865205f911a2258e7665195ca69882422db80d245f40c75be8e125ba8d1265b8c0e5c7917e313949e2db810e2c18af205e94ba37294c1029c5ae3f48f0a16d96fa3848042194817e00a835602980c646980ce43c965644940cf5be8e163818e7665182420948b6e45f80d269840c7010865200a835602982f20a683ba15d895241288ce5d740a76f480a659e409f00a828d021c00a4ce408300a966d01ec02a16a4077182810501cc00a558404f49495464464043461919216b85b6010404b13e8fb5010d18a5cf90f500ddb220eb829e632402f1ab802b002802e00a861e031402f00f803600a861e189915200b880a45f8072567403700a861e027402f00a861e1898fda5be8e123448d9a454402b463802e002802a47b803600b861a45280760b99bc500dc11600bc03e00a802e47285b200f802a010860200b815640e402f00b860e180803600f915100dd89a00f803600bc03e012802e)))) (q (q (packedGroup 6 0x38042461804a5cf90b1012d866402838e39d40434878bc2646918500dc15a495401f007804645f802205f862e58785b23f78322420401f0108021004c5ae43d800e00d8622004804a00d801223785b6003801e3c2809202b804e485805642a835e66a405718f95660c88d2e45f977661d8de1013cf0a00d801200780922378bc221c918613e89e634180c22219b5a639909d007c036004801e464404b14a8a82021932e3089541007c8de69f99a9004c5b616c8036188800e007852a2a0932e2db85a22ed99de4b2917e41080460428ade2d389de004924a01287fe5748e6e4908bc22fa404b2ed804616c8fdd004d61e004401f16d800e0078056013806a46085b6003806221b80b62f0804901acf3e01898663b5404f4858bc23cb920e02b8062026804d015c5b616c83c26718ff23ff806261980ce3eb401f00d862200785b616c900a01580ae492806202690b1015cf7601a8f81007c5b60f0817e3069a7e61886920208046015801d012c04a461406b3de99ca646404f42e804b21a89e639f923900dc02200d86aa00294c900dc5b64638036008800e012917219782e6002800e1ab835e02480ae621825245f8e8616986de4eb9976464404b3c3865e16c800a1ab835e3d18ebe3d38e4a3b54037008800e00d80aa0ae869667c403746180da01c4023460800e01f401f52880e2479400f00380d1004cfde5f69081003c04e0038012237836a5794013013800e16b8012168852600d8c2618180ba0128039004c5b20138606004977223888de318869600385ae037801e15f84aa01d401f45f85260079b060df83ae08780224ba80e9007c5260974013181804e0078c625dc9a3e12a97d6238800e0da8c2616b80ba16080de45f8526181804a041837e0eb80124b78ace04080e5012c0d6032982d007c0b2003c04e181800e1a4852a03e85862ec85ea4be9b7d003c5b616c92f20138c2616b800e23797720208b9216185a2007869666a401f5c390c660c88de5dc8b6e5f28c2618185f209588c643d8a5645f801e2219afd007c8de04188866d686ca3388ada1e186f22768bbe007804a04399ba613404b2188be65fd8e7a0948e563f8804a2c7401f3c897f60948eb9003c00e0138c2616b8082037400f16b800e168801e00dc6960979b064e0401f00385860138bb62db85b616c8c2660c860617c82f645f80f20118fde09480a6420400f0138c2616b860616295f631880820039b2a6c1837e0eb9b2200487824fb400f013800e1818c621a5808e15f825d003c04e3098e9a0138c26181801e0bd85f215f858216b803616c917e1628c6203f800e015cf1a13e91e1007c6060138c2600785b616c92f260c85ae0dc955e015809e01a85ea12a84ae01e97f202583b202889d21b340971f8887a20080966c380f65ce40970dc8f0a17b86de1b9947e1e8878d01ac582592405745f860616c8372013805631b97d6160857e13580c601a8ddd015c04e16c8606309801e16b8a8601585ea1d3857e04540570138a8616c837230980ba181801e16b84aa0458276008805602580463c6411745f83720459b060df83ae55680e9045c3725b3410704681065838325043cece40f8b123eb40ff04188c22b340fb18197726bd8c6103dc24a270408f01d84aa097404f023804e0d786061928e1a1ab408f16d804e0239baa45f809218185260da864e46380f603e99ee42240fb09f97aa46240f742c827e5ea91f9024c5b23f4408f16d85ae43d809201380fa024804e61f8696181808e15f97d65eb40e74ef93b61fc9371023c116013987e1aa80e602487ee0d985ae1a5810e03f80ae04683b26ca837e0eb89d22d580f60048916023411b04193920f1939d03fced209f908e1f080fe6de4117013987e0d98fd1043c6aa0d9869616b86065a99b0e68487c222180fe56e84c21358b5611588c22b841074ea960e54340ff18197ae27d8a0622d97d615c8165024c5ae43d987e013836616b809245f86aa3c280fe02b825204193aa0b19465041c4fa421991233f40ff013836616b809245f86aa18180fe04381066c183ae6c88e4e511410f16785a22698acd041d52a543960e0f393aa55a96a6684894d03fc04a3f840f74b492d9024c6aa1a5804e23d860621d88da16980f602485da0bf8191039c04e61f836616b86061a586aa30c98de325977a0078bd62f480e60ae8ab629c839e13585da0499a1245f80fe3ed8cfe41740ff49389c1039d87e1a598de2f58bbe1818c32325804e0d985ae1aa80fe0398eea3ed810657c917d041c10641a97fa41b410709f82de15a40e7637883e30c8c962f580fe2f4884e007977a1ea80e503fd5da2b585ea28b98a9039c91a22b88b65f59a3e059857e57687766c386fe2704097060959a17b408f03f89c24c3808e02580e5040c3de0fa9519013d1820189182013907503fdb0622e40f716785a215f97d65d640f301191e5007c01e005966103ad36203c83e20f7937d038c9e647840df01190fd036c4fa) (q (packedGroup 4 0x15c00628e808e0058a7a014802a0068076003400700a800e001899a16b8052017805a16880ee09a4007003802a001405300385ae0154007006800500dc986362401b41c800e006998e14f898600a8d89006c01a003898600a9555006c00e01a805200a86921aa907200685ea68f85865dc401b003801a15d8035016c99a01b8055004c01201e97d1002c8de003800a23d807e4288772016408f00c800d01dd49e0ce93e100dc03652640030008076558404b16b8049003c00e452408711b8145016c46e016408311b9621006c46e006407f11b8a4901ec46e4ca407711b8e2101cc46e5a1406b11b99e9018c46e4b5405f11b9611015c46e0e8405311b8a95013c46e2a6404b003859200385a200a80163189622012857e1688075012c00e1679612168940600a914a01280160198c62119917e01386aa377404f1b49462014847651787f254f404b0038591011d462014849251a957a1fc9589010c00e53a914900dd4ce17494ad008c14245f401f003940a452401356380be545400f16b80125d09182007800e01785b60088036448914641a4037007805e16d8022003910a4178e464474023007805e003802200d9215008c012008801e16c8046044805e) (packedGroup 3 0xa801200384da018839a14d8001004c02a00d801200340371a0800e01c802a0038036502401700a8015016c02a003813a016406700a9561016d98e50b405700a85f9014c02a010404f5a98085010c042558404b0808089010c04200a942d010c492009c02a563401f0198051002c36a00e400700186a2002801a00780061a8802628e800e266804a013402700186aa005c01a010400b1aa800700a800628e800e002804e266801a4c68075002c5b2002802a003800628e9756265899201c808253b8016009917e09d8ddd002c00628e808e00a85ae04485b25a980560028039))) (q (packedGroup 2 0x68011005c68200540276ed8059005c0160038066009803500ac00e0178696167803a010881245f400b083802a002404300a804500ec02a5f5403700a9515009c48e009401300a9ba6003400300a803600380026e9807a010400300d8012000802a003805600e81fa10685b20134003) (q (packedGroup 1 0xe800a16785a20c78021002c05a00285ae0018026005801215f800200b85a200a4013005800e004810a00c89460074013016800e006804a) (packedGroup 0 0xf9176004800e00180021a48051000c01600385ae017802615f8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19883 : (runProg 6 (evenMask 217) (s19883,get4 s19883 0) p19883).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s23667 : Store4 := (N (N (N (N (N (L 3589 99916 3589 3589) (L 8245948021818506 25005945886 8245948021818506 8245948021818506) (L 8670640303869078 25279152176 8670640303869078 8670640303869078) (lf 66976507)) (N (L 3938827 10877012555792 3938827 3938827) (L 49637029 48791610 49637029 49637029) (L 54887 31993683006 54887 54887) (lf 213273)) (N (L 19499129481 34124347416 19499129481 19499129481) (L 28641168005 17342305202234 28641168005 28641168005) (lf 120427) (lf 221525)) (N (L 49100435 45111324 49100435 49100435) (L 107089 12938356202504 107089 107089) (lf 15195755057) (lf 51191824))) (N (N (L 99987 66649155 99987 99987) (L 31856089771 16513910210590 31856089771 31856089771) (L 63003 64045172 63003 63003) (lf 17419646130396)) (N (L 6047408653 8947707548285968 6047408653 6047408653) (L 50161319 66123840 50161319 50161319) (lf 28627557) (lf 198949)) (N (L 23798817417 102424 23798817417 23798817417) (L 29180138181 15421642156096 29180138181 29180138181) (lf 121453) (lf 204131)) (N (L 25677872783 62971932 25677872783 25677872783) (L 32405562063 25537051656 32405562063 32405562063) (lf 32408720049) (lf 30107549720))) (N (N (L 39131781 34142485568 39131781 39131781) (L 90673 66123816 90673 90673) (L 24422989 23665860646 24422989 24422989) (lf 197891)) (N (L 23122482308 32250060816 23122482308 23122482308) (L 8809174868251802 28508203086 8809174868251802 8809174868251802) (lf 64342725) (lf 203057)) (N (L 11416119813 27669331992 11416119813 11416119813) (L 20748875 16522791673952 20748875 20748875) (lf 32408717997) (lf 213361)) (N (L 85667 32241647644 85667 85667) (L 124627 8314800625960972 124627 124627) (lf 16271067733) (lf 28496930844))) (N (N (L 52252295 16522790363232 52252295 52252295) (L 46487696 17486992433192 46487696 46487696) (L 130783 27963465776 130783 130783) (lf 203021)) (N (L 14177456430726 16519555768336 14177456430726 14177456430726) (L 42966744112 66123896 42966744112 42966744112) (lf 60657319) (lf 198981)) (N (L 77447 17486992433176 77447 77447) (L 5984586549879670796 55396388 5984586549879670796 5984586549879670796) (lf 34288819943) (lf 212349)) (N (L 14105727527 34124371996 14105727527 14105727527) (L 61011 31980575756 61011 61011) (lf 66973427) (lf 21237876254)))) (N (N (N (L 69253 62971939 69253 69253) (L 6588487181 28495620126 6588487181 6588487181) (L 31769177 46219312 31769177 31769177) (lf 66975475)) (N (L 37558923 12801165244432 37558923 37558923) (L 84629 30113579066 84629 84629) (L 120549 8390126299830352 120549 120549) (lf 211229)) (N (L 21647138441 26884979736 21647138441 21647138441) (L 15696546595972 52490304 15696546595972 15696546595972) (lf 29152811) (lf 218459)) (N (L 9998687764228108 14179318126620 9998687764228108 9998687764228108) (L 15192072783 12941309003784 15192072783 15192072783) (lf 15195218481) (lf 17343518406672))) (N (N (L 9703941 14594750326842 9703941 9703941) (L 25413638821 15414400696350 25413638821 25413638821) (L 113307 22323153956 113307 113307) (lf 8918858818762940)) (N (L 4829408839209325572 19347296272 4829408839209325572 4829408839209325572) (L 11056284949046298 58822752 11056284949046298 11056284949046298) (lf 28625477) (lf 208165)) (N (L 6203464102779016 58769432 6203464102779016 6203464102779016) (L 29178038921 16522768597056 29178038921 29178038921) (lf 16806894157) (lf 201065)) (N (L 7824008820894862 24981304348 7824008820894862 7824008820894862) (L 30253879953 6202226456402956 30253879953 30253879953) (lf 16593399697584) (lf 33874049048))) (N (N (L 51718789 32264783472 51718789 51718789) (L 15183667757 17479744648232 15183667757 15183667757) (L 24418845 12942928535594 24418845 24418845) (lf 206083)) (N (L 10611335695 12801166832656 10611335695 10611335695) (L 66419373 30120394836 66419373 66419373) (lf 118375) (lf 205107)) (N (L 55913093 33855406104 55913093 55913093) (L 16108059722890 15421648453716 16108059722890 16108059722890) (lf 16524545476780) (lf 202101)) (N (L 5263725831013024772 52467740 5263725831013024772 5263725831013024772) (L 6128983214411523140 8315212942824460 6128983214411523140 6128983214411523140) (lf 64349909) (lf 51179548))) (N (N (L 3359904261 17484863044704 3359904261 3359904261) (L 32258742416 45127724 32258742416 32258742416) (L 24202299619416 8390122004863024 24202299619416 24202299619416) (lf 200975)) (N (L 6581132813 16512033284112 6581132813 6581132813) (L 42966744112 24984453178 42966744112 42966744112) (lf 16270021161) (lf 209221)) (N (L 19253271209992 21223193628 19253271209992 19253271209992) (L 6020121941324106766 96339 6020121941324106766 6020121941324106766) (lf 34288291535) (lf 219517)) (N (L 14103628297 17483234322460 14103628297 14103628297) (L 60951 23659569166 60951 60951) (lf 126695) (lf 17480961031198)))) (N (N (N (L 99973 83576 99973 99973) (L 14641550861 33864349726 14641550861 14641550861) (L 56994505 96416 56994505 56994505) (lf 65918651)) (N (L 44899979 14175560022032 44899979 44899979) (L 64309909 34140126266 64309909 64309909) (lf 120551) (lf 218397)) (N (L 28093784719 17475986537496 28093784719 28093784719) (L 60661447 30089975872 60661447 60661447) (lf 65919723) (lf 213345)) (N (L 81439 17477865592860 81439 81439) (L 13040392721 12941577440264 13040392721 13040392721) (lf 12955629021863984) (lf 26213891096))) (N (N (L 18094597 17343529416762 18094597 18094597) (L 31856089741 48788520 31856089741 31856089741) (L 104091 12942926962724 104091 104091) (lf 13449173917023294)) (N (L 4830535840238408708 6556132301101072 4830535840238408708 4830535840238408708) (L 25685227163 66687102 25685227163 25685227163) (lf 26511909) (lf 208167)) (N (L 47000211 66649112 47000211 47000211) (L 31327621769 17486992433216 31327621769 31327621769) (lf 16805829165) (lf 199021)) (N (L 58802846 15418152481820 58802846 58802846) (L 15421268398224 19900934156 15421268398224 15421268398224) (lf 16593130201264) (lf 83484))) (N (N (L 3936775 32263430220 3936775 3936775) (L 15179469329 34124365864 15179469329 15179469329) (L 66435797 49370154 66435797 66435797) (lf 222127)) (N (L 27821153931 8949631693648912 27821153931 27821153931) (L 17062723131 34146942036 17062723131 17062723131) (lf 62771943) (lf 209815)) (N (L 8139287 34124371992 8139287 8139287) (L 14649955853 28369295372 14649955853 14649955853) (lf 122479) (lf 213369)) (N (L 60119717 52490268 60119717 60119717) (L 8600134121530564 23659044876 8600134121530564 8600134121530564) (lf 64342741) (lf 41436702))) (N (N (L 9291426235945476 34142485624 9291426235945476 9291426235945476) (L 10774259677545490 32257400876 10774259677545490 10774259677545490) (L 30255981217 49374258 30255981217 30255981217) (lf 211217)) (N (L 10884489743 24979716120 10884489743 10884489743) (L 38467 24995987514 38467 38467) (lf 32407670473) (lf 210255)) (N (L 7616011 17475986537500 7616011 7616011) (L 32132931215 16797532743742 32132931215 32132931215) (lf 17487022118094) (lf 213375)) (N (L 10492233063875594 17486992433180 10492233063875594 10492233063875594) (L 126681 42018836 126681 126681) (lf 25854794584152) (lf 26217584684)))) (N (N (N (L 75403 66143868 75403 75403) (L 14641547789 8457052359783454 14641547789 14641547789) (L 47643 16386415975528 47643 47643) (lf 26130210412636)) (N (L 7118946179815563 17474107488272 7118946179815563 7118946179815563) (L 97943 55617600 97943 97943) (lf 120515) (lf 215327)) (N (L 28089588361 15416273426456 28089588361 28089588361) (L 31325523653 34124372032 31325523653 31325523653) (lf 62772939) (lf 220075)) (N (L 10069198377856014 38940 10069198377856014 10069198377856014) (L 11829658509416464 8174887233413128 11829658509416464 11829658509416464) (lf 32409244369) (lf 26221245464))) (N (N (L 37032581 30107549760 37032581 37032581) (L 8315629705185420 55617576 8315629705185420 8315629705185420) (L 25475669 15968194580516 25475669 25475669) (lf 17557085600958)) (N (L 11839114384516 52502544 11839114384516 11839114384516) (L 8809175004832938 62971980 8809175004832938 8809175004832938) (lf 61196965) (lf 207147)) (N (L 11416119827 16517668303896 11416119827 11416119827) (L 8177095005538440 27701320780 8177095005538440 8177095005538440) (lf 34020383467) (lf 209261)) (N (L 20003 52461596 20003 20003) (L 43603 42014732 43603 43603) (lf 16808995443) (lf 52512284))) (N (N (L 39654023 16521179750484 39654023 39654023) (L 10703752284622864 16522768597032 10703752284622864 10703752284622864) (L 65119 26352846896 65119 65119) (lf 206089)) (N (L 10877042234502 16512031162384 10877042234502 10877042234502) (L 66944699 34150087776 66944699 66944699) (lf 64872167) (lf 217409)) (N (L 41758355 16522768597016 41758355 41758355) (L 14649952781 82003 14649952781 14649952781) (lf 12886153900119142) (lf 221561)) (N (L 6587436581 28476217372 6587436581 6587436581) (L 8600133718083732 26343409676 8600133718083732 8600133718083732) (lf 33354359) (lf 26886355998))) (N (N (L 26879528068 19347288080 26879528068 26879528068) (L 49112723 12804928074796 49112723 49112723) (L 15491736379552 60913768 15491736379552 15491736379552) (lf 198933)) (N (L 10884489737 28476192792 10884489737 10884489737) (L 100933 15418152491066 100933 100933) (lf 16524007557320) (lf 211285)) (N (L 15482395 19943452 15482395 15482395) (L 7825252091006094 5005819820644360 7825252091006094 7825252091006094) (lf 15195757161) (lf 221567)) (N (L 31590275755 21237878814 31590275755 31590275755) (L 114375 32787982356 114375 114375) (lf 32831083) (lf 83520))))) (N (N (N (N (L 5637 54101582 5637 5637) (L 16105366963338 41451550 16105366963338 16105366963338) (L 25473621 15966582919216 25473621 25473621) (lf 66451187)) (N (L 11278859 19337852944 11278859 11278859) (L 96933 52524090 96933 96933) (L 58987 31995255876 58987 58987) (lf 214297)) (N (L 21647138445 41434136 21647138445 21647138445) (L 15696547384002 27701320768 15696547384002 15696547384002) (lf 29153899) (lf 214359)) (N (L 49100427 12804923349020 49100427 49100427) (L 13040393805 19899885576 13040393805 13040393805) (lf 15195742769) (lf 26210238480))) (N (N (L 6836920372497540 66684542 6836920372497540 6836920372497540) (L 23264578189 17338547077150 23264578189 23264578189) (L 6237280849675981850 6203878945082404 6237280849675981850 6237280849675981850) (lf 17419646130364)) (N (L 10342375949 37769232 10342375949 10342375949) (L 16930539392150 66649152 16930539392150 16930539392150) (lf 27576901) (lf 199973)) (N (L 28093784713 38936 28093784713 28093784713) (L 31327621829 16521157978176 31327621829 31327621829) (lf 16806894187) (lf 207203)) (N (L 7821947101064334 61468 7821947101064334 7821947101064334) (L 30253883025 26342361096 30253883025 30253883025) (lf 32408707761) (lf 30115938328))) (N (N (L 43326085 52467747 43326085 43326085) (L 8737020457 66649128 8737020457 8737020457) (L 32815701 15968195104806 32815701 32815701) (lf 201987)) (N (L 23123270276 37810192 23123270276 23123270276) (L 49641133 30118821966 49641133 49641133) (lf 64342693) (lf 207153)) (N (L 9716662359303172 28476211224 9716662359303172 9716662359303172) (L 20223499 17486992433228 20223499 20223499) (lf 34020383405) (lf 216433)) (N (L 87715 31490076 87715 87715) (L 108179 22048425996 108179 108179) (lf 13097123365570644) (lf 28505319452))) (N (N (L 70153 30115950688 70153 70153) (L 63005356 25009615916 63005356 63005356) (L 114335 8319478382252080 114335 114335) (lf 206093)) (N (L 14177456166022 17481628449808 14177456166022 14177456166022) (L 42966744112 66649208 42966744112 42966744112) (lf 119401) (lf 200005)) (N (L 19244814706696 33855434776 19244814706696 19244814706696) (L 106063 58542116 106063 106063) (lf 32409243343) (lf 213919)) (N (L 14103629321 16520352668700 14103629321 14103629321) (L 42519 32785885196 42519 42519) (lf 126707) (lf 21237892638)))) (N (N (N (L 71301 62971971 71301 71301) (L 14642600491 30106239006 14642600491 14642600491) (L 25473561 46743602 25473561 25473561) (lf 66975467)) (N (L 40704651 19344144400 40704651 40704651) (L 125605 32261070906 125605 125605) (L 124645 8390129521055848 124645 124645) (lf 212253)) (N (L 23794622089 14589757504536 23794622089 23794622089) (L 54366919 33875359808 54366919 54366919) (lf 32298539) (lf 221531)) (N (L 19528687039508 14591636559900 19528687039508 19528687039508) (L 13040393745 8174062599686152 13040393745 13040393745) (lf 15194169905) (lf 17480957361168))) (N (N (L 18092549 15418152481827 18092549 18092549) (L 23801973389 16513912332318 23801973389 23801973389) (L 128723 6204153822991396 128723 128723) (lf 17418838718652)) (N (L 4830534739116168196 16512031150096 4830534739116168196 4830534739116168196) (L 11056284949042202 63017072 11056284949042202 11056284949042202) (lf 28625445) (lf 197927)) (N (L 7329364009621640 62971928 7329364009621640 7329364009621640) (L 31325522569 17484844941376 31325522569 31325522569) (lf 16806894125) (lf 202089)) (N (L 7824008685366414 26892334108 7824008685366414 7824008685366414) (L 32401363601 12938357251084 32401363601 32401363601) (lf 8495820645179568) (lf 34142485528))) (N (N (L 51726981 34143831678 51726981 51726981) (L 15179471377 19955752 15179471377 15179471377) (L 32815645 8315629286219818 32815645 32815645) (lf 207763)) (N (L 9501844199707654 13768897623056 9501844199707654 9501844199707654) (L 33872508076 32267886676 33872508076 33872508076) (lf 29151847) (lf 207155)) (N (L 28493292676 34124365848 28493292676 28493292676) (L 10891859525 8882982927523924 10891859525 10891859525) (lf 17349582640300) (lf 207221)) (N (L 10280713976038404 27701320732 10280713976038404 10280713976038404) (L 6128138514200037396 12942920671244 6128138514200037396 6128138514200037396) (lf 34021427925) (lf 33874049052))) (N (N (L 5509489161 32263434352 5509489161 5509489161) (L 91699 27693980716 91699 91699) (L 24202299619408 31721576496 24202299619408 24202299619408) (lf 203023)) (N (L 10876100109 8953342545420304 10876100109 10876100109) (L 83919408 14593515618362 83919408 83919408) (lf 12674635349150820) (lf 212301)) (N (L 79387 26884979740 79387 79387) (L 6020685853485732878 108220 6020685853485732878 6020685853485732878) (lf 8953355324476622) (lf 221565)) (N (L 14105727497 17484844941340 14105727497 14105727497) (L 6165082517612825622 49355790 6165082517612825622 6165082517612825622) (lf 13237654830239832) (lf 32241649192)))) (N (N (N (L 71303 61507 71303 71303) (L 6588484109 34132786206 6588484109 6588484109) (L 59093705 49889342 59093705 59093705) (lf 129661)) (N (L 53288587 16512031143952 53288587 53288587) (L 16792832002196 102464 16792832002196 16792832002196) (lf 124647) (lf 220445)) (N (L 28097979023 20504 28097979023 28097979023) (L 54365831 32241653824 54365831 54365831) (lf 62248651) (lf 215393)) (N (L 10069194215795726 48788508 10069194215795726 10069194215795726) (L 15187876369 8174200038640648 15187876369 15187876369) (lf 32409246441) (lf 17944))) (N (N (L 9710085 17480968371258 9710085 9710085) (L 31855037069 32808 31855037069 31855037069) (L 128667 8174890991509540 128667 128667) (lf 13449173914926142)) (N (L 4830535840239196676 8948669620967440 4830535840239196676 4830535840239196676) (L 25416259227 54041676 25416259227 25416259227) (lf 62247653) (lf 197931)) (N (L 7400970914441363 24981304344 7400970914441363 7400970914441363) (L 31329718921 33855434816 31329718921 31329718921) (lf 6561611630829422668) (lf 200045)) (N (L 30107057296 16517668303900 30107057296 30107057296) (L 16520780026000 25274947596 16520780026000 16520780026000) (lf 30729779) (lf 99868))) (N (N (L 10228231 51179596 10228231 10228231) (L 15183667729 32264740904 15183667729 15183667729) (L 33881701076 16243075635248 33881701076 33881701076) (lf 198921)) (N (L 21378702983 26881327120 21378702983 21378702983) (L 17062723103 32271032416 17062723103 17062723103) (lf 64869095) (lf 211265)) (N (L 6565383 17482429013016 6565383 6565383) (L 14651005509 16236615345676 14651005509 14651005509) (lf 17075330663) (lf 214393)) (N (L 15691169481860 33875359772 15691169481860 15691169481860) (L 7755433910044820 23927481356 7755433910044820 7755433910044820) (lf 17350255036628) (lf 42810398))) (N (N (L 19363335300 17488621141116 19363335300 19363335300) (L 95923 45150252 95923 95923) (L 15491736383696 49903678 15491736383696 15491736383696) (lf 213265)) (N (L 6581131785 16791576 6581131785 6581131785) (L 101059 17479744651322 101059 101059) (lf 32407669449) (lf 216399)) (N (L 15481371 20508 15481371 15481371) (L 32132404879 58555454 32132404879 32132404879) (lf 17487022116046) (lf 215423)) (N (L 5372024290913567754 33855434780 5372024290913567754 5372024290913567754) (L 111255 23661142036 111255 111255) (lf 25854794059864) (lf 48788515)))) (N (N (N (L 83595 66160252 83595 83595) (L 23801976485 26884997150 23801976485 23801976485) (L 42523 60899432 42523 42523) (lf 13378667733375068)) (N (L 72205 21244165136 72205 72205) (L 126655 58769472 126655 126655) (lf 120483) (lf 217375)) (N (L 23798817421 17477865592856 23798817421 23798817421) (L 27030030985 16520352668736 27030030985 27030030985) (lf 62772907) (lf 221537)) (N (L 21650814607 54041628 21650814607 21650814607) (L 30253883081 23657996296 30253883081 30253883081) (lf 32409244337) (lf 52528664))) (N (N (L 39129733 30115938368 39129733 39129733) (L 8316454742348940 58769448 8316454742348940 8316454742348940) (L 25475661 16243072489508 25475661 25475661) (lf 17557083503806)) (N (L 19364385924 37787664 19364385924 19364385924) (L 8809175004832922 61516 8809175004832922 8809175004832922) (lf 64346853) (lf 208171)) (N (L 3898878469 17479744648216 3898878469 3898878469) (L 8177644761352328 32264740940 8177644761352328 8177644761352328) (lf 32408721069) (lf 197999)) (N (L 22051 19955740 22051 22051) (L 42563 5992632050796556 42563 42563) (lf 16271074901) (lf 52528668))) (N (N (L 43848327 28505337940 43848327 43848327) (L 10703754299201552 17347405463592 10703754299201552 10703754299201552) (L 48671 8177091625394224 48671 48671) (lf 208137)) (N (L 7258857692533894 17474107506704 7258857692533894 7258857692533894) (L 34275686047 62976112 34275686047 34275686047) (lf 62770887) (lf 219457)) (N (L 77459 30096277528 77459 77459) (L 5984586550283113540 114336 5984586550283113540 5984586550283113540) (lf 12885191691914318) (lf 199555)) (N (L 5513169417 32241653788 5513169417 5513169417) (L 61017 8317824282959884 61017 61017) (lf 31780455) (lf 14594742986782))) (N (N (L 26881364614 15412515319824 26881364614 26881364614) (L 63796915 17477865609260 63796915 63796915) (L 15491735330976 61962348 15491735330976 15491735330976) (lf 202005)) (N (L 9573450028423176 30089951256 9573450028423176 9573450028423176) (L 11406618723124228 8951011720338490 11406618723124228 11406618723124228) (lf 31333140680) (lf 212309)) (N (L 41760403 27669319708 41760403 41760403) (L 8389164252632206 6202088480577544 8389164252632206 8389164252632206) (lf 15195757137) (lf 26210218000)) (N (L 12804953031818 17475986542622 12804953031818 12804953031818) (L 126663 13078754262052 126663 126663) (lf 32831035) (lf 99904))))) (N (N (N (N (L 5639 55674452 5639 5639) (L 88621 52509726 88621 88621) (L 31765077 16241460828208 31765077 31765077) (lf 66451179)) (N (L 19667467 11839088900112 19667467 19667467) (L 96917 48797754 96917 96917) (L 6381115388755739682 8319482677219408 6381115388755739682 6381115388755739682) (lf 218393)) (N (L 23794622093 12803044293656 23794622093 23794622093) (L 14595424355460 30117249088 14595424355460 14595424355460) (lf 28628555) (lf 210267)) (N (L 12803069781130 26888656924 12803069781130 12803069781130) (L 15187877453 5851894024521736 15187877453 15187877453) (lf 15195230801) (lf 15419373043728))) (N (N (L 3412485 26892334115 3412485 3412485) (L 31855040165 16519559438366 31855040165 31855040165) (L 113355 12941584780324 113355 113355) (lf 17419646122172)) (N (L 10346570253 12801165250576 10346570253 10346570253) (L 95803 102476 95803 95803) (lf 27576869) (lf 202021)) (N (L 28097979017 54041624 28097979017 28097979017) (L 28104297097 17345794844736 28104297097 28104297097) (lf 16805844525) (lf 209251)) (N (L 7824008820896918 66123804 7824008820896918 7824008820896918) (L 32401366673 27952979976 32401366673 32401366673) (lf 32407659185) (lf 32263430168))) (N (N (L 51714693 28506687060 51714693 51714693) (L 6588486161 24981304360 6588486161 6588486161) (L 24422941 49368102 24422941 24422941) (lf 203659)) (N (L 73231 33860679696 73231 73231) (L 66419387 54063182 66419387 66419387) (lf 60132005) (lf 197939)) (N (L 9716662896174084 32241647640 9716662896174084 9716662896174084) (L 61710027 7895895551027278 61710027 61710027) (lf 34019330733) (lf 218023)) (N (L 91811 33855406108 91811 91811) (L 109141 6204150601765900 109141 109141) (lf 34021435093) (lf 30115938332))) (N (N (L 3359904263 17347424090208 3359904263 3359904263) (L 32258742416 45121580 32258742416 32258742416) (L 115297 8389847126954032 115297 115297) (lf 208141)) (N (L 74257 19358849040 74257 74257) (L 83919422 34157427836 83919422 83919422) (lf 16270021223) (lf 202053)) (N (L 19253271211028 17488603052056 19253271211028 19253271211028) (L 14919441935 28369313840 14919441935 14919441935) (lf 34288819919) (lf 215421)) (N (L 6587435529 27680349212 6587435529 6587435529) (L 60999 42015758 60999 60999) (lf 66973415) (lf 26213937182)))) (N (N (N (L 75397 63014512 75397 75397) (L 6051088909 32253730846 6051088909 6051088909) (L 31765017 31724748908 31765017 31765017) (lf 66975419)) (N (L 44898955 26881308688 44898955 44898955) (L 125589 48820282 125589 125589) (L 117443 32811051116 117443 117443) (lf 215325)) (N (L 28089589385 15414394371096 28089589385 28089589385) (L 60658375 34143796288 60658375 60658375) (lf 28087851) (lf 207763)) (N (L 19528687039500 16515789248540 19528687039500 19528687039500) (L 15187877393 22047377416 15187877393 15187877393) (lf 12955629021876304) (lf 51132440))) (N (N (L 5511685 15419384053818 5511685 5511685) (L 31856089765 17338547105822 31856089765 31856089765) (L 108187 12942121653284 108187 108187) (lf 130687)) (N (L 4830535838627795972 19358830608 4830535838627795972 4830535838627795972) (L 11056284544029722 102520 11056284544029722 11056284544029722) (lf 30722629) (lf 200999)) (N (L 7330463521249416 61464 7330463521249416 7330463521249416) (L 31329723081 32243769408 31329723081 31329723081) (lf 15195216429) (lf 207209)) (N (L 30241275537 24984450076 30241275537 30241275537) (L 32405562001 7328126371634188 32405562001 32405562001) (lf 16593399685296) (lf 26213891100))) (N (N (L 6907426824589445 28505319500 6907426824589445 6907426824589445) (L 8737018385 30089969704 8737018385 8737018385) (L 59095765 23666909226 59095765 59095765) (lf 208131)) (N (L 9505142734590982 12801169978384 9505142734590982 9505142734590982) (L 97855 55636052 97855 97855) (lf 27577895) (lf 208179)) (N (L 77335 30117249048 77335 77335) (L 10891859469 55382024 10891859469 10891859469) (lf 17349179197612) (lf 203659)) (N (L 10280714512909316 28506630172 10280714512909316 10280714512909316) (L 6128983214411523092 7330462833860620 6128983214411523092 6128983214411523092) (lf 66448101) (lf 34124351004))) (N (N (L 9291425160367108 17487010528368 9291425160367108 9291425160367108) (L 21035957896210 28499290156 21035957896210 21035957896210) (L 24202299617360 31990012976 24202299617360 24202299617360) (lf 206095)) (N (L 6581132809 23096997912 6581132809 6581132809) (L 35395 15418152484922 35395 35395) (lf 6489413298765219880) (lf 216397)) (N (L 8141339 21226339356 8141339 8141339) (L 6020685853485730830 96351 6020685853485730830 6020685853485730830) (lf 17487022118118) (lf 210303)) (N (L 87595 32243769372 87595 87595) (L 111315 27954552846 111315 111315) (lf 25854794590312) (lf 45111331)))) (N (N (N (L 75399 99960 75399 75399) (L 14642600485 12803045880862 14642600485 14642600485) (L 47691 54607952 47691 47691) (lf 26130210416748)) (N (L 44906123 19358824464 44906123 44906123) (L 91815 38976 91815 91815) (lf 118467) (lf 210207)) (N (L 21647137417 33855393816 21647137417 21647137417) (L 8106588688450694 31496256 8106588688450694 8106588688450694) (lf 62248619) (lf 217441)) (N (L 10069198377858070 32796 10069198377858070 10069198377858070) (L 15192072721 22315813896 15192072721 15192072721) (lf 32409246417) (lf 34328))) (N (N (L 18098693 52528704 18098693 18098693) (L 6626779844921484 102440 6626779844921484 6626779844921484) (L 8811378329097370 8315628480913444 8811378329097370 8811378329097370) (lf 13449173378055230)) (N (L 23257750155 25002275856 23257750155 23257750155) (L 33738290859 55617612 33738290859 33738290859) (lf 64344805) (lf 199979)) (N (L 76309 26892334104 76309 76309) (L 8177645701663940 34124394560 8177645701663940 8177645701663940) (lf 6561189211801688108) (lf 203117)) (N (L 58802832 17342305170460 58802832 58802832) (L 16522794081424 13078212148236 16522794081424 16522794081424) (lf 8813030826419378) (lf 26221245468))) (N (N (L 10231303 33874049100 10231303 10231303) (L 10700453749739536 32241653800 10700453749739536 10700453749739536) (L 49759 49373232 49759 49759) (lf 200969)) (N (L 27824824975 19347308560 27824824975 27824824975) (L 17062196767 58781792 17062196767 17062196767) (lf 61198023) (lf 213313)) (N (L 8138259 15421642156056 8138259 8138259) (L 10891856397 15349983509524 10891856397 10891856397) (lf 17075330639) (lf 215971)) (N (L 10351220159693830 34143796252 10351220159693830 10351220159693830) (L 8600134121530516 16243066198028 8600134121530516 8600134121530516) (lf 126583) (lf 41453086))) (N (N (L 13763258682500 19334705168 13763258682500 13763258682500) (L 91795 33868019756 91795 91795) (L 7931769028452512 51476548 7931769028452512 7931769028452512) (lf 216337)) (N (L 10876099081 52443160 10876099081 10876099081) (L 102083 15420055142458 102083 102083) (lf 16524007557320) (lf 201041)) (N (L 8140307 24979722268 8140307 8140307) (L 32132402831 60925544 32132402831 32132402831) (lf 17486886587598) (lf 217471)) (N (L 10492234942923786 17488603052060 10492234942923786 10492234942923786) (L 108231 49358868 108231 108231) (lf 128635) (lf 48842298)))) (N (N (N (L 99979 66649123 99979 99979) (L 25413638827 21226356766 25413638827 25413638827) (L 63051 16386952846444 63051 63051) (lf 26130208839772)) (N (L 3896777227 10877021469712 3896777227 3896777227) (L 85655 62971968 85655 85655) (lf 124611) (lf 218399)) (N (L 28093784717 48788504 28093784717 28093784717) (L 28104298121 27680349248 28104298121 28104298121) (lf 65918635) (lf 197987)) (N (L 25677872795 55617564 25677872795 25677872795) (L 32401366729 15968187240456 32401366729 32401366729) (lf 32409232049) (lf 51157016))) (N (N (L 43324037 32263430208 43324037 43324037) (L 8316454338906252 62971944 8316454338906252 8316454338906252) (L 32817757 49367076 32817757 32817757) (lf 17556546632894)) (N (L 11839114384516 28491950096 11839114384516 11839114384516) (L 8809175004828826 66123852 8809175004828826 8809175004828826) (lf 62245573) (lf 198961)) (N (L 11416121877 52461592 11416121877 11416121877) (L 8177645701663880 16520375754830 8177645701663880 8177645701663880) (lf 34019333805) (lf 209263)) (N (L 26147 27669331996 26147 26147) (L 109267 6203738284902412 109267 109267) (lf 16808995429) (lf 19940892))) (N (N (L 43851399 17345813477460 43851399 43851399) (L 5480322201191206928 32243769384 5480322201191206928 5480322201191206928) (L 115423 8317829114798128 115423 115423) (lf 198925)) (N (L 14175577117830 26881333264 14175577117830 14175577117830) (L 66944671 33885845616 66944671 66944671) (lf 62770855) (lf 220481)) (N (L 41758343 17484844941336 41758343 41758343) (L 5984022775292528652 28369307684 5984022775292528652 5984022775292528652) (lf 34288819947) (lf 201607)) (N (L 14103629349 31496220 14103629349 14103629349) (L 45591 27954028556 45591 45591) (lf 33353331) (lf 15419376713758))) (N (N (L 26881364612 16512031141904 26881364612 26881364612) (L 96947 8952246791880748 96947 96947) (L 52837 62486638 52837 52837) (lf 206101)) (N (L 9575649051678728 32241629208 9575649051678728 9575649051678728) (L 11406619796866052 8459667458015290 11406619796866052 11406619796866052) (lf 32273452232) (lf 214357)) (N (L 41760395 33855393820 41760395 41760395) (L 8389164252630158 12938087766024 8389164252630158 8389164252630158) (lf 15195757105) (lf 26210220048)) (N (L 16105367230114 23126890526 16105367230114 16105367230114) (L 102039 43073572 102039 102039) (lf 33355371) (lf 102595))))) (N (N (N (N (L 4650039322884967428 58820192 4650039322884967428 4650039322884967428) (L 6588487205 41457694 6588487205 6588487205) (L 23374361 16378899782704 23374361 23374361) (lf 66451131)) (N (L 11279883 37763088 11279883 11279883) (L 125629 28502960186 125629 125629) (L 118501 8389851421921360 118501 118501) (lf 220441)) (N (L 28089589389 21223193624 28089589389 28089589389) (L 15694935983236 32264740928 15694935983236 15694935983236) (lf 28628523) (lf 212315)) (N (L 19520230533132 23105394716 19520230533132 19520230533132) (L 10892384785 6203737748031496 10892384785 10892384785) (lf 15195230769) (lf 16518884679696))) (N (N (L 5509637 26894758970 5509637 5509637) (L 31855040141 17481632119838 31855040141 31855040141) (L 128733 8174203796737060 128733 128733) (lf 17419644025020)) (N (L 10346576397 19344150544 10346576397 10346576397) (L 8471209515 55677012 8471209515 8471209515) (lf 30726757) (lf 207141)) (N (L 28097987217 55617560 28097987217 28097987217) (L 31329718981 17483234322496 31329718981 31329718981) (lf 16806894181) (lf 199017)) (N (L 7824008820896910 66649116 7824008820896910 7824008820896910) (L 32405562057 32784836616 32405562057 32405562057) (lf 16593399697616) (lf 51179544))) (N (N (L 43330181 32264767088 43330181 43330181) (L 8737020433 24995984424 8737020433 8737020433) (L 32815693 25544916006 32815693 32815693) (lf 205711)) (N (L 4165213707 34129116176 4165213707 4165213707) (L 34006726317 33876932686 34006726317 34006726317) (lf 8601235784829092) (lf 202035)) (N (L 55913107 31490072 55913107 55913107) (L 54367883 8951426721556558 54367883 54367883) (lf 17349582640356) (lf 219505)) (N (L 10276865685341188 34124365852 10276865685341188 10276865685341188) (L 15725791765 12942115361804 15725791765 15725791765) (lf 66448115) (lf 32263430172))) (N (N (L 5509485063 17484844941379 5509485063 5509485063) (L 63005328 52516908 63005328 63005328) (L 12391577405141072 31184703536 12391577405141072 12391577405141072) (lf 197903)) (N (L 2285640201 8952243033784336 2285640201 2285640201) (L 42966744112 26892337210 42966744112 42966744112) (lf 16270021221) (lf 206149)) (N (L 19253271211016 41434140 19253271211016 19253271211016) (L 6020685853485732934 15349991373874 6020685853485732934 6020685853485732934) (lf 34288293583) (lf 217469)) (N (L 14105727525 17482429013020 14105727525 14105727525) (L 36375 7330463102296078 36375 36375) (lf 130807) (lf 17475986540062)))) (N (N (N (L 83589 61475 83589 83589) (L 14641550885 41480222 14641550885 14641550885) (L 59093717 32798490740 59093717 59093717) (lf 65922747)) (N (L 53287563 19347290128 53287563 53287563) (L 49629845 33871689786 49629845 49629845) (L 117411 32811575406 117411 117411) (lf 217373)) (N (L 23798817423 16513910193176 23798817423 23798817423) (L 52792967 28476217408 52792967 52792967) (lf 62773995) (lf 211297)) (N (L 19528687036428 23116929052 19528687036428 19528687036428) (L 15192072781 6203875186985992 15192072781 15192072781) (lf 12955629021876272) (lf 21918923800))) (N (N (L 9705989 16518895689786 9705989 9705989) (L 25413638797 45111336 25413638797 25413638797) (L 128715 8315216164049956 128715 128715) (lf 13449173917031518)) (N (L 4830535840239196682 23123220496 4830535840239196682 4830535840239196682) (L 25685227179 66162812 25685227179 25685227179) (lf 30722597) (lf 202023)) (N (L 13380115 66123800 13380115 13380115) (L 29180138121 17349552955456 29180138121 29180138121) (lf 16805841453) (lf 209257)) (N (L 42286224 14181197181980 42286224 42286224) (L 16522794081480 19095624716 16522794081480 16522794081480) (lf 16593398636720) (lf 26217568284))) (N (N (L 69127 30115938380 69127 69127) (L 15183667753 32241647656 15183667753 15183667753) (L 66437853 16243074062378 66437853 66437853) (lf 209815)) (N (L 21378702987 12801181512720 21378702987 21378702987) (L 8740697631 33878505556 8740697631 8740697631) (lf 29150759) (lf 210235)) (N (L 6565395 34143796248 6565395 6565395) (L 10354461197 58527752 10354461197 10354461197) (lf 17349582637228) (lf 211321)) (N (L 45435525 32264740892 45435525 45435525) (L 32940337861 8315625259687948 32940337861 32940337861) (lf 66448085) (lf 34142485532))) (N (N (L 9291426235945478 33874049144 9291426235945478 9291426235945478) (L 21043474088978 30109909036 21043474088978 21043474088978) (L 30257029793 32795322416 30257029793 30257029793) (lf 208143)) (N (L 10876100105 14360 10876100105 10876100105) (L 36419 16517668307002 36419 36419) (lf 12674084653025320) (lf 218445)) (N (L 7616019 17338547059740 7616019 7616019) (L 28105870991 114364 28105870991 28105870991) (lf 16524813913294) (lf 211867)) (N (L 10488934528992266 17349552955420 10488934528992266 10488934528992266) (L 111303 16376749153300 111303 111303) (lf 25854794590296) (lf 45123116)))) (N (N (N (L 99975 66123811 99975 99975) (L 14642600461 13768901293086 14642600461 14642600461) (L 63069 16248977021032 63069 63069) (lf 26130210416732)) (N (L 53302923 17336668010512 53302923 53302923) (L 97959 54041664 97959 97959) (lf 124651) (lf 213279)) (N (L 23794621065 45111320 23794621065 23794621065) (L 28104298181 33855412288 28104298181 28104298181) (lf 65920747) (lf 218465)) (N (L 10069198377858062 102428 10069198377858062 10069198377858062) (L 11829656495364112 12942919622664 11829656495364112 11829656495364112) (lf 32409246385) (lf 99864))) (N (N (L 18106885 51157056 18106885 18106885) (L 8316454742348964 38952 8316454742348964 8316454742348964) (L 113245 23665336356 113245 113245) (lf 17557085609182)) (N (L 23257750149 37781520 23257750149 23257750149) (L 6697975103968410 58769484 6697975103968410 6697975103968410) (lf 61196997) (lf 203051)) (N (L 3898878483 15418152481816 3898878483 3898878483) (L 7614145052117128 17488603052096 7614145052117128 7614145052117128) (lf 6561611630827837484) (lf 207213)) (N (L 18979 17479744648220 18979 18979) (L 16522794078352 16239308101644 16522794078352 16522794078352) (lf 125557) (lf 51150876))) (N (N (L 37556871 15421668114516 37556871 37556871) (L 10703754299201576 17345794844712 10703754299201576 10703754299201576) (L 48719 25547537456 48719 48719) (lf 201993)) (N (L 27824823943 14175560040464 27824823943 27824823943) (L 50165407 33881651296 50165407 50165407) (lf 61197991) (lf 215361)) (N (L 8138247 28485658648 8138247 8138247) (L 14651005453 27959273040 14651005453 14651005453) (lf 6597710796861000782) (lf 219513)) (N (L 30913938566 27669338140 30913938566 30913938566) (L 8599858840176788 49354764 8599858840176788 8599858840176788) (lf 31780467) (lf 51199006))) (N (N (L 13763258682500 37761040 13763258682500 13763258682500) (L 124595 34136456236 124595 124595) (L 15491736383648 54622288 15491736383648 15491736383648) (lf 218385)) (N (L 10884489741 19937304 10884489741 10884489741) (L 104131 17481639459898 104131 104131) (lf 32273452260) (lf 203089)) (N (L 8140299 52449308 8140299 8140299) (L 8389164252632262 60931688 8389164252632262 8389164252632262) (lf 123505) (lf 219519)) (N (L 25144153739 41439262 25144153739 25144153739) (L 126675 31982672916 126675 126675) (lf 33356411) (lf 51213370)))) (N (N (N (L 83603 66668158 83603 83603) (L 23801976461 14177439088670 23801976461 23801976461) (L 38427 61948012 38427 38427) (lf 34021432029)) (N (L 3896777221 13765139512336 3896777221 3896777221) (L 126631 61504 126631 126631) (lf 8530729332999330) (lf 220447)) (N (L 28097979021 32792 28097979021 28097979021) (L 31325523593 17482429013056 31325523593 31325523593) (lf 61707947) (lf 202083)) (N (L 21650812559 58769436 21650812559 21650812559) (L 28105872017 49352712 28105872017 28105872017) (lf 32408720081) (lf 28505319448))) (N (N (L 51712645 34134096960 51712645 51712645) (L 8316454742345868 61480 8316454742345868 8316454742345868) (L 25475613 8174891259944998 25475613 25475613) (lf 8989227831901374)) (N (L 23123270282 30102568976 23123270282 23123270282) (L 8809037429298330 66649164 8809037429298330 8809037429298330) (lf 62245541) (lf 201009)) (N (L 11415071237 19955736 11415071237 11415071237) (L 8177645701662856 15421669425236 8177645701662856 8177645701662856) (lf 34020383461) (lf 211313)) (N (L 84643 28476211228 84643 84643) (L 108227 12941310052364 108227 108227) (lf 16808995413) (lf 51157020))) (N (N (L 52240007 17483252431956 52240007 52240007) (L 32392960657 17349552955432 32392960657 32392960657) (L 114383 8388197859500080 114383 114383) (lf 199949)) (N (L 14177456430730 14183093541904 14177456430730 14177456430730) (L 34141467806 34154282096 34141467806 34141467806) (lf 64868007) (lf 222127)) (N (L 81559 17349552955416 81559 81559) (L 5984586550283113484 15349987703844 5984586550283113484 5984586550283113484) (lf 32409245391) (lf 211325)) (N (L 6587436553 33855412252 6587436553 6587436553) (L 42567 31712139276 42567 42567) (lf 33353319) (lf 16518888349726))) (N (N (L 71179 17474107486224 71179 71179) (L 91813 8953346303516716 91813 91813) (L 54885 64059508 54885 54885) (lf 211225)) (N (L 9575653213215756 33855387672 9575653213215756 9575653213215756) (L 30791799493 8952248670928954 30791799493 30791799493) (lf 32273451208) (lf 218453)) (N (L 49102491 34124353564 49102491 49102491) (L 8389164117101710 6202225919532040 8389164117101710 8389164117101710) (lf 15195755089) (lf 42803216)) (N (L 16103487915146 11840987879454 16103487915146 16103487915146) (L 126615 44646442 126615 126615) (lf 33355323) (lf 83532))))))
set_option maxRecDepth 524288 in
private def p23667 : Prog := (q (q (q (q (packedGroup 6 0x69ec59e0a885ca69e9ab16f4dab636a5bcf2ff996f16a994722c9945341c8920518d0665b83116f2c81a225877209e8b7e1e69b876e18bdd6b0c8b26b05b9f1dc827a6e7428f0a4828e0115bc723182be0bf83556f0c8a23145bbf05183116d5c8aa21e8bee6d55bbb34a8eda0ca88423185bb73b18ea16eccd2238c8ed16ebc88a09e82a237d594765183296eacbce6d8c8c26d85ba7213885215d5ba31dc9b9f2df87996b2c8c66b25a5316c9a516e6c8962068b7e6bf5b972ec85a26b05b9334e83296e3c6e206f5a7769d85cd6e2c1d21735b8765d8ea16e0cbb26ab5a9722a881221e9a956dfcea22f75b7b2f08bca24f5b776b685d16dcc8ba1d388262394dbb36f8db96dbceea379ce8a3795b6b09e8b7e37d5b6720f83196d8cc0231c5a0f2e79a0d6d7c27a0b25b5b204887e2345b573189ad22345b531d688f164dc8c616d99356d3c78221a5b4b26b89f16a8c74a1be5a6b0c59a6a6a85ac721f9ac56c0cda636d8ede38c8d2a38b9b020ca5a171de9a1534fdac60a88e360ca8dbe34f5b472198c496d0c87e2059ac60b29b3f3899b3b3aa8d05646ca526465a7f69f83296cdcec63b08c3169dda763b64e933a68e916c6c8b221f9b196badaea34a5b331b88add6b5cc16304893d00cc0320604d3b34e9ad61735b2f06a86f11eac77a1ea5b2b04d83196c9c77a1e85b2338c8e2d6c7ca1e2c99a396c6c8166b788d16c5c2e60c55b130c59b0f3458d0169bc2da0a89a6e0ca5b0b65282c903ec2a26ac40f703d801203e5b072278c4967dc9a225999f56c0c7ba2345aff09e9a9f1dc9a9d6bec4e615b5af72fd8c2d6bcc4e615d5aef2ae8ac224f5ae722c9ae56bacede3875aa322c9aa16b9c8d23878ede6a8cd2a3b69aa16a9c8966a94df7203877237d5ae364b9adf1729adb38b9ad738c8db56b4ce1e6b3cede3b65acb16b82be64d5aa71699aa56b1c8162345ac33188eda3b79abf36985c96aec61619e5ab73b18ec16acc8b616782f20ca4dfb3aa8df96abc8b22fb9a723189aab3b08ec63b84df71e682ca37d8ec63405aa722c8bee69c8ec23b18d2e3b89aa30ca87d23185a9f1e68dfa3aa9a9b34683156a5cc2e23499676598ec16a4cb6e30b5a8f38c8d396a2d96a0c54d173b18d156a1c89e23b5a8338b8e323ab5a7f1729a7b34a9a773b78da569ccbee30b5a6f0c58d2a69acede3444a9f22e8a9d0e4c06e0e45a6720682cd698c68e6555a5f0469675355c0da3558eb63295a5b27089be2005a5728d8ad9694cc1a693cbce31c5a4b24d892202d83ad691ceae342ce3234241730468171690cd0e3505a3f25989ed664c96e66489f568ec9662a45a3728a811a113840139cce72351418725d8c4905fc17e005818568cca2a0fe5a2f2d0896668ac9ae27b5a272849a19688c9ae67959a31f787e26685a1f2688ad9686c10e0f85a1722687a9684c1220ff5a0f2288c4964ad92a0605a0b6728d41681c01206c4dcf3868dcd680c61e01159ff04081d205459fb208880167dcb2627c4e573a68e550c0c3060c0804532fceba32f4c83320800d33dccf63a68cc167cc8221ea4d8b33c8d0f3ad8d89328cca23434e972e1828a3258e95315cd8e3a68d6d311cc462138c55184c5e618459ef26889ed67ace7239944a31289465359cd663ad8dc1679c0ba0eb4e733ae8d7d327cc9e39c4e4b3ad8d55357ce6229a4c8b3228d5d1bac90a3278e4918ac5ea02f86ea26d8629678ca8e289ca222898869677c4ae676cd563ad8d79675c10610483dd356cd5a35aceba35a59c70df99d60e9890e24499c5675c01200583ae24883fd674ca2a0ff4d9309784d9323cc8e36459cf6728cb933ec5e6025898a1834c973258cf9672ceb635959c70eb80260ff59c339b8cc73868cc566fccc2372ce9a37259bb0df809626283a566dce6a352ce9a352567b25580660e64e3f3228e3e242567728d83fd2a7c89a20788e92a5ca962448a9d59cc37602a83a9470cede34a41c325e8c4106fc1be00981c146fd67246e91c21c291bd59cd67259d870e59e56731c9871a59c59b3029899a0ea59af24f8ac62a459ab0488a2a10159a72ec8be21748ea63aa8dad668c8ba2388c6e21786ed27fc8ba209875223a49fb27f890e27e599f1299255666c8ba1de881e20057170f083b25c5595b22f9959665c11a10f8171664c64e18c8801663ca362b7598b28e83fd661c57e660cc22307893d19fd93a0d582fb0be804519cc67e1f7867165fca3228b886965ece2265dcec637d41330be813165ccdfa65bceaa346596b34599673b18e21658c6821ae595f20988ba1cd995621288e5656c6161be595718588ba1cd86f1654cc1a31d594f3038c512b9ca361014ae32b989222b8594b34a8ede33f59473188d3a38c8eed650c2e6154457328f886915bc572219856d64fc9962848ab564ec2b20bd83552a2c4a61c9814607f4a7b29e8a8a24f59370bf834964cc81a2f7592f22a880621c88d164ac1160478869649c36e0e459230208175) (q (packedGroup 6 0x1b45d1f20f8325746c59a31c5d172878a91744c5ba0d25b876e187996dbc08a18346cf1b39b6e3175d0f0448179742c73a72e5d072f385ba31f5d031af9cff3768d1d73ecbee73acbb273a5cf716d8de73068c7134dcde634d5cf30b29cef1f48bdd73acaaa31741fb06281f919dc9c619d5ce72248d1637583121e1c83e1ae44ef2f184ee1e15ce320e8c5d737c84231858cf20798cd736c68a2af86ed735cee26ad9aa1734c4e66f1857615b8c226845ccf28189422778a6a3908e51732cde61b55cc72fb9cc32ec8c5d0adc2fe0d542670ad826572fc12259d597f2ec8c611b9d97e1b9869172ec6161bc5cb71ac8b216d5cbb26d55cb301f860972bc5f21e45cab04481815c5c2c25c55a630689a6165ec8722df992e65e8791729c87e23482da38791c20c95ca36b488d1727d97638888d1726c2b20115c972ec9c932fb8c6113aca522c8426713a82656dfc80e2df88861e68df665d87d26df4e736498e7212e5c8f20f86d1722c2b20995c1f3008c756d6cc923835b432f38c716c0c96e1835aff6ce8e3a2069c1e6d75aa32259af533cc54a1654c833208cf169cce1e2365a6f3008c6d68cc6821b35a1b6c987aa0a4860d024c0921834c870568c8633059d7185866966cc07601f87a566bc26a1eb58cf22688e55c5c2b6011567b28799ad3b7c8aa6d04ec722d9a6d3aec88a6bf4eb722a9b0119fc8c619f4eab12798cd3a9c8be6a8439325883913a6c89669c4e8b22a9b5939ec38668c4e770dc9a19399c3be5c54d930de8d91397c3c666c4e470dd99d538cc36e59e432f22d832d236c8aa23644df0de84dd138c37a13844db0de84d90eac3720ea43e30dd83e10f7c3760f743e70dd83e50fac3760fa45f717685f517ec5da17e439b0db83991b4c8ae1b4479b1dc87991e4c7721e448d722a88d5318c8b2318432722d83250ccc8b60cc4c6722c8c65317c8b231746db22b86d91b3c8ae1b346d722b86d50e5c36e0e5438f0db838d382ce323824cef38c8ced348ce323484c873a68c8532bce9a32b4dc73ae8dc5351ceba3514e433ae8e65376ce8a3764ceb3a28ce91f5ceaa1f54e3b3aa8ea5326cec63264dd73b18dd5381cede3814d9f3b78d9d368cda239e4e1b3688e5d374cda23744cdb3868cd932cce1a32c4e133ad8e11320ceb63204e173ad8e75333ceb6333490b3908909384ce3a2424e0f3918909211ce162114e0b3848845381ce0a2114c9b38388451f5ce061f5400f326800d321cc860035a872ec996f2ff82f265b432b22d8329233c8aa2334c6b22c8c691e8c8a21e85a5f2309a85689c3766895a130e19a11679c38267959ab0e19a5d662c38666a59530e199892dac8c26544ae70e18ae5181c5e618147871e08b69099c78609943a70df83a50fdc3860fd48f322e88f123bc8ba23b48eb22e88e9239c8ba23943af0e083ad1ecc77a1ec47a71de87a51ebc77a1eb469317b8691182c5e6182460f179860d1bcc8be1bc48f722e88f5101c38610143fb0e183f9100c38610043ff0e183fd1bdc8be1bd46ef22f86ed1bec8be1be46ff22f86fd31fc8c231f4c6f2308c6d31dc8c231d435323183510d1c8c60d1434b23183490d3c8c60d34c732308c7131ec8c231e5bc716b9bc568dc38668d5a230e09a21671c436671593b23199390d5c8c60d55c871868801720ca96294983d1e8c77a2e587a171fcb962e29aed71ecc026934a7329c9b7971dc9c619a5c732259b1571bced2377ce323775c6b37f8ed127cc97227c5ac722a9ac5719c19e06980456e7c81a2259b9d234c8aa2345c632fd9a95717cec230b5a476918be1716c8b60a88329715c88a09e9b156fac8aa6fa4d2b1679a7e1ee8d29714cc0a301893d713c8522198c516cfdb3e0b15c4329f9c41712dbe21704dbf38d9b16349cdbe3495c47222827a0b19b0e6c55b532279b516c6c5a26c65c4329c893d70fc89e6dc5c3b2a889c62d75b9722c8bfe6e55c372f88e9e3b6cede22c8eda3184d8f3a68d8d70cda822f85ae76b987ba1ed99456d4c8ba0d69b516cbc8c6185873e6cb5a4f23185ba69347971dc879570bc1460c65c2b05187225ee5bfb6fe85d5709c8ba23b88e6708c75a0d75b9322d9b9134ac8b61748da636b8ede3aa8d2a3a9832a707c7d22f85be33458da9674c49e67458cf27498cd6efc8926ef5a9f2229a9d6eec5a62ec88b60a8881a6f89bb9706cd96324c00e3868c91705c87e0b68d3f22d8d3d59dc38659d5c130a882c9703c0d60b35c0b09a8315694c8c26945c073458ce537fce3237f5c0305f81465e84de33b78de16bccc0e1629af1674c9d266942d30e199d10b1c2d21ee82c56ffc84220b83156fec2ca6fddb3a36b5bf336e85d56f7c8aa6f74e873a28e856fbc9d22f85b7722a9b751e8c5fe1e859f31de88a22e799f16d7c80e6d75beb6d68e2f38b8e326f9cdb61755be33b78da63a78cfe1748be20f582cd6f7dade6d65bdb1ce99596dddb766d65bd709e831569fc8b669f5bb72f78ec36ed8ec1) (packedGroup 6 0x1ce99d57dacaa22718b513aec89a1e94c3b2038eb928bc9a228b893d30acc2a20b8c396bac8d66ba832d34fc82e2108d3d7d9c08a7d8c97a1845f5f0048016071503340c903624f58b326b897262c5f5b0e2838615f5deb0469de9676c0aa6764e5f0dc8e5d3a5cb663a55e6f0219e6d7d5c9727d4c0860e95f4f2d984e15add6b622e88c60d85f4b32b8d6d7d1c2f27165f4325c9f3f01e83a57ceccb23535f372488a917abc4127ab5f3319880ed7c7c4fa1515f0735099ca68956e331584dd5b3ca0e0f856ab23188c25b7858616f840a141850a13e850e5aa96bf7c79f055aad6be5b896aa5b3895e0198b66097839a3508d0e1375a4369083997cbd5ca56e9f2b2aa958d7c9caaa4cd5f232818a697c7c8c22319f1e54885a65005f1f23088c616785a25095f1b09e92397c5c6ca64f5f1302d83ad7c3c0b626b83ad285ca162869e1a30d5e1778581517c2ccc60545f0723088c6540940616a95457b6c0a67b65f0302d9eff26e83ad7becd7e12c5ef704383e17bcc8c223185bd7bbc1ca06f5eeb28483e17b9cb027b8c9962775edf02a9edb26783a97b5c0aa26683a97b3ca367b35ed30488ae5764c8067645ecf26e8ae97b2c0da32b8d817a6ce1a35844ab0439e9a12a5ec726e99e57b0c05e0e35a0b68283e1055c06217d99be0555ebf1039ebb01499257adc0c202e86f17acca2a1109a1166dd9b629a5eab2659ea97abc1067a75eab2529e4a7a95b3328789ba2ca9b317a9c05e6495ea31928cf97a7ca1212c9e9b77783e17a5c0aa26699db12c99da0ea48fb23e890229a5e933748cb57a3c1060f84c8301c82023205e8b2878a8d65ccac618886ed1e6c79a65c9bbd75dc58675d5e8721f9ade2345e835e5986210c98a560ec3fa101811a11f460f01f896e195860d60cca2a25f844a2a4580f60e980e2c3983179fc44602181815c7c8a2184401f0078036060570f25e8982311570b5c383ce0f083d65c2570f5c383d20ee971d611de7e62a570f611970d79fd87a10997ad681da0605d5e6b79a987979ec24e6084b9779e8b965e3841e5df4b971088b9579ed7aa61d841a6275e77004802a0a554f32c99a3d4c1c03a0088181458d1624c1814653c5e730c2886979bc97e0e9454f15398a179ad7ae10698a1466de6a05381424665e6b444814a4d64b9710c9859070c8a22e581c26c95e6715397fd6a0da822f85e6328d83f9611c3c6611431f20489d270c88d10c3c30e20c831d797c8122344a7f2288a7e2e58c41233c8762335e5b0228c83044817520dc11a05d47d72d886e22d445df02380961e942ef24a89322b742eb0139c5a0cc88360b682ee0ba80a21f5828a1778c81795d8c208e97a1756ce862c848ef207889a23b593b1a08aaa1af9d5a317467f213885215e42bb64e82ba0d5867e21886261bc42bb1fe82ba1bc9c671a380450d4c82219e434f0ff8a3628a8b590bec08202287a50acc2b271982b20d4834e0ae82f96dedb7a31e5e5304481b9793c8162345e4b27782f73868d510acc2f60ac8349384c8723845c8b5f985f504fc2f6722400f04f800d791c9de0369e4332c8e5978fc6e21da5e3b01c817578dc7061a086d56d9db661af5e332a18c4d726c2ba7265dcf2909dcd78bc7e231c5e2b209875223d5e272948bf630c5e23209874e23d5e1f24b8a91786ce0a3b45e173528cc1784ca6230c5e0f11a998a11f5e0b2a1847d5a4d6927839e0a6245e0f10384265e35e0b10697955a4d8625a49859781c40e10a989d6c2c41e6295693104977d26ac81226a52ab0a89b0a71649ab202881a4aa49a726a89a620052af4ab88165a45daf25a9dad780c3761038391779cbb27795dff2f79a836a088cd77ec81a38e9b3a2f887d20b25df715d995215b5df300583fd0f7c10e0f75def1d088f177ac44e0b45d7b0469d79779c80a2df88866e15de320988ed777cd6a35f5ddb0b988960c65dd7185873a19e5dd31ca88d574dc87e74d8e89766dd9a19a4a7331c8c762f08a726bb8b9a3115dcf2a88b516f3cbb20a882da6f35dcb6ce9b5d771c0d60b15dc32df8bdd74dce223459d3576fce063445dbb6ad8c2d003c14604e85f6374800d76dc1220115db309e8edd76bc96631140cb1ba80ca0035dab09e9b7d6a2c27a22282da6a29ac5769d96a6b15da321288e5767c11a0ff5d9b01f8611765c5ee21a5d9321c88cd763caca1bb5d8b1ff8355761ca3e04b83fd760c2fe6bc5d7f2ec8bdd75ec9120ff4e0f3838dce17d5d771398c1a15d5d7334282cd75bcc162b75d6b66f85f5747c19274786d5759ca524c358b30e980120eb57e73748d512b4d8b21e397e52b3cad22b3893d758c97a1835d5f0b68329756cdde3bb5d572fd8e05754cd124708de2748dd220c95d4f3ab9d4b6c888d1751cc1a31f5d431fd867974fc6161bb5d3b20e86bd74dc2da0c55d333b49b222354a7329f8a7174bc6823815c9f0228609384dc9e1e64c53303858a3144d5f3848d5d74aca0a3815d272628611748c7ce))) (q (packedGroup 6 0x60597fa2de8d920199a4153fc50a60854f769485862a5983e53f968629594f553fca5253f5dc32029dc1839cd263b58d1636a8d1236791c222582da315c59e2fd9af61b99ab2155832e173855230c8b7228282aa04384de1058c55838c586608576f298814e5db608b0fb857d362e08a36260df12385cd6e2c2da225831a6e2832d6dac1420c64d8b36288ee498934e0a89b6a56860d312485d5362e0d23629a52836da7a4c945df02e81b10bec60266c82fa1778099835c5864c660d336291dd668d9a22b28742212884e1bb87f631b5d3b294889605187260c68d1e3498dda3b59d39362cd8a2069a7a833827660884fa143850660598425fe8d922de8d0e350839a789c40a6948595362d82213e850a143850660597e261097fa0978b7e2dc80660a18d8a1375cff8219bd278946bb1a09cfe1ae60cf7049b0e82d60cb20485a62ec82a27e98d3e20cce1e20c9945831c81282c60b70b6a0b56e8c8866e860470b6831a0c985d604da045830c49a17560bf2219af534ec4a60648d3982ec7522a7483320c88d182dc8960c560b321e88d182bcda23545dff2049dfd73bdcee69f4c5731583e182ac88e38186a230c60a7167951d1adc88e30c883a1ad60a36ec8319827c7562d85d5306486827548319667d99e43b5cef36b87ba73b609b2248146129831a825dbe2175609312785d5823c75a23d5d030519d0270b608b2ec85a62fb9ac1821c59e172608312685d181fcbb20c7607b20288821e460772908b59721cbd2721607312995a581bc44605c5d47126947516ccbce16c9d45181c97a1816047062a04581ac6161cf9f89819c88e78460632e68b8e24f605f0bc859e81787ba69f605f16782f21729a7e73b8dad816c7426336057209873623960531699261813ca3e1a4604b12985d5658c70e658602b1699c951b4c1921a0888e22d82f21678bf60cb86d234b87c63265cef38e9ced1b0e02a1b060471208251685c81e685604320986161cd866d680c5ea680603f12394ed80ec14a5ef5d9b1cd86162099d9a669563f1d0963d80dccbe32a5cdf2068bb21699cdd80cc7260528a5a1af59a32b2874277b99a223946d322d86d11efc7be326602f2f38c6d1b4c682064870e1b483261ef8c9a34b602b17ca0272db990d808c40e61e49eb25989e934ac49e2748d29807d5a61279475806cb7e30b42eb16995b10b2c2a220688b62ec85a62fb8c627d18ee63bb8e9e33f9a8e2f79a660b28b7e0ba5f474709ace7d160173009e31595c6823788e061ef9a31576d65657685a657f565716785aa595601354da00f1679511802c9122a0840611c492324389215c9c92a17a893217b97256e1c80a6e16007044a00302b81b17ffc9d260d5d270259d257fecb2a31b5cdf2f78e9e4709ace7379c5924dc91e24d8a917fdd7162005ff304b8405787c9167875fef6b3997d6c0c6466c05ba32029ba17faca2a2a349232488a8d7f9ca2a10154ff29894fd7f8c0ae0395fdf26184567d45fdb2f38c797f5c97625e87b1755c8b67555fd3290847565bcbb265b5fcf22f861667e5fcb6599af57f1ca7624f41fb03181f97f0ca6205286bd7efc6160685fbb2988c29793c8767934ec33b08bd965bc2a265b5faf004801606c59a720987366ae4d371699fae1ee99a534ac2f234a46d31a081920c98d361b45abf1699abe7e9d1c26b39fa57edc48e1755fb30bc859e6e45d3b30c882e74e5faf2ec85a61749b9236988423b65fab2948c297e9c5a67d1d97e2109c5969dc5a269d9999652c59e0a89f466529a657e8d1c26b3832e210997d7e7c81a2f85f9b3778e8d7e5c5ea1df88017e4ca5a2c85f8f68f89667cd5f8b19e866e3e0c96e1844c8f02b807203b4be71dc8882326490b3e08f8601140e33238909037c0de00080e12f6cbda1ed8be5755c2f27555cbb1cf9cb91b3cbb22ff8aaa1b345c712485c57e1c8261cd88e97a5c74623a87de1f986f22188345466c3c27a5516346691617dcc88e7895c2f2249c2d703c81a7035ebf28a9f7179fc3ca7af5d7716c9d756c2c40e6c252af26a92ad65ec80665e5aa70b69aa553cc9a253c5d830469e7d0fdc1220fd5d130af9d110e4c5ae760436f0db83913aec81e3ae47a320887a1666cbfe168997d1b7cc0e1629a0d18ad99a63386de18a89b61d38add135c4d615683da11d850211c5b6b2259b696b9cbee1699ae534ecd3a0cb5c671be86f61899c652f0cbca2f09ad66bb8c7567ec77a67e46e747088b62fd9ab20bc87c6381412721a81261b95f830bf834564ec70a64e590f207889a6c94adb17b893217a892a1d18ad9642c5e617a892a24688261d489ee19a584f71a8c295ccd90a62d8afa6434adb2b686ed5c9cada1bf570b4068aaa4114e675c29732399984e0f297257dfc7d20ca5f7b60e846d763cc0e21a587f1d285ee17a9d8d619ca861648c455ccd70a5cc98660ed987d7ddc2e630e5f731108a91712dc4a71541a3068868e1bc5f6f7a28a8e2888c6d13ac72613a59d7) (q (packedGroup 6 0x30c55d7575871674744971259f91575c7ce1b646eb2dc86e9526c8be65c893e6609b4d47dc1927484623188880127bc9a627b4a7f20689d26919b5d094ca7e094889e27f91f65494a7f47d8a7e48f4d3378b87a929fca7e65e91f609494b634c50732db9d7d34cc81a0a89a8e34c826a09e99f25754d330a882da3b795da4aa4a7f69491f665e82520b68a7e34c9072526962259089d2224827a6bf9a992f9c69e2f950730a89db254c4d3320682da34c960a69099f134cc2a241c952529fc252300997a47d8a7e34c859a6d04d330a882da7169c1634c9dca5904a7f0a8997a47d825229f965258390733b7826a67c4a7f094997a47d8c0229f8bce31c8c6e1669c1641d907271f84ee6bb5a871ea87b22088cf92f0cbc231c55d75939a865755a8f5869a865735a4309aa0124aa597b47d932953ddac253d85c9610c2a269f58371f786f15f8cda2358576f09a9b1559fdd4a36d56472ec961e2f8882e753561f2ec9c3557ad32669e91dd563dc0a1ea438b0e2838215154ff1728bb26b094f736a8d166ff51fb16782f23ada08534dc49e2748d3547dc25247d889e27f924209491fa52dc58a60851fb09491f622789fe47e54af2e79a154bfcb6e68551f747d925247d92fe56c9bba51d52ff69492fd525c9d251d52ff47d92fe494548b16498214bfd1f680482a269e92fe69f53630ef9ed94bfc2da4d851f747d92fe694a0526f791dd4bfd1f6204923a4d991dd4a6c38a0e1856d47dd1f64a6a0ca0a888120949a524bf934e76c95a14bfc2a267c826a7048ede6ce93c23899e4d4a6da7a4a69e4e3a293594a6c2a220482523899b3a704826a67c932676c950d48acb9e6f051fb69e950547dd1f6554924264b8e266ce82a26d7932d47dc25247d929a47e967d47dd54e48a82521b791f64d9926a8329c1657b92a31669ba948ac812206929947ec6de69e95e947dd1ea69e9355433cbf62219db90c9c97a25d9b25094c3260a1954247d82da6e6828654c88ee09444db22584d9094c2860949535136ca6236282576ec8c31094c2520a19541094c8120a191f6095832682c8e266ce8e223458e1e470887a0a89db2587825259196b229491fa60f9ffe57542570a1825648f43270a1923d095d22a20491f682c8e266ce8e223458e1e47082da433887a0a182a20b38326031818a13682565899a52525a07e58c42571d59b2a09544db204a0b23899b3a0a882ce0b68e1e47083260289c161668ede09d826e20881ca204a0b23898e3a3888d1621e854a13998161368d9632c80da4a88b6e1458bda0f497f94a8c4e609a854a1ea9b2a6e997720539a4148ac81247da0b23889ab60b690ce0a188b648a927e4998bf67dc92a21d5928948ad1f60a1952a204a0b23899b3a3888d1638791c221e828609496b247e95de294983e24892294becb6e1eb522b57794fe52251fb3888d160b688b62fda0aa77642530b69b2a09451f70a19329433c28654942530b682a20b38326031818a09582522d184be5db94c9415dda67764eef2df9c6133fcb9213b40e303884dd0b2c5ce6f883190a1ceee0b2828649782a22069cde6ee9fa62db8cfe704826a4be9b5e68594ad3bbc2ca0a18eee52da0ca48a4eef6ee925d366c28649742cb0b2828669e925d20ac82a0c642cb0b2828669495c9362c89205383192f7c28656b432b563819246242cb54782873628bde5ac82ca80a8ef236e8eee6a38ee26ad8d162fb85a622d82da6a988960c6a0b66e2832a716832e32685ce2df8c32016810210b82aa1a8828633d8159364c886325cb7e6bd42cb80a8eee6c8a0c632584e6605837a0b291f5325e02a3bb9b228318c9669e91f5325d0560b2926d315dcee1724bdf47e8c56433a0da69e881a0a88aee13992fe82c8e2638e9b3a70482ce01398160978d923658d9a3258e1a0a28b7e65e98422f68bde25185162ed97fa0f489dd4bfcd8a4cf50cf3159a7a20682a20b6889643392fe82c8e1e3888e2638d91c23459b3a36e83260c682ce17581d2031a04645a52ff36282a20b6a01269f52a32258d166ad831a30c86a21ab96ae32650cf36284e669e9a524339815315d2a236292fe47d91e2204a0b238d8dba3889ab63878d9e470887a0bc8c554bfd2fe204923a4d9c59e7a152ff36292514a8cd8a69492ba480881282c8e22345887a0b6831a608858648d814e4a852eb2528399433d82222582da0de82a2206a0ce1439a42141827609b8d9261097fa3658d0e2de8d420e584861758da636a8dae36d91c23459b3a6c883260c682ce83180a204090ce32451fb5f894f647e924669e935947ed4f65f891fa294983e248888e4bf8bce7db896660d89d273f92e947ed36669e91f95f8d4f65f85fff8388a955f8da524f897e260f8a524f057e369493e224892fd53fda3e7ff52ff68f9ffe4bf54f7362a0e660894f6165840a53f9a425f860e722582da5ac9a7a839831a4919a7a2fd82da22da0aa831925182ace1e3889ab682a5a4314384fa1419842) (packedGroup 6 0x28c6133313850e3105c2323b9c22633612f1d398cd84aca1e2cb8a91849dd1e06f61231bc8ae97e9c96e6db43eb04386ca7e983e97a6c53e200567326689de7a69671337caf626786ca0668ab63688cdd847ce162ad5a3b608850668e611b08b817d68eda3a5fe40b302c80e57d3c25e7d35a3b10797fd47dcb4268e49db26689d9472c07e75850f343c814a05390e943cd0f205091ed44ac14a45e4e973a5814205293b93a5d1ca0539129339cce25dc981210497fd338c40a05f406b1e3806a20ac25e3a541ff06482da050848e07f8ce233991f63458829845e0960c361133318159843c35a6b2610b16997cd841c8261cd9da274f57e725885fa5f9836d034c0ba06e40cb03480c93b1c88a09e859e3b15c9b72688017f0c6827f047171c59d7d13bcc0613b5e132259e111e5c27a1e561030d88251705c5a670559470a882da169994583fdc6e30c46c33478d263768ed630c8c2a20e86c183ecd8a210a06583dc9966d65bf71759bf60b1479b09e880e1e642fb0a482f903ac07203a802605d4313222827a0c45c07701830d83cc892051996176fc8b222287720b99c562ff9dbd83bc8a221a5ae70b69ae582fca425d65d530b685a60c68d124709ace75787d27244e0b2fd87722df8e0a3b4a0bd28cc2da051870e754469328c869133bccee36d49ef25c89ed83ac94617d60b70bf8c1a16d85797dbc99e2849f6d39dce4a67296722408e75276c3aa7a689d931acbb231a5e072a1a0b571ac9662a35b832218b7e6e05b3f6cf88d1700dade6b15bcb09a9a156e8c4a64615b6712194796c2d9be05858571089855537d4de48b5a7316982da2fb9ac21f49a7d618c1465d754df5379862539587709a830d618d302618987653b9a7253182e60af8bce69385ba71e88663059fda53a835618a9b9a5365a7361d9a5253b58774c098765328bb26e594c669c94da633874e533451b146990d69cc27a2229bca6e194ea2db9a332278c0e1628c49618d30261d94ca20698624fe835e69e82da1d694c663394da694827a53b85a64aa5877532986261d835a4fe9a7a53194ce1d49e4e69498ce22794ee5369d4e53a58774c094d253894ca45784ca1299c01618d86278894cd618d86253a889e77894cd618d4e269c94d131bda5273b9e6231b585b6169e066c29891616d86261d841661659672df9aa271a9ba12afcabe74f4e7f25584327a947cb22581465d68ed23488dde6d944eb2aa871a2fb84ea39f8de26b39a321f28c5d582c89658248cf65988cd650cbf66505b572049b5559fd67e17360e7164a015147c4761478471728c0c20eb599b2049ca266660db2ec9ac1833d8f661e841e62860b7303858e3134c933248d71723c7062339c8e38760ab31d8bce7b18545383c5da38344af12b8d823229edd7f5dfd61ec87aa2089b6d7bdca0e7bd607f1a985f5814c40a2a4472f2bd86ca1cb43e728383e5811c656799602b1129f41804c02600580e57ffcafa7c85ff32bd9f217efc66603d465b19689f97eccb661375dd30159dd20365fa70668cda35c43972528395358cd6235d9f6f0ea800a0f85f477968c8219b5e9721983557a0c35a78a5e6725b89f5793c75220988e51aec892685990e09a85f21ae830d6eec7466ee58276099e6660558830ed83ca6205e371a286fd6b5c9ba06f82ee2b88ade69389126b55a3f2489a3d4ecc87221d887e4ec5dd37ce836d6a0c8126a05aeb0b69ae927fc35a27f5a936a49a15772d47612194dd379c5b60bf8de62da87fe72f835576ed96a71c5d97028804a07380d9762c9422668b0a2775cf32588d460e5440704884055dfc28e6854a3b73c977d049c12676242fb20882f9100ca3a1005d7f75f9ad26664edb2fb85a60b69b9217387d23b65d7f20488d91b5cde26b386d5753cb7e7375d4b2258d166ad9c724bf9af5748cd123af9c726a892ff09a92fd747c6ee1bd862606c5cff0f39ea573cdcf27a084265ea5cf310c842a5e5577f61d977e7a05b073009b0573bca3a0fe51f737891c247d5ce321d87222355c8f22b887674b46db2288c0231046d71b686d61f29ce1720da522f3840628e8c6d6eec1aa6ee835a21288521bc87fa0d15c7f01289421ac85f569ccc267204e2f1298e2e7745a4328a9a110bcc59e0bc88126529c5a69091c207c9a7170dcb7e6a55c0b09e8ec50cbc2f2167832d6f0c87a5885bbb0d69e95323c2023234a3f28f9ff1285ca0e285479b22287996ecc81a73c5ae721e9ae5575c87a7f2a0b131fc5a62aa97cd177c122177433306487160cc88d61668e1e31f91c23788aa257543331c588d60cc8e1d6e2ddba36a4edb3b68da55f3d1c26b38c6631a88427df577f10b977d5d6cbee30c47cf5d681e65f3433337891c206483320cb87ce7234d3f205a0b120ccd3e0a888122ec9f4620c5b4f1cf9fbd6a3c9e66a35b43021a06d6cac7e61515a9b0629e356a3c9e224f5a471df9d95690c2a27ec597b1ca88d9594c87a82c96436598c31588cbf6582ca56)))) (q (q (packedGroup 6 0x24e804224690623bd90522e982962df827a5fc4ef70bc87a640a8fae229905a14690663da8f3220685e66438b6e2ea451b3da8f321799c7a4189daa14690511e9c7a63eb803a00b9aca3bd9bc536fd91e36f99053c2c7fe73d4ef70d681b91e9c8a640345236c985221e94e131e39761325c27a38448a73eb87be2298ffa20885e617a8ef66b28c966f14ef72328ecb0da9ac9229c8a66918bea85790364029c3640a48a723283922294e9b42f90e63e79daa3d54dbf1e397ed325c222084866d2eacbb26ed8e99242cb7e2ec8eca3a6477f22e85ee1df889e76342ef0bb85b121bcb2a5ee81d2630471b0a587191efc2f23fb471b2aa97de85e8f2d1c5c87e6f546772ff9ce90cccf0e64290c10bcc86e3fe8ff640183321c682f22088f2e19d8e8a3888d16715900919dc8ca008804200e802e3c6890a21ca16685a999a3d68ed23e79c7a3258f950bcc8ca19d8f1a1c58bce85583623d682f20948ef91c5c81217985ea3e7871616896461d59c7519dc5e60b98e8a21f8e1e3888e2666691c23458e3a0c5826a1ef867669e8fae8558baa2f399324be90bd1efcf562308bce7e5a1560a69ab23c8471b17985ea1c682e61ef88c22f38dbe1d58ef62099b727e5a15619b884e2268c720a680c61668f0a69f8f213c2e13e6528fb53bdc7be2f382e63bd4dbf1c687be2f382e636f8ef73d18ef620890ae3b19b9a4328fb93bde15669e8fb936fc5e600885ea00b88261d3a1811efc5e600885ea00b8dbe209874e1efa18136fdb9643447bf1d585e617a882670f866e3cf80c66e59c4665290be3f4889a27f471b179802217a802e3e28f1a209874e19b80e669e8f5a0d6a08d1c5cefa1c58f9d0ccc86e3fe83321c68f1a00880424018ff63fe886e0cc871a00e802e3e3871220485ea2369d7e3878e223e791c26ad88c22f380fa3d682be67e890a21c8c963e58c023d3471b3a28e22345871a7158f2d1c6d00a21f82e63a28e22345831609a85e620887a61eb88a22db9c6240d43333fe8332642900d19dc5e617a86750ccc86e3fe8ff640185e617a83321c68dbe1ef8f0a2098ef619ddc5609e9c463469dfa03186751efcdbe1ef90c23c48f451efcdbe20987be3d28ec66e58fbe4368bce85547bf36f8f123d7802224c803a2468f521ef8f393d7c4a669d88263d59a5e3009a4e0d74f137159be28124dbf3e28efa3e389322468f7e36f8f123e58a8e2df99193c4c8821a084a61759a7636a8f9e3759b0680c85923d74dbf129878a24e891a2e98f1a69e8f5a69d9c7a3e7471b0cc871a3e19aae3e2471b21b8ff6401802224c803a24682e61c6917a42c84a669d90be426889205187be0b292a242e47bf2258c260b9814629487be05d8a8e5a9471b0cc9006008803a6ab90c23c2871a1da909e05d81465ee48d720888d50ccc86e3fe8ff6179833236f8e8a21f8e223459b1609a8f123e488228614f933a28e3636e917a81290b13c4c87e3a28e223459b1609a9ab640282e617988221eb8b6e6a88f1270b90a936fc8123e18f8e3be882265e8e226ad88d63e59f723df48d71799fc90ccc86e3fd900621c8dbe3e38efa1c4999a2358f9e3889ab63258f963008bce40188720cc8f5a3d3c2ee7414dbf21c82e63a28e223459c560c68ef60518f3921bcffa36f90c63e4886e42d8f4e7699c5536fcf4e3fe88264018ff621b90b636f9c3e4358f927158ec63448fca6b3a1562f3a1724384dbf3fe900621b90b64378f922218bf61dc88ae0b99c563448e061a090a521bc5e621b90c63ae990e09a8b6e86390de3e4889671c8d263b59af521bcf4e20885e621b826a36f9fcb2288b9e6c94dbf20590de21ea0b236f8f9121bc82217987a61eb8f9221b88a22db9ac67f290dd735c59285147bf2fd88ae1a087bd6abc5e6146c51a3ae4f3f3d38f5222585e63d58f521688bb27359aae8098f3d863c5e62e7990d862d8a262a841663d50cb71e90c9861c8a21e96183039866d659c27a659617f1d6835a2a75e9716e9a4e0af9e9585ec27a40261772fd88967769c7230c805a041815a67396cd83ccd1e376a0f185cc5a22ff8aaa319616f36a85c9859c0fa4708e1e3b1a16585adb223489c56859d92e3e261636c49c11857cc0e691615b0d88285433ddc22df90ce3a85a4723182fe691615723182be7e55fc72a09fc5854c89e239614f3688d75337ca063374edf21f831e1f48edd3b2ceca38e9dc1852c0620585923144992211a5e1b2039599735dc962df9cd52e3cbfe65f9ad279747b782c87b672444ef2e384ed3badbc60bf85b23068ee965ad96a0c35cfb23487ba6ac5ccb0b69a7d3badcbe13985811f2c18a6f147bf7869f711b3c6ce1ef8ee1020ca521c987c900cc08200c829513adcfa1a08aaa64e84ea3ba81d27325fdb16e9fd9851c8ca5376143198876d15cc5721604c9332483e181dcaa281d613f7159b0f6c39b5d83ac05683a46db2e786d90c2c03a010830a691613b1ce9d3d84dc92627d5c0b2229c0928cc892) (q (packedGroup 6 0x35dc10635d8e7d400d89a10697a13d3ca5a64e4ad712081f207687cd07fcad607f4d5f35791561c79151357c72a1c894a92efc94e3574a0b1699c922ee8bbe1f08bee22c88960b69aa63b68f4e7548d2e6ad8c9a3a68a0a253842e1a88d5d3d3c2da3d34ffb21e9f721c79d313fdc73e2b7483f1c98a5220f4d0709e8d066d74fef2fc9d2a30c4fd30b39a667864c871249b650b7c40e61a9896106979d033c30e0c582c601282e20b780d60338c853f2c8862fb8bb22df9c5e77047870518d22377878670b4db71738da636d87b76b39b221ed4fbf22587260518a5220f9c2d1fbc49e12691d10c1c3fe76183fa0c18869049c7ee049409364380926854d6b02b86e208681b9335caf27c84cd3254806217d49072bc9ccd06ec12206e44df3358cd23638d6a13789060f84fbb2cd8b3a19e4fb725283d26494faf02983b60364f9f2439f35337c1060ed841a3374e5f0829e5114cc5322004d570298e5e0138d553e5c4160768ada77784b120fc83e210a0fe1af4f93320973d3e3c2e674e49ab4ab89aa201880e4ad4d973659fb13e2c2e6225a0a26a8454f15398e5304cc123059aee6de406f01b8e71233c71e2339f713e1dbc23dfdf7285d4f533d497213dbda5a151401b00680ed3dac3626084f533d498853d9d20616792393d7db8a8124f5b793835d3d5c49a520454f15398e13d4c3d26124f4f1699f7e7244f4b2be8e9938cc95666d8e313cfc54a6624f3b07499d93cdcafa28186b229a4f330f09ed5365ccc63654da316194c91fac77a1fa87da7d8860601f867935dcf32350490324083e12acca127ba8b022658d763688ab13ccd9ca5b34f2f0849fe13c8c07e7d84f1b25283ba26689dd3c4cb3278f4f0f2cb8a1e2b74f0702881da036472f077872d02ac1d602a472f1a9872d3c0c99e7b797e22ad4ee762997961089891103c40e109842e104985d103cee65e0840e5e44ee7105842a5dd4e2f02b80e537bc12206c4d5b0d0821e0d74cdf2849eda35683e10a5c04a07a80d902ac0aa0a5472f31f8dca37b872d0a5c102337426309882952f5e07245f402300b8e2e008873a3fe402300b85ee17a86f200881aa3eb818a2468f0e403403b6b49cc5008cf66246900e3c0802200e900205d9c29246ce2e2469c3e3fe491b00b8e2e668904640a8bb217a85ee1d086ee2a8891a40d9cc63b98e3a6ab900a2df880a2f589c67668ff938bd0023c18e2e3c4a1522098ff93c4ce2e3c4802d3c1d01a40d8a5238b802e3c18f131cd8ff938bce2e00b85ee3c48fae6cb8ff93c4ce2e4038ffa00b85ee72e818a3c3cf2e20582a27298f6538bd01a4038f023fd8f6621f8e2d3c1d01a00b85ea17b86ee2469e8a3c1990a3fe4f074008f66008803a3c081761c981465ed40d3044820e1b880d13bdcb3a78f4ecf0199cf13aec3826b5477f01b877d325c80632542ef22382ed3a6c8965d6406b256806936fc06e5f94797203879531bcbce31b4c7f254a07d039c2420394ba71099cfd2b6c4167bd4abf080a0051a2c68a2af4ad32279ded0a1cc260a1493b5c9802d24ccada00b492b1159f55236c46679b412f04ba04d235d87e00b400f176800d229c8ae59544971c9849520ec81670447bf2279e31095c8921ef883e20e825670b47bf22481461af9d0237688423b38c311e9c1462238d166ad9c2e0c3884209a9a911dfc962722836d0d4c08a7d98352758471b2b498dd0bcc9567ae42ef1c39fc107fd80e07f8afa2c0982d07fd80a2bc9805010c87e6ba402f246892a24e893200b90320bc8f6601087be3fd9ae622941b71219be9010c02e24c893a24a891a40c8ff640a82f200b8f661ef80426949a723a6404340a82f23d9889600b80420b687be1798eba643826a2db83166a98d1a38e9b3a6ec9a523d540430c8a15a41d402f3fd80421ef82f20c8900606d82ee00b83321c0856285181fe3c045632279e050ccc89e071c35e23c402f0bc804206d82ee70f875a633802e42585a64229c0a3cd402f06d80421d6a1521f8889e0bc87be70f8c0e1df8322008803a246802e69b9b62071856278c8c4e4c1a12a03c82590bbdc3e3dd41b706d900e40a82f2411a0ca3cb41b769487bd010c7be0bb901a40181b624c892a2b58f6641180220108ffa235871906dc7be69488da1e990923e390c20bc8322401802200e802e6428332428817606d819261848db40182f21ef87a6236893224a8ad631f8aaa2e94c7f31f8ba743483222e9909531fc5a640399021df856263e48db1e987be401893224a907a41d9a524208ad62aa88d92e9d90a0d748db41a8f6e008803a642906e05d8f0605197c11e9c7a61ef88a769490451e9c2f240a881240187a61c488da3878c7e3fd47a7316907a3e38e8a387970a842451b2ec99450bcc2f21e988a64168ba61469c3e413451b40a87a60bc90063eb88a6416851a4198bb23cc8f6a2e9a18e414827a2229b862db80220108296179893224a905e2b58aaa36f4ba71e982f240a8f6a3cc8022) (packedGroup 6 0x33c0ce10485a67029259104d25a4618c6650784126ee80ce546958a76f868255d4c67507a10e1044c6322b9d2d201c8526d1441303395aa10494da6b8441303395aa10495a24b1441364b8e223458e1e6b38d9e201888a0b98bfe16892fa15585526c58c62319967e0418a1210483e209c8bba5b855a30e49519536c5a650752c756a80ce64b8e2234594da2108bee1c592c5536d92e3889ab665d8d16222925a570827a1e594da30c40cf03395c5565c49a5214bbf1a88bbd564e03e46347871e19be5560e11239b554f0e4951552ec6aa72d548f7218a793d2cbee3448d263d24eb73ada145516c8026969ca104ec13a85154570359bf54ffc5a254753f31689511474c36a6084f4b6b38ed63d28c650b0c2c25c58302822519f702925d456d1d25824a8b0519c062a2507b14082dd3f0cfc256d4fc72b29bd93f0c49e51f4a732fd92fa10b8c3126aca7241e9c1d1fbdba256d42c7461849a51f40cf4969a521fb89aa0339a4e2139b7255640cf0b180ce694945a6ea859a702941d033c2c603387ef5078ec654640cf0b1827a22287ee0a894563f08fc64fc8ffa1758daa36b8d1665d9ab66ce9bfe0c3879630c960a1ac80cd1fbc27a2229b5e3409b3a3459ab636b9bfe0c383161758c320b582da10b9d764ff42c7272954e09e915a1fb85d636a8dae3459b3a71582c6035948d1fbc4a61fb94b9456d19e4569c561fba095553d2b626a49cb16e89c9536c30e1ac9575516d45a3b1960152acbce16e82be31c886674494aa0d549ab26a94d9543c97a19c4a733068a7126ac5ba496878a26a89ca22295aa2348e223459c5654649cb0af89ca6f154db496941e6a295a92f2c1aa2f2998d52ac21e0da5473161a0b52dac5b62da47ff73d85b61ff82b54c1c5b60bf858104acae67b48129493d26a0b99c2e49150e7010923941ecaca00b4ffb12793ed3dfc59e2fd82e61738da636a8d9e3459ab615596223df4de366785d5203c2da222880e09ea16133bd59a493953233b8de24394fd3158a145378da523fe4cef566924e33b907a16d827654c8fd2564956a3a28e1e37893067079cf62a88aca1ff95826a682b54c1ce8a38882fe56790be75d94d941ed07a0e48ced41ec27654c8cee3f495a25679592225a0c63878e226b29bc66b39ab60da821e0889cc681d97593f4c8ca4c19bc645e818a55a814651c849a07d4cef566924e54c827641e950e0b98cee56488aa55a887e3a28e1e3888e2638d8d166ad9b3a36e9c7a0c685d65678bf630c86ae1a88e061f187c23f49a820f5947133bda4e2139b725534a731628a7107dc0d61758cee07d54137319dce3a653b30b6859e0b252fb0b98319434dbe20c34f5b3d69de109dd24e56682764348392434953269490e75689abe50450d354c82763fe9c7a41ed2fa5684ffb54390e65044fbf0b9a099125c4967e6a0311b3cbfe22c86cd146e04a6f88fbd09dd59e146959655a88ca26a907a3889ab63fe8a523a68276543451b566959e4349532565924e4be8bee14694124c1917a02095694c1e10e56452fb6e5950d485c3220d78285434c276543956a54c82e6224921645e81460c68d1636a90d28129695485d532568921656492b70d690a9485d2b643992154adda7a50452af2749c0e1f49f9d474dbd283451532909b35439d53269e924d20dc83611b50e36c89ce113acbb21c98a522fb888e13a50df40c8ae9436d7a25d781e25ee49e72a089e62d850d71cd88f5434d17a3e39595432c17e5eb50c709382365ee4863217886215d50bf6ad8d1683e50bb1bf884a2178c49304c2e63624bc33048bc142ddab658250b30f69fd142bdada83150ab74488666934eb7050848e0b240430b9887e1678eb617390aa0c681ee074804142acd1234591c23889cf9429c2e66da50a30d998212ded846273ddea41849cb1398c1a82a46d71c486d509dda52568413b050830d032e04a36b9b3a38e8daa6ad8d162258bf63d78b726c59dda30c827609b813a29189ca2de9f9e1f48bb60329a65272c9ce2729b5a03282a66994f0b3c29935049cc1a0bf88c616d9cf60498b693bcdcc66fc8ef1427c2ee71ba06515ac47e11a83267fa452333e8521159df2a572412f15a856604b88691b3c6761a086cd426d69211a945d425d45e424d73e61e83d263c508b5eb98f610898a141ed3b223450772059b3d245c91684d506f0d4867141ac0a62669e450d1c5ee0d1506762a8ee73b998a1418d8a280898a9417c5ea17b86ee00b44030469a361008c4d416cc0e73b500f046900d414c6ee413dcbe76186f1411ddf20e950372e2893d40ccb5a2688b612e2c8a23018b8a31243eb28483e90d1c5ea0d1802d406c2da0a89b0e0c44ee710497ad105cee6105901a10497a9406d89e105c42e105978d403c072060483351d948651f922620c93ed103c77a83b43471d286f10b7c40e0b7412b04a8345402c8a21ec45ab16a9c09400d00261b50072878b2668742df0b7900610c9855401d77a1079789))) (q (packedGroup 6 0x2048bf69d808121bc3c676247cb6dd80811eecc1a4c147a70148fb51e5c6b2334478776a80811b6db9602046d322287951b0c05631f46bb2528ba51addbde020468b0229b0118ac73a1a246033a28081173c50a648457316b8ee915acb2e21b449b4fc95b1104c99624142c774d8081033c0ce23b42ab1299419033c2c603382aa0209b9654742c710482c60aa851a0339421104c0ce246833a2e8990e17f955d0aac0ce0aa95c90b1d25e033c2aa0338082104849a15a85720b19b9650045735489a7a509456b0d6856a020881a2ea8b6e685826a6e58bb2225916a54287a60518daa3a88ee20c385d62f89cc617386c115ac56a1759596463456b36a9d4a46887a655f449b10482aa12645670518569126c0824988bee159997e3b89d4a48e44130339c220aa849a15c80822068baa2db9a1609a990e1798bee0d6889a2079bc60ce9e5a0c985fe26291722328412537858611f8482175945636a87a651b45cf29084827da45730d682aa55f85723c5833a2e8990e17f91c515cc7a636a9596175433b0bf889a20788ba1de84e60af85ae0ce82b63078cfd126c49a49882c6481449b0d690ee49187a636a85d61269225104dfb60508411159c5a248e451b020881a0b69cde1698b6e6f292a9137d3fe57242b715c8bd23db42ab03382b6708412f169808253f85ca732826a36b87ba6858e3a41c40cf04b82aa03380820cbd5166e595bd0b7cf5a51340cf03381ca0ad835d0aac0ce0aa82de3ef95790b7c12e54782ab03384a604b851a1758daa7529509033c12e03382de4af90fa49c88960d682aa48742df0b780cf15980ce0d690ed033c566033925d0aac082821a05e36a8b6e345976e68540cf15985ce7488d9e4708bf60b98896481924616788be1b99ab20cb8a52033994215586860aa82ae1378199173c12e48e4567020856607d835a4514567020812e1599a7a07d93ed159c08251881f7274a09207d8dad0b7c2de0d691810b7c12e5459a7a50641ff5479a7a50841f738e9dfa4bf8bd904bc12e072835e69481f656e81f612981ca63382de1cd955d07dc56649580822068896633870207d8baa2db990e17c81fe1e1957107ddbc6062968605181fe07d94c1159c896129883e55f92460208bb222585d63bc8daa36b9ab638e975a2bc9f9d0b7cae215984ce63641ff126947904bc12e462812e4609a5204b835e22e881e22682fe58081fe2fb915a0b798f629491750b7c58645741ff55f8a524b198f6161916504bd8ce226881e22e877a7938746093823a14881fe2a5a1460b7812e28e41ff226881e07f433b16c9299070cb9e23b889a207877a22e8c021b69b0607085922a49d16289833a31d413f13c813d16cc50a1439a1515acf8a1c386b9104c7ca36a42c722582da1699aa62fb8b6e685826a69a40cf225814e1b08d89020c0ce020959903ed45a151408303e808257182c60ad941d0b1c0825718bce17395c22259576408902a03e889a20782c656d883e4618412167951a16c8aa215a862a1c2955a5629a627f3971666c8602810462b29488962c886b63a0456b02095c655d80fa17395c20b18fc1104c2da61092590b1c89a2079a52668951a239958a1d686d246142b70af8bce16e9a4e7f68866305862a0d541ff1618569020c5ce03e8082570941e407902622582da6a98b6e685826a0c58d1207f8a09020c5ce03e95c255d82b656d88ee020835a46142b749682be03ea17e46181462a2859a10482b606282c605181f651f4a8b03e85ce5708bee85b87cb2258d166ad98766a445cf033959a1f285ce03e95c61fbcb9e64394ae0a4889e1b68f5a75847cb1739c7a57145cf03e85ce536925a50795760b69c5a2248d2e345958e0c542c330382c252345cf03e94ae03e889e173918627f9559173c26a51495b655d81ca1fb8a8a1f285cd563c26a52b545303e9c3e55645cf104951a1738daa34595762249b1522fd1c231887c66ac462322f8bd218840fb03e92593a6caa22d640fb3a680fa56a80fa3a694520b6958d56adc1650740fb03e95c53a6d25a3a680fa56a95c66c695193a6daca16b82fe6f1836a06a822208795aa0e49ac63889ab603e962213994e65718a423a695c1539d0322d68aea28d8c2216040fb53995aa69480f9539d4aa56a9c7a0af85ba2f3887e23080ce33b95c24969ac63878e2238d8d166ad8dba272951a0b992fa1758bf630c8a4204d8d9e1de842e53984d6151945a208955903ed25a6b18e1e470941e03e9519588d5aa49695b66b18e3636ea09251f559f1648a7a48a4f4b69c959d3b6c4a64634a0b6b38a0915cd98215c893d07fc5a63d28ed9024d90e1d187520249d626c0890e24481fd582c592639558f16998413fecffa50646bb2db86b920fc14620f9d390b5c8520b5958d580c77a0c999e1568c3be62246b73458dd66ad86b54b1d0be36aa0d11addfaa2db8a521ad8c31319c6f200b46b71ad9bfe17c99ad104c5a254640cf49680ce07282c609e80ce515947d) (q (packedGroup 6 0xb69baa13b859a3ad8d3a0b29b9216481460a698225b58c4e5598ffe238862229e42df03382720038aee024827622284a655f81464ec952109cc2721468bce460800e0c8812e0b78331146c27204b91d670f91c509cc0ce09c800e0c8812e0cc889e22e8c020c28bce14685628518c6e132835e339456304b8c0200383220cc8bce80b851a13b9b8e22785926c18b9a1588ace657908d158cf5a1d9451b04b82df300889e7fea13109cd5be033800e0c8812e02483321d0957e28c968e57d8ec64a9413b04b856209c40cf00383220d794b604b400f033800e04e86da500413b04ea1460b78aee0248276033800e8348daa345920609e830e053940d04ec0ce00382de2bb813a3168932502920604b889e0b78aee024827602080ce0a08b6e3148826202800e2ec88ba3e984ee29e93ee29f99d20a6859a721885a6bc413b033800e44d82de033800e2bb809209d8082481827a04e93ed0b7c0ce003812e0b785b670f851916dc6da50b42df033800e506809233b80ce003812e70f82de484451b1b694310b7da322db8281003c12e22786da00389fe541a10e003413b2ec9dc62748ca23ac9f9d003c51a0248cee0b7813a1b68fe645a84a600342df04b889e0b789fe49042df14682dd04ec13a2f4851b0e4812d0cadfee36942df22f813b04b9b521b6812e70f809233b813a0a08b6e6199a32851919641282dd04ec12e70f813a49a42df123800d07dc50a5d8413b04b856285190f207d40cf16d851a0b9812e0ca809204e82760339c5630e8d162db8daa6c1a0d273540cf04b889e0339e4e0b7921116dc12e22780ce793813a0b79449146c13a0b7812e22780ce793809209d92060a08b6e68c942d0cad4260b7c12e0339c7a04b889e27f956104ec0ce04b889e1d69b5270fa1521f8813a30088d669b8ac22ae84ee3ec82af8189c42310413b033812e6d4889e0b740cf03382ae04e812e2279c7a3d6913d0aac12e5828eb504ec32a04e809233b812e2279baa71e859a0aa8f5a71292110cac12e2279c7a3d6942d04ec09233b812e04e82e6668802e300889e71ea02e0cc8ac22ae8b2a3108b6e30e8f1e818413b04b8c02227a0e6851848e04e85c21669b6231d87e28548b2a84c413b0248cee36a8d167c681390abc2ae4639592851809233b81420ca42af0ab918d0cad26209ea1150abc0ce0ca82ae0248cee498903a003432b04b809233b9c3e6198b6e55f832a4689f7643f432b4a7879a0b995ed0a0c88a2478081033c12e0a080ce8519592123849244d8efe46085b626a40cf0a080ce222812e0208562163999e09e851a2db9b060abceda56f428304b9a52033839248891423f3800d09ce14605081f716290c904bc12e07d85a609c9c0a69c925d09cc09204b8f4a07d418f020880a16982da2ec94f669f8c566b085ca0a082720ab8b762e08bfa3698dae5f39fa238e818e83d8be107dc32a07d812e508835a1b69aca547432b0248cee07d8ab646241f704b80922428ced04bc0ce04b87ee07da0a646741f707d832a04b92b6508459f020880a09e9c110cac32a462812f033832a2ea812e020880a0b68b7e6a782720a088b61e1888a1dc8bda3068f263ca925648e8f7e2fd859e3648e0a3e284923af810a4708d9e75785560ab8a163244c1b020888a1e182da22d99a248e924a38286824914bdb0339a5204b4bab033832a07d87862ea92b64814bab1e190ed1fbda5207d432b2ea87ee3068bda07280820ca95ba5478d2a520432b0c899a206f832a0d797c9306da522f6d5ca2eac7ee072921602047ef03387ee2adcf56497902e003491f09e85191fbc0ce07d87864819a521fb8786495891e0208b7e2228bf63d7491f1e19a5248e47ef1e180822df888a693884e2fa9b7230b8ed2348924d146cdf61f49b85003c08209e888a2029bfa17587d20a782a636a9b8634599762e0830e00386d107dc0ce572812f1e19261033ccee024c12e02486da1468c1a5008c1a226881e03394ae09a8bda02486da863877a22e81f61e889fe0af9c861fba14645890d283447ef13b8fea0acdc5256741f730680921b69505070cb027e740930208bda04b80ce02487ee0709a7a07d93f5070c0ce30680921fb9521024cc1a2f680ce52b829209a8b9e2ada18e207889a070957e2248baa27f835a6868a9e24780920ac848216685d236a8d166c595ed2eac0ce2ad81c255f88923068bda04b889a2078b9e6c985f252b826a31f91a26c58d1636a8ba931fc08205187263ef9ce63a88d024ab9491306c6de0334bdb2ad812e2f6851a5068bda1b68ab630695152f6c0ce2ad8bda1fb95bd2f6c0ce2ad81c256f412f04b8c7e2f648bf66788be48e4c7f1b6923904bcbda04b9206306c3920334bdb0338bda1fb92612f6c0ce2ad81c24984bd31b695152eaceda1754ab7033881e2269b722e794ae6c99a1a142970d267c99e2ad4ba74179c652a2c9423354a271078d751cbc0561cb490b2428081282c2263bd491b2bf9f15241dbea) (packedGroup 6 0x219836a6a58c320d58b6e2909ed2081851e6a18471070c082010813a1808e3636e85d600b8e2638e8e1e6b381c21b695be8249485070d5165488bb20709cc504ac09213985860bf9bc66b29ba615d856e4a6836a2fa83ee0b281a66a5828e2db82661ec852603ec096011402f03e804200b829e07f40fb020813a0109c02166860238d8dba17584821e18cee04a8aee3899b3a38e8e226ad8d163878d9e21f88aa102800e00b83620a1829e0a982e62fd9dda6a88c323ea8fa204d812e29084d67e7877a2f388c220693ee0f5940a0b388220a680f90a9c08200383620a194010a7da5204a402f04a800e272802d0a0e0ca508412b04e812a5ad800e1808e2265d8d16020887e0109c02137854a139858616f98e233b837a76c827a0a08b761c586d20a782a641d84e20b885da0159c1904ac00e04e860238d8dba3898e3a3889ab63458e1e020887e01085d67008482166818e0ca82e67769aa26ad8bf630c8a4204d9a7a1528aee36788aa1029426410903a0af84d604b9f9e2718b52146836a04a9825146e09e558432b06380421e18cee00396b616f9521063c082010860238d8dba17584823898e3a3889ab63879ace2ec832a2719f9d04ec13a14685c60109a7a003941600380827f685ba0af9a4e42a8866305836a0d581aa0878ade268818e56945c70039a52544451b04e800e14685c354486da56c451b16198220da83626f1a01e08798a904ec13a146854a010800e69e941600bcbce7f685ba0af9a4e52a90aa2b2838a219836a00b8bc20d582060e8819e80245b70af85ba2f39f1d04ec51a1b68139146c04200385b6003851a5ad951216fc5863da82be1de84e616182fe6f19aca16b85760da821e4a69ba66be8c1e0b2822206a81a6067821208194e60a38a8211282660ad8526011879e02645b733b878656b451b020800e16d836214645b700389ca544412f2dc9ab604b8c31167c0422db8b9e3258ced163cc0216480426199a0e2db828233b42d778b82d515cc00e50545631e38275146cbde50543330038bde020432b50480810b7c58e2a1994d0b2c02e06a834624e418f3aa947504ec00e56c40cf751917d010c00e0108362033851a02040430208042003813a158925104ec042033800e1529aca6f181aa0878222494887e1808e1e38885b66ad925616b82fe316839213982dd010d26271e8042003818e49486023889ab6345887e04e923a29c925d04ec00e2419251010c04215c9261033c0ce0b2813a43b86023888d1621f859d0b2c13a020800e010923243d921a050848e0b685a60b2a0de20b832904ec33202040cf04e80ce16f90ee1808e22345887e06390a6439920916fc5be69490fd16fc0ce1808e22345887e04e859f0639b6a0b69205063c04248b413b003836a010813a21f86023888d1606390aa43f418f003836a6b2804242a9236429927504ec36a6b292ba48c90f671e94aa1238596600404300380820108362146818e04e4043020804204e80ce1808e1e21f999a16785b748e9bc606281aa4928aaa1b5459f02080420ccc0ce21f999a003836a6b2923904ec13a0cc8082010856321f999a48e433304e804200386da49b413b003813a0d8808214680ce1808e3636e813a010920643b85a6820922504ec2fe0108c5a033887e1808e226ad813a16b9aca6f181aa087822249584e66bc82df497a0be539413b0038ec9010c13a01080ce0b7800e0d880820cc851b09492050cccaee667887e02088123d9967d0b7c00e0108aee498813a02082be16e8bce6939fda42a8866305836a0d5820606a821e1018ade26e89a21518eaa13f84fa426418f033860238d8dba2bb8de104ec00e0108aee49885863da80933c287fe73d8b6a51c8bca0da4043024813a06380420b78bce3008c7216686b50b7cc020038f423d192b280b8ac22aea062619404300383220d8808249d92ba010825243f418f694926104ec08200383220d88d99024c092003813a0d8948904edc7a49840930249262033920616e8bce0af800e52a923a49782e60208e8a3889ab63458e1e367887e5aa8bf63bb9dda30c8cee04d8a421de84d6151945a208924104bc7c22ed8fee2ef8c99033c00e494409302484e616180ce003808248892c24b292ba60882fe16b9bc612f88963a2857606a82223888bea45494e5033c00e0daa0e1024c9ca481400f003812e22780ce7939241003c0920038cee22282da09e9b1216740cf033800e024813a45e85a670290ed04ec00e033813a0208d361698aee0248276702922504ec09204e818e0aac88a2249569063c00e0c880ce1698c5a0b685be0aa413b00380ce024813a09d9016404818d09cc7420cc40cf003832204b80ce164835e60840cf04b80ce300a02e2a8800e0c883321c092a209c8aee024827622282da85184ca31b8492171989a0b28db21089d59033c2de09c8aee0248276033800e4688ec643f42df0038322033812e22788ba0b78c020c2833209c84a62bb809209d888a))))) (q (q (q (packedGroup 6 0xba449b6e091fd06fd2ce06f97d6064d10e064933511cca960b898f50fdcb7e3b043ef4b383db57a93290e2d1be1d998ed0ccd8f618198e90cac88e5d642fb50e8a5251142eb5f58f925eb42e30b3931a4ed8a624f742cf0b1a14629693bd0b1ca5675942c32a5840a60c897e6289e8a04198fa05499ce7ba42b30038892225962d0a9d2862df928d0a7c00e44e814650e429b08d98210a1c40a13242830ef985107fc1fe2958a5a58b41ff5978a6258941c3003814205391a906dc83e574418f58e8aaa229413b224812f1c286cd04ac00e54040fb04d90b1033c00e55040cb0039539020c00e54f4043294927d00bd23e003c04203280ce03e9c026a282c61668cee09a88a20038c022e78d31003c08201080ca03e860238d8dba175800e0c883620949c1600b959103ec0fa0338c022f3804203282a20b69d1a69f40fb033800e01080ca0c883620a882da00b8082206825269f85a657694fa4738142123901a6fe8cee09a88a21628b9e3149fd65d940cf02080ca00383220d882860b6802e53a80ce21f860238882523459b6a46240cf00380ca0c883620cc40cb033860238d8dba032802e17593fa12193ed033c572032c0ce04a9c7a03e812a03280821808e3636e85d606d8e2221f802e7a583f600b85961208d1651892fa04d9065032c12a71e802e03e812a5318fde3f686023889ab63458042020859653a812e5388c6e0328f86628412f020802e03e812a531804253a9c622fd82be2f386023888d1621f8e3636e85d64be82e63f78fda3898e3a38788aa2bb812e7e7945e2fd80421808e223459c5633b82e63899b3a00b808220683d653382ce7f387c65349c8e535412b03e808204a81b651886da521412b03e802e53186da53b40fb27280fa1808e3636e804202085d61209c0216682fe3898e3a3889ab63879ace21f802e00383921399bc66b2836a067822206a8c86539834e29085822fa8c325728bb23179c3a7e740fb272860238d8dba3898e3a3889ab621f802e010808253b8bb27e7839253a85d65d6818e2c394e1033c12a71e800e03e80ce54482e656b8bf6136956d04ac0fa00385c103ec02e00382fe16b84e66f19aca0da8206067821e77d94de77297a2141900261b82d210c98d5033c02e53740931e8882272182b100bc0ce1808e266ce808200b804220680924d99a8a20e8cee09a99f203e9a5254140fb01080ce02080926a28cee2069366705802e1b79521024c0ce1808e3636e85d603e802e16380923fe40fb02480fa50086da50940fb003802e02080ce16785922018602389887e02480421b79af233b859a09e9afe1f290760f58831033c04203e82a20b6802e16496b600380920d8808209480ce16682ea8039af24a68c02008917e214885a554812a33b8d0655b412b13984ee164922a0be88220b040cf03e80820038042024836209482a20b680ce6e440fb15c809300b80420e480fa21f86023888d1604a809212794627159b1633b826a67c9469024c04200b809203e86023888d1621f954e7159b1633b826a67c955504ac90603ec092003a01e02480fa7f68aa200b839204a8cee010827a00385d636a8db234599763a19c560c386d257e94ba57c412b003809203e9fda00b80820af8c0216e859248a8a422a88bce0e284ee1758db23a1812a5258b1d04acc0223190c256789b667e968103ec00e024a01e00b8392003849a03e80421748daa345812a33b9c56544412b020800e00b85d236a8d163699ace16483926838bea65f957e57f88920b992fa62a98225b496da381824e1a698ed03ec02e164800e024836a2f584ce600409300b8a860af8042020839216480921808e261678e3a71380fa2ec9f9e271812a12f813a166834a0d5822206782062d58ae611d413b01080821808e2638e8bb27e789c61b68e1e6b38c6a2a88b561d5950504ac04202080921808e2638e80fa2ec9f9e1b6802e1648a861679c4e3888d163879ace21f83920af800e0da834a16687ca65f88422fa922a33b827a0c4907607983d645240fb00b85922a18092020859e713860238d8dba3888d1621f9c7a0af8042206800e04a9e866c592fa71585d6008903e166826a04d8cee120834a0d582664029e0a0da819e06980f904ac02e0e49c7a548409300b839271e800e12680921b69511024c02e1648a862bb804200395fe0b985ca3698daa3678d167158cee48a8bea15485560f6809212f847604d92fa224957d024c02e33b8b9e1648c26102800e0da91ce606981e70b894e29b8b6639a8e922e1402f04e812a00b808201082825729a5207f402f0af812a003802e04e80921ad859a1378bce31e8c7242a8866305836a0d5840608781aa0818ade26e85b615184fe11a409300b812a00380921619bc66b2836a06a8ae27cb98f904ac00e00b813a1808e3636e8082175812a0d882863fe412b0af808204e8042700859a1808e3636e85d6120878633b800e00b8e226ad887e04a81c22f38c7a31c90aa2138bea) (q (packedGroup 6 0x3328dca3338c9e83a8f3663c98fa2cc875e1b186e25f580a204081990fac00a0a543e728398a10f7c3d60799eae6288a2a2519ee63948e5a3518cb21ae9d9661e97d61129a110e2c1666709ff10d1c24a1db43331aa894605542272bb8032232833263b8b4a2ce98f263e83461b1876207284be08997d6040838a63a8cfa15c438b25086b2055434728198f2265973e00c834663a8cfa61e909210c82f28478d410d1ca06265894201286b271f90863708dce3838e1639b8e5a2ab8a662758bb221e8b7277f43331ab95490c0c1060408552628429b232876e63b81ea1ab91b9098c97a6db416f5f58206608415f0909821049c6ae1aa98f647298e900cd33e04981ca0e2854a0988aee1d698ce63b829a7939e2a2138852057823608a820662a973e5f580a205b80325fa8302628867e15f83ea63e854262283be3558f9663c8b2663d4303049829a78a815e08a973e098875a633816e00c97ea01382065f5823662a811a760818261e808a0f283de63a416f0a6812678a815e08182620d1822a08d838a793884e2149f5a209875a63b98ce279816e05a86127e298ea1869a020cc84f2661415f049829a78a82621d698ee6338aee07297ae0c0824208483ee62a97d61cc93764bc810237a848632f815d0c0d7ae04982621d681ca0e2854a5cf804a0c0847262a825a12798a23b983e5127c1220d34473049829a78a82621d698ee633821e5f5995e4cc86ae1aa98f663a8b2e2d09d2663e90921b292f50c0d7ae5cf804a049829a793884a7a082621d698ee6338aee072840a12f89e6096830263a86aa1cc816632f8de90c0c826749861211f9f5e668a13a4019dd50a6c1260a6973e0b083010ccc44e4cc86a663d430304982621d686d90a6c29a62a8126098875a63b98ce0e283325eb9c9e63a80563dc8f764e4939a1a998f60c080324c297ea1e3982263f820614593725f5987a12183df3b38caa3c143031d680562bb81ca152840a05b8a821138466628987a0f2878677497d6027800a02982060c09e9e62288f263e89ba19f8542661433304982621d686210a6c262049875a188829a5eb4263049833262a82624cb9e4e78a8752226822a63b97ae0fb93b64dd849e4bc42c308a9821098c33262a81260e2854a5cf932e2099e4e78a8752854884e214889a63b847210282c2081816e5f5995e7e2861a18298a219f857e0f7826235b97ea32b854201395a23c1460b113998e63d98fa2c486ca4f142c363b973e62a8126072838a5eb804a18298f61e682c20fc84691e6ca8e71a950d182c6ae2c493b516fca9228a9061167c23a60843e7041815216f8cb90ccc1260e283e6090824a085822e23b9e2a23d98ee5eb87e60cc9f824b682524ee43e704981ca0e2854a5cf83e67939e2a1d4889e087823663b84725f5995e5eb80a24cc86ae63d844224898a23c383ea63e43e7049838a0f984722278c0e312a14631389767af98a2145987a10697ae08d823e23c43e75cf81260e2854a102859e5eb823608f820a05b843e11888ee63b97d618298a263d98ea04386c235983e5167c12679e8621049c1264cf43ef13686aa63d8f2263a41270fb98aa4cb859e04947873c19f4a0f74127443932e0fb98aa0ba98ee60888de049476763b82ea446472704d98f611f86b217143ef0fb84c11b6d7ae188d8ce63b83324e4457361e843242543ef0fb933d136c6ae1ac98ee19298e90fbc4ce1028aee5b596de13685722099b721d3889a1888b2e2d084621168f2263e98f219a97ae61e9eaa0ee83ed188c4ce15c874e63b84da63d862210f97ae172c6ae4cc457303d84db133838a5cf84da6dc9e221d398ee15c97ae18081ea63d91062d0845a42445735cf843e19f8d5a5f581de44344db13393921368b4611898ce15c44db133939263d84da5eb84564b990922d29fa617244db63d973e133838a15284da180843663b8b4a42492e51b5cd6e35292e91b3d8fa1adccde62246230e2854a188869b01ca01205d462362898f610297ae11e81060f98d6e372879663a9d267a898cd136d8a263d840a04d810611e83e633e8d7263a8cc61aca14906fcdce3538399049c38a81581be04984da4d046031ab8601181c1020738151180c1ea44745cb63b86a663a45c733e98e9170d88a2818f0116fd9ca39145a33cc988915cd8ee5eb83331ab86aa0cc45537ac97d5137c6e266343ef1fe87f651698890e2c3ee0e2933e154982213783426398546693884e6dc932d137c57262a97d6168910e07681d213745a315c98aa167c74e163d8ee0ba910d15cd82215c834263985466689a4e7f6884e2ce9b7263b911a4e5870e4e445734cc910e4cb874e65798ee1c39335155d19a622438b0fb933e0e285530d698210e2d3425b596de154838a13688260af9a4e7f69c8675b45534cb873663b93321c9910d151d32a147d326168934d146d32a129910d138c82643544df5cf80ea5eb44db2b898fa7c9934d135d3524e191e665b938d0bac1ee07881f2) (packedGroup 6 0x34d73e63d98aa61e842a0f282f23548e1a3538cb2373805200c88ca05f846e046817602298ea1b098ee0ea98fa0f898f22c38f1a3c1988a03497d50f8cf123c197d50ead73e10a83ca0bc8d4635f8d523868d4239289562be9362184988a5f5817b68881be63c4003252899a3c68e4e3948e4a35183aa000992503bc44e628840a18398ea03b94f263e40ef01c96d65b78b0603b863e199817a0ec988a14f80b2200417b780877e35187227be40ef01c817a0ec80ee02d988905ede0235099ca6898c8e5f5417361e98aa01c8a4204d88ca1c0823223798f20f386be05c817a628906203f88e263e8b2a7458a965c383e11afc8ca08c88de63c83ce1c08a4204d840a11398a223898fa2ca9e3e1db97d6192810e0f8d8ea7808dbe1df8d4221c9d926728e220f88dd628686bd238c8de63c894a0f388e21929ee663a8e523519e01238c8de63c8b020f3876247286c663a993e82b9e01237cb3e85048d72878b5d22fcb2a745405701589463c19e427b948b766a98f9229d87a62a89662cf868a2a49d1663a8a2a63e896262890627c19e7d002c3ca0148aee2c998fa517844e6289e9e12c800a7b2485b25283ca0148d4e3548cb23868f067b997d61ec98f91a1d87a252973e62a83ca014876e2ca98fa09898ea7b98e523968d4632c836e3c1840a4189a425f545bf61e98aa2598b3e1a1840a16f46871a298ea25888ca1c083ca0148a4204d9eba36f877e3508d4e21c9d926728cb23888f0637597d61af87b21a198fa7ba9dea62848332d286620d145c301c96d65b7823281b98a217098f20f0988a02d80b203b863a1979e99170ca0e08c8662210876e1d88c8e02d8aee2cc86c65f5988a63e8ada853899d168c8ca12798ee1688b6235745a363b98f618398ea1a9946d127d8aa01c98f608c9ea263a895281b98a2862849e198883263c97d62c38ada59c8d6e6228e5627789927c4449f01c823281b98a262a98f61db87621b1849e5f585c22b698f22d48d6e2b18c8a7c485a1170caee2108b3202d85c263e484301c82327cc483b1a9877d20cd8f663c894262a8b0e0218112083817a11198a2283872a62280d263e8b527b989961da8e4e1b1a11d1cac99a2778e1a358461307684b10f9d87a5cf96d65b790920ed8b4a622876a1db865a14e86167a641bf2bc9ee1027d87a5cf96de1c081be63a808a02790920ed9fa619386326229f8a14e853e67e409f0228702255973e01482f23538d5232c8c9e38683e6184890e25b98f221b80da622809e0eb4613022973e6db861220880da02780a202997d66229a226ae8e5d0f9c1ca1c8872a66583e629a41bf61e89565cf805206f86c1058c1521c881610fac04a3318cb20fa81511ffc04a181a0363c147e761e97ae5cf804a25e87ee1f981ea63b8572191894a63c47ef61e973e102841a84a98a263e8a2a7ac9ebe47d97d62bb98f2424894a2659d9679089dd1f9d7ae0c0987a01281523308cba3528cae67287a663c87e65f59a223eb98891f9cb427af98a268999ee63e438b5cf804a61e84320e298aa07983ca0bc8d4e331879b32c815200280d90e2d87a10c973e0128032232838a63b864663c90921e98d4e33186065f58a0a63e8af27aa438b61e8432255973e01281ea1ab838a05998fa3308d4a649909225b8b3667b4377628837604185f621d879a5f5821a1ec98fa2c08a122659eea2ac8d6e3958dca38f89d617e8bba2dd9dfd1e6c10601899fe3308cba32299ca3cc9eea6229f0263e410362a97ae63b81ee1e6840a4199f4260c98f22d7833272f81025f5479b1aa81ee018879a05988fe2518cba63c99ca80a9e8e62846db13689521e5842e1888dce1e685f60748e6e63b81065f586da62847cb25f845a7cf47c71e58dce39b895200c88ca17d8a8a04098fa28297d51f0c6ba0f38d4e3548cc638699fe7b997d663e821a1eccb2a78f479b01881ee1aa9d6a059478707583311d7d6d65b7875e0ee988a679853a696475f2849a0a0db47332829f025f5988a0ee8e76350836d17dc0626c285f51b6c66235a98f22a298f91b3c3d63958cae7b980da3c198fa02997d66cc988919fd73e079862263d897e0df806217c98ee19c86aa0598cc232e8dca67285f623f895a63f9e8e6288a2a60c844a2a689e23f8a061188c06210b86b21e599be059460b5eb98aa079806261e98460f2836e7748d4e0029f0915fc45a17c86722d09f8d15cc30200c88ca15c98f21e98d4235399ca33186065f58a0a7ac98fa7ba98a115ccb460c0803223289667af98a215c81523308d4a7ae83b668b988915cc1ca073876a5f586e268886cd055c1ea1aa8155155d87a5cf80621ac879610c877e37490920ed8cca622860668897d5154c21a03b439b61e89620188399150deea63e44f32bb98f625498aa10b806200c88ca1d8849e5f581d267f8cca3278f3663e8b322b198f27c48555127c07a02b80ed121c246608447326889f1066d8ee01281e600c88ca10b89521ac81663308cba))) (q (packedGroup 6 0x2810611688da5eb815663b815215f83dd055c00a79e8156443809e04188da5eb814a4cc41570028106027845a4c04107002973e027987a05b98ee0b197ae0c0810663c836e1f998ea2588155041d73e05b98ee0b197ae07a800a027830261e833204198ea25e87ed0dbcb422599b4a7af988a6288cde0db42c705b98ee5cf987a014800a027846205f81ca08297d602882c60e598f24248672036808a25e8ca6060a12a385811a63e891a62843975f598ee02780322d09b1e63e995a1b293ae1c793c50b1c09e002816e63b80324e4871e4e78b4242492ed05bd73e61e8052002809e03497ae05b87e663a896215c841a1fb98a22599eb263c90925f59d9632a8d460e5416f002809e2d180322329e7a1db41070149e161e940d308f80bb118817d002d73e027803262a800a0b197ae03498ee054810663c86720f58b161799d262089aba19e861a02e816e0448a2a3b940bb079840a0fa80b9041d73e00282c65eb80d202798aa0ea825a04183e26908ee50f8c0d263b98aa041800a0b197ae054867e0f7d9ba63a41075cf800a0b197ae03498ee05498aa079804a027897e0df840a112838e19f98a232e98ea04199ca1799d267ba98fa2c989a27a28b8a29e43ab63b815262a81e6027897e0df80324478efa1aa87061c798ea44891267498096193862a2c99a8e0e99d3e2e4844a212868e17387a9054ccfa63a86aa4e440d35cf98aa0b197ae079804a002809e0f7815263c83d60ea875660c906603443ab5cf98aa00282c65eb804a07983de05498f20f5809e25f83e244288be3b998fa28a83aa2a698ea74986de0fe43e3079804a0278032232840a112838e1ff98a232e97d604199ca1ec8541054c7025eb809e29080322718b3e191983263a98a241981060548cc232e8dca6729e8e7ba8a0223f98fa17e89a27648e2a3a18b1a3fd91250f7d73e62a82c65eb81e6012809e002897e33e98ea0e298f225186ce330838e22f98fa0eacb020f7438f102844a0548106628438b5eb809e2cf98326289066041815232e99ca7ba836f67d98f90b1c00a0a6c8da027416f25f837e40d8a99044d30e1c19311002d8aa5cf987a0f2800a072932e04498ee05b97ae61183ea3539ec105bd73e00298aa02789ce05b42274bc87064bd416f61e83ca014838e3538cb205b411307298aa61e83ca014809e04497ae611860a63a864663c894a1ae86ce3538cc21e6411362a987a0f2805208397d63c18caa32d8d46386811263c894a1e99ee610288b6418411362a987a0f2868a22998ea102836d02ecd8612c400b5cf98aa61e83ca00297ae0799105002d87a62a973e027803205f840a02e811263b82ea44787061c791224498616002906d044d87a62a88ca16f98f221687a502ed8aa02780321d9973e23285be1a198f1027c09e63d97ae02e8111065c21e60840bb02e809e5eb98f600c88ca065883263c8942089987a7a898ea01886b23de87961f18dce10284223969f3e628898667198fe311988a4ef899a0b18a4a2758b72383422700c88ca02e819620c98f202797ae63d843208984da19287c663a422709280f5065c0ba79e8195066c6b263a864633e4197065973e02e819a63c92e60f1988a14b99c614a854e15b932506ec40a0e9419b5cf80ba02797ae63d80322d2829a19198ea1ac911e4bc80d647b419702797ae5cf80ba63d8032065822679e8299065c09e5eb98f60e2855663a40bb02797ae63d80ba044c5ca63b40bb02e8112121973d05ecb3211c41131c080ba072809e5eb98f662a842e044817a18898ea19198f20f580d303487fe5f5417b02797ae63d819a17141135eb804a63d98aa10b987a0f28e7e3538cc618197d6034c22260840bb62a809e5eb98f602e98ee0ba86ae44740bb02e973e62a809e5eb98f600c88ca034847e7a898ea1b684f21db40d302e973e02797ae63d98aa10b8032232910a4c381d21ac84da5f598ea1db876218387d502ec09e5eb98f662a842e01281e6180911e44298ee1ac872611d98ea19198f22c389420f5906a44987fe622873a5f580ba06e409f63d8032034811208f820a08b98ee5f5809e115892a66e98ea19c86a64e4409f5cf987a027840a10798a2046967606098fa02281771cb98e9044c0d263d80321a6817e115987a10f98a210288ca5cf809e63b83e60bc8d4267281127bd97d5044c17e102845661e82f23548e1a35099ca392895610f98a228298fa7db817a62240d303482c2034807262a98f600c88ca05f8176046846e16885c216340d363d98aa5cf80d276098a2021811216783aa0ef988a14584fe14498fe63897ea09781965f58ada35b8d8e7ec41977b181950ead8f662a973e0349d82628a18a021811216798ee2c481ca3e597d60659ec662280a612c8d8235e8cae67280da00196cd065d8f662a98ee2c48b5a4d0411300c88ca05d80fe04497d607680a22b68d7233681960c890a1034d73e62a98f661e80520f2842a0bc8d4e32c80d262a816f3c1816d) (q (packedGroup 6 0x360847232b810203680de013996a6b1419363d98aa058800a02c819251741ff2be8125064c0a662a98f661e846e01482f23508d4e3928cb24d880da3c198fa07c97d626884de63b40b30ec83be61e973e14585125fa98fe27e865619998ea1eb8561001caee62a98f600198f22d88b5226683c202c819212797ae10b945e11d8d6a3ce97d5064d8aa0f098f6002800e61e842a517846e35a97d66778f3102ccaee00198f226698aa0f080625cf98f625080b2012d7ae079804a41a40b362a98f20f098f6250899a2bb89de7608e1a628a18a0b040635cf98f625098aa61e842a79287a5001d8aa63d800a00380b205880065cf81922688b3281198ee63a86a601897d603998f662a81622cc98ee268a04663a81fe01e9fe107fd8f620e9879064d8f662a81625178aee002800e2d698fa19884ae5f5809e323807a11f4007058945e2bb80a604998fa2cc98ee07c84ba3608d7a3528cae67282f261e817a04080da5eb800611196ce6284163102842e10a97ae7d5987902cd8aa00283b20ef987a5cf851201e897214597ea63f80b240ca04627d98ea199878e1eb8ced02cd6de5b5866227d84867ef80b2269414f029816103fc0fe043c00a003946503fc0fe5eb988a63d810e133814e057973d053c3b60f1987a63c819263e9822093821e63b80aa5f5410f002800e03f97ae47484be532814e54a40ff03f91d2622800a003822e5cf98f6043987a1159fde5328c4607f410f0ed946503fc10e03f843e00298fa0038332082823e5f598ee76186ca1bd952d0ccc43e05f410f0cc892a1159fde66e800a63d98f263f98ea003834608f822e63b973e51986a60434347115817d0ccc00a63d988a628987a003841e519953653283ba12f98f245b8b4a63b872254a430354d82eb003933d0b1c9ba0eb80266948ae50b0ca0e358429b26e8a362ce83ae14b852a0098ae669488627ad8ae90a2cf520a283ba0f197110a2d8725ce83b6621425f3019dae28b42272078521086c51a4d040f3009801603c419325c99ed061c8c6726417b268817325c89f505bded228d8a3e848416706492cd058c04a03641577498646633415305496fa0749701054c1da0799755049d9de4d841130768e71043d9ba63a83c683a988a370852e14484fe34397ea638854e7d3410710d8a3641141033728cae1e5829663a864663b40ff28d80ef10f9d9d039c21260840b7074919902bc44666a409f02b855101dc66205e40632c481e267684b267a88f9017c0b621040337ff93622a2895262298f263a89ae1919e65002c09e00280621f28062027800a03b97ae0c0987a01d98ee039805e04098f200c841a6289eb25f581d61e198ea25ea12a63e995a1b2815e4484033017807663b80e661e8062027800a03b97ae0c08032044930e03f86161c883ee1c798ea44285fe4c6821684a8ea5040c07663b987a018809e00280ee5eb83022d089661839ebe63a98a210680fd017c07663b80e661e809e002806203b97ae017830200c96d65b7840a11081626288cc232e8d4a38580fe63a860e01f865263c894a7a983ba6229f0263e891a5f5821667980b269640ff25886aa17d40e7027800a01880ee04197ad01dd87a027800a01880ee5eb848200c88ca1c08b4609283461da863a03f8a9601d9126447910a10698a27ac9ebe25d87a245e9d9238a8e867e48aa242e4077018809e2d1987a03f8a960028032232834619298ea03b97ae040841a05298a27af89761e898fe55a98221e397ea01d9e76039410303f800a00c88ca018809e2d1834619298ea197863a20c98f2092876a1c080ee5eb83021208a424c6930e0408aa22c890e23a341032a598fa04086fe78d884a21781862a441037ac875e62840ff002803223280620278b460d1864a63a883263c865e03b97ae01783021028442628873263e875e5f586d668940ef118a119018c00a02780ee25f807a0e980ee03f8062002809e04098ea749878a5eb98aa63b82ea14484fe5fa98e2016825e0e38cf60a24107049939103fc29a03b406300280ee01e809e25f83a600280ee7a898ea02781065eb806203f98f225185da1c098aa00c88ca102844a0dd4107119823205f40ff03b800a0279f42183846663a810202780ee0029f4211997ae18398ea018803223288de19881ca0e240ef62a800a02780325b596de61e810663b80ee5eb9846017810e63a85e6183897a3c891ca01f98f220886362528b161ae83ce7aa8d4e35498fa3318e1a28781623c689de03f988a264838224f8bc67fd410f61e805e0ba86aa0598cc2352839903bd8aa04198ee0ba987a002809e00c8c8201c97d603b98f22528b160f3932e043817e0609b4e089410f102844e628810e12c8d8235e8e56672890227740ef002810663b987a62a809e00c82c203b817d041d87a62a800a027803223281725eb9846017810619898f225287c1041d87a00c800a02781725eb805e61198aa23291ca63a839a3538cc667f97d608691d1002c09e) (packedGroup 6 0x83952a298832a3af8ed26b38dde73182ee2a8815e4dea1064dc415f29882560578702633420f0ea819b066820e30984a62bb800e0b3420f0668aee00381ca16285864ef82e205fa1462a5a039066c38e003819a02993ca162842600393ba072858605f931e1238e9629897a25ef93a22cba105066c38e0f880da161800e08393ce3e693e24c8819a1d098ce4f4420f00393322fb88ca537820e7ed43e300383e50e3c58a00383e21298aee0b3c1ca16182ce2a5838d0f8c00e0f8932e2279b7201243e310c84366dc874e226843e1c3858610f800e072817e5ee83e2052931e4c88fca53a443f00393be4ee93c23f2956910dc00e4e493aa4e98bee42785864c2443300393e24ed93de2fb909e83540ef0409daa03b41930648195109d3e60039665108d44600392dd054cbee0549cc50bdc00e0bd441f16c8101106dfda7a58eba16d441300393a503bc0ee4e143ff00393e64da9b964fa43fb1a08aaa125420f0838da905dc17647f43f72068d924338ed21f49d710fbcc6237c40ef4e38bee4df80ee3af9ace1519c95057c1020578102779827a48f43972df83950fac00e4c943e716293490f8d56a44a93150f7c00e4ce41b7003889606d43cf464800e44443cb44e800e44043c350d800e4b543bb469800e44643b7225928e09d82a61dca07a1a79d550eac58a55043a722180ee0e98ed22718dfe72b86710e9c3f603b404301092910e6d29220394450e5d84e6e7438f13298d5086c00e08685d50e2c00e147437700393310dcc00e55f9b964d6436f14d85310d1c00e0c193550ccd2e269e936d0c1c49269d42f74ea82f36e593550b1c00e4d042c300391326e591110a6d542779827a4ca42973f2933909fc00e4b3420f6ada06507fc00e074db964c9419b7ed8dae38e8daa6ad99762068b7e2219b7e77080ee30a9fba1e4827e2ed8bae2fc8a5e3834197003934d064c00e2fb810e836417700393ea6af92dd05cc1e207b96f1058c1ea5d4415f76a9295054daaa03b41270039345044c00e4d2410f16992cd040ccee4df40ef221a019034d132034912d036c00e47740d33f29179028c00e4b9400b003932d000c0ee0008196133400303b84c65cf800a63b810263c80ee5f580d20288002102845a61e90921e99f3a036410304098fa5cf80ee1318002118810e5eb410353c8001002d73e03b800200297d6034800e0409e7a03b410f0008966110845a6289a2a1ad9879040c4d2453845a0f940d3034800103bd8aa5cf800a00380ee63c83d651940ef000896668a973e62a988a0ef810d034c1de07398ee03497ad036c0020a580da5eb80522369879039c40a3e740df1029b1d032c53a7a640b329e817d02bca2a112897e41140a7596800e4f6406f17a85ee319403328a803239e405f5ae96ca10996a100ccc0e0c1400300080de01799c662a800a003803226e9ec60299f1202b8152032916d00cd9c662a800a00398f663e8afa54e98f667198aa63e8afa002800e2d48b5a68881625f594ca11197ae07484b63608d7e3228e4201b973e066803101bc66202c405f03b80de000987a63d895662a842a01b800a00394ca017847d01bc00a00389ba7b180a65f59f122bb973e0f28052044405f63d98aa10a8956002800e63e8afa039949e2d48b5a688868a01797d663a973e076806d039d8aa0f283ce03940ef00080de03b829a02940ff10c97ad03bc00a003946663e800263d96de5b580ee2bb8af22bd98f263b865a14e80fd03bc00261e80de63e800a00398f65b796d604090927c49a4a26f853a03b945a5eb8432532812605784cd049cb4e12f865e03d41035b796d626b9a227c3853a5f5973e14f804a2d2999205d98ed03fc53e51640e763c9f0e5cf40df002800e000852e14a854e15b9501032dec60b1825a1d29ecd02cc9ae05c40a726e82c6695409f10283fd01dc2f20bd886d018d16e013c00e443404b0329341001d12600391b1000c0fe63d988a62a800601398f22c383c2012800201e806251780765eb847602980b65f58d6a02798fa1368411029d8aa0f097ae63d8b0e63b81ee466915603997d501dd8aa63c83c251798f62c3800225084466288a0e1ca406303f988a001804e63c804a62a98f6000807a102a18a10b83a675e97ad000d8aa0f098f62c3987a10a8001012d8aa0f098f62c38942266973e018807601283c251780a663d8b0e3f58942266837211185166288c4663f8a0e35894be1ba89d901dd8aa63d840a862842e5eb9d7a7d4406363d98aa2c38061013c0fe622800662a98f600280b2013973e037947a2c48afa63b807663e40df013973e63d98aa058800a00180b2517987a11f80de63b866208c80e9037c162037865620e98e9037cb12529404f001800a62a80b263d8162003819201398ee07f98fa11c864663a80de5eb81e60539e921e540df01398ee003816202c81fe63e945e11198a228380de5f586e20838769037c1da12a404f02980b2058800e2c481f252c812612e98fa)))) (q (q (packedGroup 6 0x31c0c6038c0ce4d240c70128176038810200393460038bee21e8bb20209e5e2958e260578e3a0318b0e7e741032fb887a05f8082295810105fd5e24e1928e1619ac653290b638840e305d887a038812f003999a4d140e348f854a165817621e881682c8e226ad975a3879ace2fb8006038836a54f8bb2730831e2be981210e845e11497fe5dc8a265fe40e321e881682c8e226ad975a2918a4e3879ace34595d62fb81ca05f8b727308aa64ca8d9e205887a22a812e0b9818e3e1855a09b837a038417f20588ce58a417702981764f8800e59841770298196029817e05d4193029954505dc1924e392965329ac605d8e21064c586579417f029966a204817d063ddba82c417f233963105dd0be58c40a705d800e0299345051c14655a4177029953d051c2e61c540a7051800602982e9051c00654d80a705180a6044414755080a705180a621e9e2605d800e47e92cd05dc00e034415f476858647841478318e226ad80a60518d9216d83de2f382be230877a516882200241470039e26034d3021619325029d32a0349e268318e266ce8e2234594ca161950277680a648f829e0a894667038061029c87a2fd80828318e223459dda001836238788aa02994360be943a51086ae1a887565ab8069034d32a0349e26040d4ca1619501034c5ba3bb810221ea0c63888d167188b6e0af85b605180d20d541477b19fd904bc5e21dd8069034c8660b540c742b85d5029c3228404083590a0c5010da3a60f403739897fa34385027ec9815001c006020812d001c03604b80a604b80060c8800e010889e3d6880e49e404304b888a1e280060b6803600380c60348b7e6eb928a0108c2a3af8ed23488dfe362831a53283b61619265034c3220038399001c03604b8006029c5b209d400704b800e00180a600d944248380d22278f5a50d40d300384220be8395029de82019812d001c12e22280360038006510943a0f280a6227858a164942a85190a63478dda80c83c21a0815d029c00e50e888a20f8421001c146034812e00380a653285860019a4e213a05658595ce6599279034c0361068005029c036001840a165817e2a58de6132907a1ee403704b800e54f812e00380365328592161800602983220ac99a20039c2233b877220280c620392924a092662df86822fd9d5603440c70b6800e58b9b9a49f40a704b800e10780c604b800e00d94ca16482b2161800666887721e2880a02992924a082a649988ae1a08bf601a80d33448df23af879230d86b277640a71dc80c604b800e00d94ca16482b2161800666880d2108943e50a9b9e22b868201a8df100dc40a00180a61659c7a00d40c7031812d057e05650f403f09493a100dc8ba2278c020c299a2709815e1f687e200d803e69b869279c412f02983da04b415f300889e70987e269b8ac22ae84ee0ab414771e800504bd32a09f80d300185b67f69ec67a540a7694800501acbf60b98e05019c00e549400701a808201a800e01980a6227800646d9e4e586400701a80a6162806600180c6034889e793800e48f8146224800e58395ce0b9996e04b83c26ee9605051c00e6d483c216a95cd001cbb2164a146162800e46a83ce07088922ff83ba2279c3e81580063d391ad029c0a601a800e55f966e16c964e4a5800e0e599662988da257940a701a80a63f280d103bc8ee09d40d316c8ced031c00e54a40a7029806a00380c659298ce1d49615031c06a003829a4a440a701a800e019916d01ad346029806a03198ce23b835e1d481924dc40c70298c2601a8192479938e0a6937d029c06a029858a03184d64b440c7031833248040c72278f5a0bc40a705d938901ac5b201a8c2601980d27a082964ea406b01983e601a859285180a67a09b524ea9e824dc83460b140a70b0911501ac3e60ff9389019c06601a966a05795e22ff962a4e182e670b8d123468d1e3498dfa33a96124e1889222c928e031810263387021d3873606380a5031c14622487721b4884631885f21a5963a65781fa810406b019923e0318592019806a107938e532963205281ca05f80ed01ac066031806a16c81ca05f94ca052810206680ee4dc419b22081ca05f94ca052889e70fa05603b93820fe937903bc27a07d40c7057806601a80c64e3966e579889220f80ee59898ce159963d031c06a0578066031954203b98ce540819a223937220f960d066c7424dc856658140c755080c603b98ce1d387360668f8e13a9379066d3821599635031d35206d9daa577a12e040406b54a806704980da05780c60dc8c26164a146052848e072817e00385d636a850e14284fa1418dd65f197625e99786257806a019882a22099620bd889e0039c3e815832e4d783064f340c705785b20ff800e20681ca07f93d24db8b7e0fd8d922fd80c64ea8ed60e98dba1d38219057c19a057858a161966a5998bee58a93864a394ca298814678482563b4870234898ce0c3827a040415f083819a16194ca0b39632057938d0b3c58606694ca) (q (packedGroup 6 0xf9ca2a25982c50f8c6fa1bd87de768417305c8ad65d243db1f89b290f5d77260f842e60441732b5817102cc9a202c41f32b99c81078d56a45e87221c39689077c1e207596f5073c1de07341631f381f205843cf5af96e5073cad61f381ce5e6418f00d98f905fc0365b54047011817e2c3818d0f2c03686243c300d90650c9c3260b1418710281850edc40a416410b1028109031de0e031405b01680c506fc40a06f41b706d80c50ecc40a403403310280310eac40a7cf42df0b780c50b4c40a0b443a710299290e8c40a72a401f102801d0e7c40a413439b10284010e5c40a41442af0ab80c50e3c40a690437b102a1290dcc40a761417705d80c50d5e016031434f1028e790d2c40a787434710289350cfc40a62c433b1029f410ccc40a7d5432f1029e610cac40a72f432310296750c7c40a743431b102834d0c5de0a031431310299b90a0c40a0a0430f11980c50c2c45a03143070e780c50bec45603142f711280c50bcc44203142ef0fc80c50bac40a13042e310284c50b5ca7603142cf12f80c50b2c40a2a542c71028a99060c40a06042c311f80c50aeca8203142b711a80c505ac16a03140b328d826d008c02202c425f008825d0acc0220ce42af0089fc50a9c022818429f008977d0a6c0226a3429700894990a3c0227144283008967909bc02224f42674e89b824e9418759d81fd04cc02220081860cf8131095d7c638497b1094ca8603142270038f61088c46e61680c5086c0220e19db5083c41611d80c507fc47a2e580c507dd7d60d098e505fc48205f818d070c7121c79565069d6c65bb83d25a740a30289465011c04662d98c62bd98c9011c0462c28afe634404701198b9063d7322c18b12645417f2c08b16644412b6b39c964d1410b0489d86654886903fd8f603f987903ed97634583122f986d1034c81a6fb409321d8b8d00ac09200a98820a040cf2099f89026d74e5d1878e5c1409300a971a0ec972900ad736620986d006c02a006406b00d98ed016c83611f40472bc98bd00bc05a0e4802e272805900bc8ca01a82ca00b805a0bf80d200d88c616b82be6f19aca139929a06781a608482066e985762158c1e0248cee0a38266011839e051809a2e8879e0ad40936b18e2265d800e54f9b9e550406b0da806700d9821016c12a0169c7a01680d20af803623188ca003802e019836a01a8cee2e788060d2859a033907e420809258640cf21f800e042406b6b18e2265d8d1638782e621f88aa003877209e83121b480ce01a957d019c05a019802e0348a8600d84be03e8cee2e788a205f8c0a7de815b1449a85042cb8e54f40fb12f9ac638899763458e263878a860b9887e22a800e1dc827a0c486d2033966a55f94a21aa86b25869afe41d87560f598b9033cbfe0708e05019c8ca016803601991d101adbbe46d406700380d200b8ff201a82ca0af88c6024806501ac00e33b81f609e966259a8ede528405b003950200d80d200b82e66b18e226ad8e1e205840a21f88ca22a80fa2bb80ce2fd90560639aa20168c325b49822253806a3fb836a1a8810a29a81ca56040fb6b18e226ad8d163878d9e205840a21f88ca22a800e5508bf6415818e6a8805a30c96d2608800209b806a0da810a07282421a8815a36580f907ec2120da41f700395322ff9ac6388997634582e621f88aa00387720c486d232681c31a79529034c0d206fc5ae06f40d300b800e532800e5409ac63888d1600380d106fc2fe00d9cd106dc03624483a22a09f7903ec2e67768bf630c80fa156406b2258069020c87a020406f01b82b9066c89a08940570f58055064c94206f41570558cf905fc03648a417700187bd057c036683414700d852504bc0066c141030f19069029c00662a40931de84ee02440370018302029800e00d858a4c9803604080a60039c7a4779a7a4b34103029810204b9ade20480a600388d220ba0da4d3412f04980a5040c036029800e162851d029c0a64ca40db0d99771034cc1254a40a700d858a54082e621f8036164923e6b18e22345831609a94ca304814667c952500dc036044954200dc10202980d200d8195034c0a600d9545031d4ca003930100dc0c600d812e003817e03480060d8887a09f85a636d815e5d6842a10b9a3a157976a76097f5031c0a6031819606480c7031817e0018ec9031c17e161812e03180a621e80da205a0b23889ab65d68a420bf9aca6f185ae13981aa0678222087834e1608c22437817505fc0360fa812f04b85865328bee21e953e0208a6254a41776b29bc6088821e2d6412f540803700d812e029819504bc0a6551803721e812e001817e0da80a605d854a21e80c62bb923e205a0b23889ab65d6819a20595d6253a0b23889ab638796b221e88aa0b99056063806a3fb826e1a88a6a38c803505fc87a04b817d066d3861519b5505fc0c633c923e12f887a205a0b23889ab65d68a423879ace54f952673187563a64177152840a165415f3af87b63b440c703181030018301) (packedGroup 6 0x6a05a0028826185874219a9d9a260807d027c54a042401b002801a816807a017874218588268109f8a3ee808a02f401b03383861d080f200680f6002862a18588266ae9bda7e1829a10184f602740f303c80f7212a13a00240f30178742033807a03c83720f440f31bb86f61f788ea087820602f40cf1d098ce01e805e07f874203c9c9e022861603340f3810800901ec00a03c889a749884a1d08826742a04201e8f2e23d40f36dc8009017c05e2c9a106002405f01799a600240eb0e0837e01cce66028405f01780ea01c87420ae8ce208a88f606087de068405f1d0805e0ae98ce03d405f1d0830a017837e1f28b5e2878ac60a082020b1405f0c283222cb8a1e00f805e03c43231d083210c2c74225f830a0c8c3e22d79eb2097430b25f8b2e09542030df8c0622782a60c240f303c82c503ddd9a00240f322e8252227803103ac74203a80b3080822a23d80b223c40eb1d098ce76680e901fc7426338b622d3807e2639d9a03c81fe08b80e903cc0f60b380f20c8407f1d098ce72c807e1388e2e65743f31fe94590fac67200243e73f18009049c12654f42c30bf85ae13982c10f7c00a6dc884e693423f08f90c6795423f604982a08f97710f6dd3e00243d30b38b590eec3ea540439f2948161002c00a549439b01a816e1aa8305079c21a079816d0e2c2360194357095826708682660bc43430cc8175059c1665e8403700d8f690a2c0360a2414700d8145017c036017409f00d809d0cdc0360e6432f00d8355061c03606140c700d80c5083c036083431f00da0b502fc03602f431b00d9f590c5c0365c3410b00d810900fc03600f430b00d8c490c1c03663a42f300d987907fc03607f422300d82210b4c0365b442c300d85750adc0365be429f00d972d0a5c03663c427f00d988909cc0365f5426710a8161097c03679a400300d8001095c0362de424f086803656881b1086c03662a41fb2fb965107dd5861c2956d077c54a0cb41d300d9845073d6b6103405700d8b2a2cf823263a98aa5f598f263e80565cf41c733880fd06fc03631141bb00da0cd06cc0365cf40ff00d80fd06bc036422417700d8175010c24e010419b08a8041026c71a02681e609541970b88309062c7461cd83b905ec7e2750417705998a905cd53600b9329059c16605bc0365eb416710b816300d98f5055c0860c741535f281d65dc414f3948e5a3718cb283a814a053411b0468181051c10a28d8a1e088401700582d104fc036418408f25f808e06e412b28a897e0b141230f496c1044dbc607e9ac9043c1ca059410b60e822100fd0660ad4007002800e043933601381ca788835e6dc8852213884a316800600f9956042838a0d08579043c74e013800e00193321c398ed042db7221299560629e2200181f5013c00e042804e09f9e824cb410b04281266af85a6003875a633810e70f91e9043c00e12691f1042c00e0499abe43a40bf28e82c1027c6ee1be8342218401b00f835e1d0801a02781c623d80b32129835027c12280099a6549405b1f788f5006c7420068b360f881c6048884a849401b09c87426688006006809e02c81227eb805a401816d02cc74202c81521bc40b31d087de0d788f5027c3e60fc401b00f87426d0801a0dc833a0e586261858dee02c91a5006c09e1d0838602f807a006995e05e401b656801a2e940bf6d0803e1d0916e02cc1625d28172051409f1d0812206c80be7eba0020bd89720e1809e24580b22d6409f2099f8a0d78a9d00fc742042803e071810e04f81121d0810a048803e06c80be736809e7eba002001884a7478b3601681568108009043c112048810a00fa002669813e1d081b202f9cda02782727eb99a2001812a016810e066817504ac112048810a00fa0026698272668812905dc00e073939904ac482043812904fc1120488742042803e06c80be736809e177a0020bc82f604f816f849815321281c504fc00e66890066698e664bb403f05482ce00fa05a1d0838604f800609481760978b5904fd9a2042813d054c1121d083720e587de054821e23d41531d08112048831900fe05a04481221d0803e0ca82d22d3403f1d082ce00f82f62d8403f00f810a00199a20b3831604f403f044810a1d08abe00f8826185a0420229f4681a820682e403f044810a0489a06081800e00f827d051c1de5bf410f003810e4d341130448616002412b065841200385d204a8da5044c7421bc884a239811204299a2207813f00391de00393464d2934e4ce9d4e4b341131d099a285483e21f78ac605b839e3f4410b1d081128548ad21f687de736810a1bc885e0dc8175042c89e22e83360428fd210141130039346668800e04481d24d34113044874266880060e19bc604881ae04f829e2e882b104fc5ae00383de04f81522a884e6218a13a4cb413f6f181ae16b82fe00383864809b7e09a81be139813e0bb9ba6218821a0a599720c199e605183da25a898267593a9073c2664ea416307381610fcc0063388a39))) (q (q (packedGroup 6 0xee8e026b28ca20589dc6519408701b8896003802e026801a0f7802254a95462fb80862db8ba20ac83ba0b99aa23af82d23184087003802e54a801a008802e64385f2685826a226881e02180de23a82b205883ba83c9c71026c04a1e2806e003923e00b80ee058809a2e882b20ee8f8e54a409b00b98ce643804a02880f605d80d6041973501bc126003923e206809a00b80e271e839255183ba2ff8bb205e80a203e95322e794ae0a4813601289d2034961e3a78eae1669ace3428676771802204e815a01b40fb0b9800e5518bb22ff88b22229b862db813601280d23a880fa54a417b00b800e09a827a52b953104ec2e600b800e062952a04e802100dc17a019402f0c0802e00d40c715280c5064cb52012418f204800e4d3933a2ec9c3264b406303380621be418702c83e9060c0b2012417b072836505dc1ca13341730728369040c1ca0d74063040806102cc0b2018416f08e806105ac20601841670918061058c35a018415b06a8061055c19e018415305a8061053c22a01840770848061014c052018403300c8075052da5207c412b04a82f5050def20f3413f00c82dd04dc11606f411f00c832d046c0323f4411700c8251002c66e002410b1918009041c64a00241031cf800903fc63200240f318b8009039c9e200240df17f8009036c64200240b7208800902bd63200393c1026c2263fc408f0039405022c00a1d48061021c74e0024043025804101ecb5601240472d58045015c25a01840432629d265c780b900cc08600c804284c8c0e01583360f2405701580335ad803277a8079015c0860108056083407b236808604f4033021804205f80320f040570eda131010c08e010800a015807a0268016023884a227808a0f582121c09cba0708b62012408b01e808a005808e7608199026c08a01e8341023c07a33882ea05d407b228808a015889e2128c3e02b8ce200282ea0189d261c083c260c807a2d7a13a0ce808e02681e101ec3c20ca807902bc89e02280b6212805625f80da02b83c1036c702014837a01283da07040b7236808b015889e21280b6022836a036823609540db09781d27ac805201281c272e8009022c056227884a022826502dc3560158702227884a02d80da014804a070800a74f9cba0de80de085831619c40db0188ce20979eb205440b7015889e212808b0718702014804a070800a74f9cba6d3820a061405701a8056005824a0ba4057015808a04d8175022c06a0158136005808a02ac97e0ea408b0748b460928285021c0420ba40570158ce2005823201a4057227808603680562278171021c08a05980865ee83c207480b260c408701897a212280a1015c0560188ce212397a20ba805705b80aa01483560159d8230f83c9015c052228835606f9d2602183a2014805601a40ab012849208f408b120823d01dc35604a8175011c04601240530b380430198242005401f01a816e09f827208682962c580b5005c01e0ba80160e2801d008d336003952d005c04200880fe00580760074023005801e008805201dcb462d083e9014c022065801d008c01e0b8801601483ea0078b3a058802206c80760c1829605b827e063814e064405306b8162008801e25c82ea04180422d2816e09f818e01a80aa03c8271010c2e2007402300799c60ba802201080160cf83e9008c01e00582e20cf8b460fa40170058312008808a04681b9008c31203f801700280160b2815a05282860074017008801e2d18b421fa80520059d2609740532d18b4201496b6002817a20883f219e4023007826204080222d18b420d440230b280e60d28346056814a00841037d9877a098808a25e801e1fc861e186863218b81020b28346056828e0e941030eb8051007c10a06881d6022826225e9f66208801e060811604781ce04081da1fc861a18c81421038155073c2ca039828e07341db04281a207581020d48332095410304281a207582621d58101075c1d60768001070c1c207d41db07581a20b281d606880e607981a2075815a0fa81da79389e9079c1da1d48009075c1da042800a1d581d60d541db3388109075c3320fa41a3042835676083c9042c10a05d415b2278001055c8d60b141432138a220a38325042c3c20429832074410b050810a02c825a0ca8b5d052de4e00041432598a2a042838e0968b3e814410b01881e60a782b612381420529375040c06208681b20d581da055827103dc4a612840bb1458159014c05201dc29606c83c609f40530fa8aee01d81ca0b383120a582f206c805209f40770ba80620a581b209f806a07a816e0be80ba0bc807605840170059f61014c94a014810103cc21e01940b31d5800901fc826002407b436807a07581ee5f4407b15a97d9017c00e013934d016c37654a401b1d0805e01e801a01f806201682ce02c80bd033c616002405b1d0807e018805e01e801a03383b20dc80be0e5824201640cf088822e07f407f00281ca006807a017a01278e80be01f8b36841407f017807a) (packedGroup 5 0x53803e02f817a009805e7bf807a012405f014804a05980b9012c096007806e24b87820148082014809e01c83ea7d9835202d87fa1fd87f2516401f010804a0598076053837e01789267c4801d01bc18201480ea0fa8042031810604d806e0579dea01540c70518045020c0c6015406f0fa804201c803e2708351017c06e0148166053820e290811604d802e03b80e22fd81266e5808201780d503bc0f202e406f0148172042806e28d826e26e807b01d814e059801f014801d01bc10a01d8166047805201e86f629081160388bf6016802200b888e1a08c323af8ed21b99b2201b81620c08d3e03b410b014810a04e8052064413b3cf9dea01580970258049042c052042813a0548182015409354a95460248301012c186012405f017804905ec54a7f941770f98049051c54a051404f0138049044c1120ee40070018049050c54a050413f0ee813e0124117045804905cc04a15281b5000caee00040f715280f5057c54a101413b1529ed104dc2ae01241330c783b904bcaee68f412b7368049048c31a0ee411f1528a3d046c54a0d3410f6f183b9042c54a2b941070b5804903fc2fe0ee40fb2b1804903ccac201240e72d68049036c2ee0ee400b01f800902ecb5e01240b30398049025c0a20428106010828a01080da04180f204281a603296ea0489699003c00e7bb8271010dd26010809605c889a02e4097010801a23b9d25014c0520124043749851614480ba685884e01983620b09d2602e884e145851268580a202d96b605f83620af9a4e03d809602c8041025c126028804a27b80f9010c09674980ba2138cfe21280b601096b605f8052043860e03f80ca0db98ae5d083be623410f0df8b622d7830e04a82ae26d89b204c4103059806503ec9d20a5400f003810d03dc00e15140ef00391dd037c00e4d340d700393d501bc00e4b3402f0039329006c172019400f003806e0408065003c02e02298ce33b812601b800e501923e0b6801a0359b9a038408f69483b9006c02e33b800e48f806e50182a20b6952a04982aa00695462ec9bce0ee808e038811a03b8049023c7726e78bee0fb401b003923e037808e003802254c802e006804a003806e50182a255181262ec80ef29f80a1023c12603580e202382da0379b9a33b40df00b802206298cd023c06e02340d701b800e300815e501802e227811e09d812e2db9bad034c01a012409b2bb8175021c3de012406f01b8126003923e00b808654c827a6599b9e)) (q (packedGroup 4 0x408069002c00a01640070048006038401300480160a5400f003802d001c00601640130498012028400f006800e00780a5001c39e001401f0268005000c002001401704b8005004c9d2001400f1298005002c71e001c02e00283020038006037400b002805a7388e3636ea0c2028400f003801a002400f021800a00480d2003401300d800b019800a00788ca0d881820088012043815600980ae1c18069004cc5a00886c6060800a00788ca0d88052043811205a8016004802a02f80e60108aea02c83e900ac1262048a4204581fa03840270528131008c02200788ca0d88126060800a03f815a0338176018812a1bc8aa203e884a2178122037802603882a604f402700ea0c5007c02e0c0804e037800a023401700c83c1004c0da041820d002c0520028016053801202f811a00f4013014800a005814e059833a00480aa083401304681de011400b002801e00480a200a814e009402b014824d009c1660e68059004c052010860e00a80a1002c01e014800a0608025002c01e26b83ae03099e60028142004877a02d80c9004c12600789c60d89e9603d80920638301002c16e00789ae0eb80c20049f126338f82002402726b99e67c48055007c052007804a) (packedGroup 0 0x38006000800a854400f000800e022400b01f800300383020028002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23667 : (runProg 6 (evenMask 217) (s23667,get4 s23667 0) p23667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h27 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xab:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xad:=zu 25 1 [24,29,17] (by decide)
  have Xae:=zu 7 1 [6,5,3] (by decide)
  have Xag:=zu 21 1 [20,23,53] (by decide)
  have Xah:=zu 5 0 [7,13,21] (by decide)
  have Xai:=zu 7 1 [3,15,23] (by decide)
  have Xaj:=zu 14 1 [15,6,30] (by decide)
  have Xal:=zs 23 (by decide)
  have Xam:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xan:=zu 9 0 [13,1,41] (by decide)
  have Xap:=zl 23 1 [22,21,19,31,7] (by decide)
  have Xaq:=zl 6 1 [7,2,14,22,38] (by decide)
  have Xar:=zu 19 0 [18,23,51] (by decide)
  have Xat:=zu 21 0 [20,23,5] (by decide)
  have Xav:=zu 7 1 [6,3,15] (by decide)
  have Xaw:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xay:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xaz:=zl 14 1 [15,10,6,30,46] (by decide)
  have XaB:=zu 23 0 [21,31,55] (by decide)
  have XaC:=zu 6 0 [7,14,38] (by decide)
  have XaD:=zu 9 1 [1,25,41] (by decide)
  have XaE:=zl 17 0 [16,19,21,1,49] (by decide)
  have XaF:=zl 23 1 [21,19,31,7,55] (by decide)
  have XaG:=zu 7 0 [6,5,23] (by decide)
  have XaH:=zl 11 0 [9,15,3,27,43] (by decide)
  have XaI:=zu 19 0 [17,3,51] (by decide)
  have XaJ:=zu 21 0 [20,5,53] (by decide)
  have XaL:=zu 7 1 [6,15,39] (by decide)
  have XaM:=zs 14 (by decide)
  have XaO:=zu 21 1 [23,5,53] (by decide)
  have XaP:=zl 15 1 [14,13,11,31,47] (by decide)
  have XaR:=zu 23 0 [19,7,55] (by decide)
  have XaT:=zu 17 1 [21,25,49] (by decide)
  have XaU:=zl 3 0 [1,7,11,19,35] (by decide)
  have XaV:=zl 24 0 [25,28,16,8,56] (by decide)
  have XaW:=zu 7 0 [6,23,39] (by decide)
  have XaX:=zl 20 0 [21,22,16,4,52] (by decide)
  have XaZ:=zu 21 0 [17,5,53] (by decide)
  have Xba:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xbb:=zu 7 1 [5,3,39] (by decide)
  have Xbd:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xbe:=zl 5 1 [4,7,1,13,21] (by decide)
  have Xbf:=zu 9 0 [8,13,41] (by decide)
  have Xbh:=zl 23 0 [22,21,19,7,55] (by decide)
  have Xbi:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xbk:=zu 19 0 [18,17,23] (by decide)
  have Xbl:=zu 24 1 [25,28,8] (by decide)
  have Xbm:=zu 7 0 [3,23,39] (by decide)
  have Xbo:=zu 20 1 [21,28,52] (by decide)
  have Xbq:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xbs:=zu 25 1 [27,29,17] (by decide)
  have Xbt:=zu 7 1 [6,5,15] (by decide)
  have Xbv:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xbw:=zu 21 1 [20,17,5] (by decide)
  have Xbx:=zu 5 0 [7,13,37] (by decide)
  have Xby:=zu 7 1 [3,15,39] (by decide)
  have Xbz:=zl 14 1 [15,12,10,6,46] (by decide)
  have XbB:=zu 23 0 [21,19,31] (by decide)
  have XbC:=zl 5 1 [7,1,13,21,37] (by decide)
  have XbD:=zl 9 0 [8,11,1,25,41] (by decide)
  have XbE:=zs 3 (by decide)
  have XbF:=zl 23 1 [22,21,19,31,55] (by decide)
  have XbG:=zl 6 1 [4,2,14,22,38] (by decide)
  have XbH:=zl 11 0 [10,9,15,3,27] (by decide)
  have XbI:=zu 19 0 [18,3,51] (by decide)
  have XbK:=zu 21 0 [20,23,53] (by decide)
  have XbM:=zu 7 1 [6,3,23] (by decide)
  have XbN:=zl 13 0 [12,15,9,29,45] (by decide)
  have XbP:=zu 21 1 [23,17,5] (by decide)
  have XbQ:=zl 7 1 [6,5,3,15,39] (by decide)
  have XbR:=zl 14 1 [12,10,6,30,46] (by decide)
  have XbT:=zu 23 0 [21,7,55] (by decide)
  have XbU:=zl 6 0 [7,4,2,14,22] (by decide)
  have XbV:=zl 9 1 [8,11,13,1,41] (by decide)
  have XbW:=zl 17 0 [16,19,25,1,49] (by decide)
  have XbX:=zu 3 0 [7,11,19] (by decide)
  have XbY:=zs 24 (by decide)
  have XbZ:=zu 7 0 [6,5,39] (by decide)
  have Xca:=zs 12 (by decide)
  have Xcb:=zu 19 0 [23,3,51] (by decide)
  have Xcd:=zu 21 0 [23,17,5] (by decide)
  have Xcf:=zu 7 1 [6,23,39] (by decide)
  have Xcg:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xci:=zu 21 1 [17,5,53] (by decide)
  have Xcj:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xck:=zl 15 1 [14,13,7,31,47] (by decide)
  have Xcm:=zu 23 0 [31,7,55] (by decide)
  have Xcn:=zu 6 1 [7,2,14] (by decide)
  have Xcp:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xcq:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xcr:=zu 7 0 [5,3,23] (by decide)
  have Xcs:=zu 21 1 [20,23,17] (by decide)
  have Xct:=zs 5 (by decide)
  have Xcu:=zu 7 1 [5,15,23] (by decide)
  have Xcw:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xcx:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xcy:=zu 9 0 [11,13,1] (by decide)
  have XcA:=zl 23 0 [22,21,31,7,55] (by decide)
  have XcB:=zu 19 0 [18,17,3] (by decide)
  have XcC:=zu 24 1 [25,28,56] (by decide)
  have XcD:=zl 7 0 [6,5,3,15,23] (by decide)
  have XcF:=zl 20 1 [21,22,16,28,4] (by decide)
  have XcH:=zs 21 (by decide)
  have XcI:=zu 25 1 [27,29,9] (by decide)
  have XcJ:=zu 7 1 [6,5,23] (by decide)
  have XcL:=zu 21 1 [20,17,53] (by decide)
  have XcM:=zu 5 0 [7,21,37] (by decide)
  have XcN:=zu 7 1 [3,23,39] (by decide)
  have XcO:=zl 14 1 [15,12,10,30,46] (by decide)
  have XcQ:=zu 23 0 [21,19,7] (by decide)
  have XcR:=zs 6 (by decide)
  have XcS:=zl 23 1 [22,21,31,7,55] (by decide)
  have XcT:=zs 7 (by decide)
  have XcU:=zl 11 0 [10,9,15,27,43] (by decide)
  have XcV:=zu 19 0 [17,23,3] (by decide)
  have XcX:=zu 21 0 [20,17,5] (by decide)
  have XcZ:=zu 7 1 [6,3,39] (by decide)
  have Xda:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xdc:=zu 21 1 [23,17,53] (by decide)
  have Xdd:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xde:=zu 15 1 [14,7,47] (by decide)
  have Xdf:=zu 23 0 [19,31,7] (by decide)
  have Xdg:=zl 6 0 [7,4,2,22,38] (by decide)
  have Xdh:=zs 10 (by decide)
  have Xdi:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xdj:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xdk:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xdl:=zu 7 0 [6,3,23] (by decide)
  have Xdm:=zs 20 (by decide)
  have Xdo:=zu 21 0 [23,17,53] (by decide)
  have Xdq:=zu 7 1 [5,3,15] (by decide)
  have Xdr:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xds:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xdt:=zu 5 1 [4,7,21] (by decide)
  have Xdu:=zs 9 (by decide)
  have Xdv:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xdx:=zl 23 0 [22,21,19,31,7] (by decide)
  have Xdy:=zu 6 1 [7,14,38] (by decide)
  have XdA:=zl 18 0 [19,16,22,2,50] (by decide)
  have XdB:=zu 7 0 [5,3,39] (by decide)
  have XdC:=zl 20 0 [22,16,28,4,52] (by decide)
  have XdD:=zu 7 1 [5,15,39] (by decide)
  have XdE:=zu 14 1 [15,12,30] (by decide)
  have XdG:=zl 21 1 [20,17,29,5,53] (by decide)
  have XdH:=zl 5 1 [4,7,1,21,37] (by decide)
  have XdI:=zu 9 0 [11,13,41] (by decide)
  have XdK:=zl 23 0 [21,19,31,7,55] (by decide)
  have XdL:=zl 6 1 [7,4,2,22,38] (by decide)
  have XdN:=zu 19 0 [18,17,51] (by decide)
  have XdO:=zu 25 1 [24,27,29] (by decide)
  have XdP:=zl 7 0 [6,5,3,15,39] (by decide)
  have XdR:=zl 20 1 [21,22,16,28,52] (by decide)
  have XdS:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XdT:=zu 21 0 [20,23,17] (by decide)
  have XdV:=zu 7 1 [6,5,39] (by decide)
  have XdX:=zu 21 1 [20,5,53] (by decide)
  have XdY:=zu 5 0 [13,21,37] (by decide)
  have XdZ:=zu 7 1 [15,23,39] (by decide)
  have Xea:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xec:=zu 23 0 [21,31,7] (by decide)
  have Xed:=zu 6 0 [7,4,14] (by decide)
  have Xee:=zu 9 1 [8,25,41] (by decide)
  have Xef:=zl 23 1 [22,19,31,7,55] (by decide)
  have Xeg:=zu 7 0 [6,5,3] (by decide)
  have Xeh:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xei:=zu 19 0 [17,23,51] (by decide)
  have Xej:=zu 21 0 [20,17,53] (by decide)
  have Xel:=zu 7 1 [6,15,23] (by decide)
  have Xem:=zl 13 0 [15,9,5,29,45] (by decide)
  have Xep:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xeq:=zs 2 (by decide)
  have Xer:=zu 23 0 [19,31,55] (by decide)
  have Xes:=zu 6 1 [7,4,14] (by decide)
  have Xet:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xeu:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xev:=zu 7 0 [6,3,39] (by decide)
  have Xew:=zu 21 0 [23,5,53] (by decide)
  have Xey:=zu 7 1 [5,3,23] (by decide)
  have Xez:=zl 14 0 [15,12,6,30,46] (by decide)
  have XeB:=zl 21 1 [20,23,17,29,53] (by decide)
  have XeC:=zu 5 1 [7,1,21] (by decide)
  have XeD:=zu 9 0 [8,11,13] (by decide)
  have XeF:=zl 23 0 [22,21,19,31,55] (by decide)
  have XeH:=zl 18 1 [19,16,22,2,50] (by decide)
  have XeI:=zu 7 0 [5,23,39] (by decide)
  have XeJ:=zu 20 1 [21,28,4] (by decide)
  have XeK:=zu 21 1 [20,23,5] (by decide)
  have XeL:=zu 7 1 [5,23,39] (by decide)
  have XeM:=zu 14 1 [15,10,6] (by decide)
  have XeO:=zl 21 1 [23,17,29,5,53] (by decide)
  have XeP:=zl 5 1 [4,7,13,21,37] (by decide)
  have XeQ:=zu 23 1 [21,7,55] (by decide)
  have XeR:=zl 6 1 [7,4,14,22,38] (by decide)
  have XeS:=zu 19 0 [18,23,3] (by decide)
  have XeT:=zu 25 1 [24,27,17] (by decide)
  have XeU:=zl 7 0 [6,5,15,23,39] (by decide)
  have XeW:=zl 20 1 [21,22,16,4,52] (by decide)
  have XeX:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XeZ:=zu 33 1 [35,41,1] (by decide)
  have Xfa:=zs 39 (by decide)
  have Xfc:=zu 39 1 [38,47,55] (by decide)
  have Xfd:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xfg:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xfh:=zl 37 0 [36,33,45,53,5] (by decide)
  have Xfk:=zu 25 1 [27,17,9] (by decide)
  have Xfm:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xfo:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xfp:=zu 39 1 [35,47,7] (by decide)
  have Xfq:=zu 29 1 [25,21,61] (by decide)
  have Xfr:=zl 36 1 [37,38,32,52,4] (by decide)
  have Xfs:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xft:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xfu:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xfv:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xfy:=zu 39 0 [37,47,7] (by decide)
  have XfA:=zu 35 1 [39,51,3] (by decide)
  have XfC:=zc 11 (by decide)
  have XfD:=zu 30 0 [31,28,62] (by decide)
  have XfE:=zc 5 (by decide)
  have XfF:=zu 37 0 [36,53,5] (by decide)
  have XfG:=zl 41 1 [40,43,45,33,57] (by decide)
  have XfH:=zu 47 1 [43,39,15] (by decide)
  have XfI:=zu 38 1 [39,54,6] (by decide)
  have XfK:=zu 35 1 [34,33,51] (by decide)
  have XfL:=zl 28 1 [29,30,24,20,60] (by decide)
  have XfM:=zl 35 1 [34,33,39,51,3] (by decide)
  have XfP:=zu 37 0 [33,53,5] (by decide)
  have XfQ:=zl 41 1 [40,45,33,57,9] (by decide)
  have XfR:=zl 47 1 [46,45,39,63,15] (by decide)
  have XfS:=zs 33 (by decide)
  have XfT:=zl 38 1 [39,36,34,46,6] (by decide)
  have XfW:=zu 39 0 [38,37,47] (by decide)
  have XfX:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XfY:=zu 35 1 [33,39,51] (by decide)
  have XfZ:=zu 39 1 [38,47,7] (by decide)
  have Xga:=zu 29 1 [28,25,21] (by decide)
  have Xgd:=zs 38 (by decide)
  have Xgg:=zu 25 1 [27,17,57] (by decide)
  have Xgj:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xgk:=zu 35 1 [33,51,3] (by decide)
  have Xgl:=zu 39 1 [35,55,7] (by decide)
  have Xgm:=zc 4 (by decide)
  have Xgn:=zl 29 1 [28,31,21,13,61] (by decide)
  have Xgo:=zu 37 0 [36,39,33] (by decide)
  have Xgp:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xgq:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xgr:=zl 31 0 [29,27,23,15,63] (by decide)
  have Xgs:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xgt:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xgu:=zu 39 0 [37,55,7] (by decide)
  have Xgw:=zu 28 1 [29,20,12] (by decide)
  have Xgx:=zu 35 1 [43,51,3] (by decide)
  have Xgy:=zu 30 0 [31,14,62] (by decide)
  have Xgz:=zu 37 0 [39,33,53] (by decide)
  have XgA:=zl 41 1 [40,43,45,33,9] (by decide)
  have XgB:=zl 47 1 [46,45,43,39,63] (by decide)
  have XgC:=zu 38 1 [36,54,6] (by decide)
  have XgE:=zu 39 1 [38,35,47] (by decide)
  have XgF:=zl 28 1 [29,30,24,12,60] (by decide)
  have XgH:=zu 30 1 [28,14,62] (by decide)
  have XgI:=zl 37 0 [36,39,33,45,53] (by decide)
  have XgK:=zl 47 1 [46,43,39,63,15] (by decide)
  have XgL:=zl 38 1 [39,36,46,54,6] (by decide)
  have XgO:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XgP:=zu 39 0 [38,37,55] (by decide)
  have XgR:=zs 28 (by decide)
  have XgS:=zu 35 1 [33,39,3] (by decide)
  have XgT:=zu 39 1 [38,55,7] (by decide)
  have XgU:=zc 2 (by decide)
  have XgV:=zu 29 1 [28,25,61] (by decide)
  have XgX:=zs 41 (by decide)
  have XgY:=zs 47 (by decide)
  have XgZ:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xha:=zu 38 0 [39,54,6] (by decide)
  have Xhd:=zu 25 1 [27,9,57] (by decide)
  have Xhe:=zu 39 0 [38,55,7] (by decide)
  have Xhg:=zl 28 0 [29,24,20,12,60] (by decide)
  have Xhh:=zu 35 1 [39,43,51] (by decide)
  have Xhi:=zu 39 1 [47,55,7] (by decide)
  have Xhk:=zs 30 (by decide)
  have Xhl:=zu 37 0 [36,39,5] (by decide)
  have Xhm:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xho:=zu 39 0 [47,55,7] (by decide)
  have Xhp:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xhq:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xhr:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xht:=zu 30 0 [28,14,62] (by decide)
  have Xhu:=zu 37 0 [39,33,5] (by decide)
  have Xhv:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xhw:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xhx:=zu 38 1 [34,54,6] (by decide)
  have Xhz:=zu 39 1 [38,35,55] (by decide)
  have XhA:=zl 28 1 [29,30,20,12,60] (by decide)
  have XhB:=zl 35 1 [34,39,43,51,3] (by decide)
  have XhE:=zl 37 0 [36,39,33,45,5] (by decide)
  have XhH:=zl 38 1 [39,34,46,54,6] (by decide)
  have XhK:=zu 25 1 [27,29,57] (by decide)
  have XhM:=zu 39 0 [38,37,7] (by decide)
  have XhO:=zu 28 0 [30,24,20] (by decide)
  have XhP:=zu 35 1 [33,43,51] (by decide)
  have XhQ:=zu 39 1 [35,47,55] (by decide)
  have XhR:=zu 29 1 [28,21,61] (by decide)
  have XhS:=zu 41 0 [33,57,9] (by decide)
  have XhT:=zl 47 0 [46,45,43,39,15] (by decide)
  have XhU:=zl 31 0 [30,29,23,15,63] (by decide)
  have XhV:=zl 38 0 [39,36,34,46,54] (by decide)
  have XhY:=zu 39 0 [37,47,55] (by decide)
  have Xia:=zu 35 1 [39,43,3] (by decide)
  have Xic:=zu 30 0 [31,28,14] (by decide)
  have Xid:=zu 37 0 [36,33,5] (by decide)
  have Xif:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xig:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xii:=zu 37 0 [39,53,5] (by decide)
  have Xij:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xik:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xil:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xio:=zu 39 1 [38,35,7] (by decide)
  have Xip:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xiq:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xis:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xit:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xiw:=zu 33 1 [35,41,49] (by decide)
  have Xix:=zl 38 1 [36,34,46,54,6] (by decide)
  have XiA:=zu 26 1 [24,30,18] (by decide)
  have XiB:=zu 35 1 [33,39,43] (by decide)
  have XiF:=zu 10 1 [2,26,42] (by decide)
  have XiG:=zu 39 0 [38,47,55] (by decide)
  have XiH:=zu 21 1 [23,17,29] (by decide)
  have XiI:=zl 5 0 [4,7,1,13,21] (by decide)
  have XiJ:=zu 35 1 [33,43,3] (by decide)
  have XiL:=zu 3 0 [1,7,11] (by decide)
  have XiO:=zu 25 1 [17,9,57] (by decide)
  have XiP:=zl 5 0 [4,1,13,21,37] (by decide)
  have XiQ:=zu 28 1 [29,30,12] (by decide)
  have XiS:=zl 39 1 [38,37,35,47,7] (by decide)
  have XiT:=zu 6 1 [7,4,38] (by decide)
  have XiX:=zu 26 1 [27,30,10] (by decide)
  have XiY:=zl 14 0 [15,10,6,30,46] (by decide)
  have XiZ:=zl 39 0 [37,35,47,55,7] (by decide)
  have Xjc:=zu 30 1 [28,26,62] (by decide)
  have Xjd:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xjf:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xjg:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xjk:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xjm:=zu 39 0 [38,47,7] (by decide)
  have Xjn:=zl 5 0 [4,7,1,13,37] (by decide)
  have Xjp:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xjs:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xjt:=zl 39 1 [38,37,35,55,7] (by decide)
  have Xju:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xjv:=zu 24 1 [25,26,28] (by decide)
  have Xjy:=zl 20 0 [21,16,28,4,52] (by decide)
  have XjB:=zu 26 1 [27,30,58] (by decide)
  have XjC:=zu 35 1 [34,33,3] (by decide)
  have XjD:=zu 14 1 [15,12,6] (by decide)
  have XjF:=zl 35 1 [34,33,43,51,3] (by decide)
  have XjI:=zl 6 1 [7,4,2,14,38] (by decide)
  have XjJ:=zu 10 1 [8,26,42] (by decide)
  have XjK:=zl 3 1 [2,7,11,19,35] (by decide)
  have XjL:=zl 33 0 [32,35,37,49,1] (by decide)
  have XjN:=zl 33 1 [32,35,37,41,1] (by decide)
  have XjO:=zl 12 1 [13,14,8,4,28] (by decide)
  have XjQ:=zl 9 0 [8,13,1,25,41] (by decide)
  have XjS:=zu 3 0 [2,7,11] (by decide)
  have XjV:=zl 5 0 [4,7,1,21,37] (by decide)
  have XjW:=zl 1 1 [3,5,9,17,33] (by decide)
  have XjX:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xka:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xkc:=zu 26 1 [27,24,18] (by decide)
  have Xkd:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xkf:=zu 28 1 [29,20,60] (by decide)
  have Xkg:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xkh:=zu 24 1 [25,26,8] (by decide)
  have Xkm:=zu 21 1 [20,23,29] (by decide)
  have Xkn:=zu 5 0 [4,7,13] (by decide)
  have Xko:=zu 26 1 [27,18,10] (by decide)
  have Xkp:=zu 35 1 [34,39,3] (by decide)
  have Xks:=zu 30 1 [26,14,62] (by decide)
  have Xkt:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xku:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xkv:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xkw:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xkz:=zl 17 0 [16,19,21,25,1] (by decide)
  have XkA:=zu 3 0 [2,11,19] (by decide)
  have XkC:=zu 25 1 [29,17,9] (by decide)
  have XkF:=zu 21 1 [23,29,5] (by decide)
  have XkG:=zl 5 0 [4,7,13,21,37] (by decide)
  have XkH:=zu 28 1 [29,30,20] (by decide)
  have XkI:=zl 39 1 [38,37,35,47,55] (by decide)
  have XkK:=zu 17 1 [21,25,1] (by decide)
  have XkL:=zu 41 1 [43,33,57] (by decide)
  have XkM:=zu 47 1 [45,39,15] (by decide)
  have XkP:=zu 38 1 [39,34,6] (by decide)
  have XkQ:=zl 20 0 [21,22,16,28,4] (by decide)
  have XkT:=zu 26 1 [27,30,18] (by decide)
  have XkU:=zu 35 1 [34,33,39] (by decide)
  have XkV:=zl 39 0 [38,37,35,55,7] (by decide)
  have XkW:=zs 45 (by decide)
  have XkY:=zl 39 1 [37,35,47,55,7] (by decide)
  have XkZ:=zu 6 1 [2,14,38] (by decide)
  have Xla:=zu 30 1 [28,26,14] (by decide)
  have Xlb:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xlc:=zu 24 1 [25,26,56] (by decide)
  have Xlg:=zu 5 0 [7,1,13] (by decide)
  have Xlh:=zu 26 1 [27,18,58] (by decide)
  have Xli:=zu 35 1 [34,51,3] (by decide)
  have Xlk:=zu 9 0 [11,1,41] (by decide)
  have Xlo:=zu 10 1 [14,26,42] (by decide)
  have Xlp:=zs 4 (by decide)
  have Xlq:=zu 19 1 [18,23,3] (by decide)
  have Xlr:=zu 25 1 [24,27,9] (by decide)
  have Xls:=zu 11 1 [10,3,27] (by decide)
  have Xlt:=zs 19 (by decide)
  have Xlu:=zu 19 1 [18,3,51] (by decide)
  have Xlv:=zl 23 0 [22,19,31,7,55] (by decide)
  have Xlw:=zu 15 1 [14,11,47] (by decide)
  have Xly:=zu 3 1 [1,7,19] (by decide)
  have Xlz:=zu 11 1 [3,27,43] (by decide)
  have XlA:=zu 19 1 [17,27,3] (by decide)
  have XlB:=zu 23 1 [21,19,55] (by decide)
  have XlC:=zl 24 0 [25,26,28,16,56] (by decide)
  have XlD:=zu 9 1 [8,11,41] (by decide)
  have XlE:=zu 15 1 [11,7,47] (by decide)
  have XlG:=zs 11 (by decide)
  have XlH:=zu 3 1 [11,19,35] (by decide)
  have XlI:=zu 12 0 [13,4,44] (by decide)
  have XlJ:=zu 19 1 [23,27,51] (by decide)
  have XlK:=zu 23 1 [19,31,7] (by decide)
  have XlL:=zl 7 1 [5,3,15,23,39] (by decide)
  have XlM:=zu 14 1 [10,6,30] (by decide)
  have XlN:=zl 15 1 [14,13,11,7,47] (by decide)
  have XlO:=zl 3 0 [2,1,7,11,19] (by decide)
  have XlP:=zl 18 1 [19,16,22,26,50] (by decide)
  have XlQ:=zu 19 1 [18,17,27] (by decide)
  have XlR:=zu 19 1 [18,23,51] (by decide)
  have XlS:=zl 20 0 [21,22,16,28,52] (by decide)
  have XlT:=zu 25 1 [24,27,57] (by decide)
  have XlU:=zl 17 0 [16,19,21,25,49] (by decide)
  have XlV:=zu 3 1 [2,7,19] (by decide)
  have XlW:=zu 11 1 [9,15,3] (by decide)
  have XlX:=zu 19 1 [17,23,27] (by decide)
  have XlY:=zu 15 1 [14,7,31] (by decide)
  have Xmb:=zu 17 1 [19,21,25] (by decide)
  have Xmc:=zu 3 1 [1,7,35] (by decide)
  have Xmd:=zl 11 1 [10,9,15,3,43] (by decide)
  have Xme:=zu 19 1 [17,27,51] (by decide)
  have Xmf:=zu 23 1 [21,31,7] (by decide)
  have Xmg:=zu 15 1 [11,31,47] (by decide)
  have Xmh:=zs 18 (by decide)
  have Xmi:=zu 12 0 [13,28,44] (by decide)
  have Xmj:=zu 19 1 [23,3,51] (by decide)
  have Xmk:=zu 23 1 [19,31,55] (by decide)
  have Xml:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xmm:=zl 3 0 [2,1,7,11,35] (by decide)
  have Xmo:=zu 19 1 [18,17,3] (by decide)
  have Xmp:=zu 19 1 [18,27,3] (by decide)
  have Xmq:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xmr:=zu 15 1 [14,11,7] (by decide)
  have Xms:=zu 3 1 [2,7,35] (by decide)
  have Xmt:=zu 11 1 [15,3,27] (by decide)
  have Xmu:=zu 19 1 [17,23,3] (by decide)
  have Xmv:=zu 23 1 [21,19,31] (by decide)
  have Xmx:=zu 17 1 [19,25,49] (by decide)
  have Xmy:=zu 3 1 [7,11,35] (by decide)
  have Xmz:=zu 19 1 [17,3,51] (by decide)
  have XmA:=zu 5 0 [4,7,37] (by decide)
  have XmB:=zu 23 1 [21,31,55] (by decide)
  have XmC:=zl 7 1 [6,5,15,23,39] (by decide)
  have XmD:=zu 9 1 [11,1,25] (by decide)
  have XmE:=zu 15 1 [7,31,47] (by decide)
  have XmF:=zl 11 0 [10,9,15,3,43] (by decide)
  have XmG:=zu 19 1 [27,3,51] (by decide)
  have XmH:=zu 23 1 [19,7,55] (by decide)
  have XmI:=zl 8 0 [9,10,12,24,40] (by decide)
  have XmJ:=zu 11 1 [10,9,27] (by decide)
  have XmK:=zl 18 1 [19,16,26,2,50] (by decide)
  have XmM:=zu 19 1 [18,17,51] (by decide)
  have XmN:=zu 19 1 [18,27,51] (by decide)
  have XmO:=zl 13 0 [12,9,5,29,45] (by decide)
  have XmP:=zu 15 1 [14,11,31] (by decide)
  have XmQ:=zu 25 1 [24,17,57] (by decide)
  have XmS:=zu 3 1 [2,11,35] (by decide)
  have XmT:=zu 11 1 [15,27,43] (by decide)
  have XmU:=zu 19 1 [17,23,51] (by decide)
  have XmV:=zu 23 1 [21,19,7] (by decide)
  have XmW:=zu 9 1 [8,11,25] (by decide)
  have XmX:=zu 15 1 [14,31,47] (by decide)
  have XmY:=zu 3 1 [7,19,35] (by decide)
  have XmZ:=zu 12 0 [13,14,44] (by decide)
  have Xna:=zu 19 1 [23,27,3] (by decide)
  have Xnb:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xnc:=zu 9 1 [11,25,41] (by decide)
  have Xnd:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xne:=zu 19 1 [18,17,23] (by decide)
  have Xnf:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xng:=zu 23 1 [31,7,55] (by decide)
  have Xnh:=zu 6 1 [4,14,38] (by decide)
  have Xni:=zl 15 1 [14,11,7,31,47] (by decide)
  have Xnj:=zu 11 1 [10,15,27] (by decide)
  have Xnk:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xnl:=zl 4 0 [5,6,12,20,36] (by decide)
  have Xnm:=zu 19 1 [18,23,27] (by decide)
  have Xnn:=zp true [14,22,28] [] 0 0 (by decide)
  have Xno:=zp false [15,23,29] [] 0 0 (by decide)
  have Xnq:=zp true [22,28,31] [] 0 0 (by decide)
  have Xnr:=zb 11 1 (by decide)
  have Xns:=zp true [28,59,61] [] 0 0 (by decide)
  have Xnt:=zb 41 5 (by decide)
  have Xnu:=zu 55 0 [54,51,23] (by decide)
  have Xnv:=zp true [14,31,55] [] 0 0 (by decide)
  have Xnw:=zp false [15,57,63] [] 0 0 (by decide)
  have Xnx:=zl 61 1 [60,63,57,53,45] (by decide)
  have Xny:=zp true [22,31,61] [] 0 0 (by decide)
  have XnA:=zb 17 0 (by decide)
  have XnB:=zs 53 (by decide)
  have XnC:=zu 55 1 [53,51,23] (by decide)
  have XnD:=zp false [18,23,63] [] 0 0 (by decide)
  have XnE:=zb 0 0 (by decide)
  have XnF:=zp true [7,22,55] [] 0 0 (by decide)
  have XnG:=zp true [22,38,41] [] 0 0 (by decide)
  have XnI:=zb 23 2 (by decide)
  have XnJ:=zp true [11,31,38] [] 0 0 (by decide)
  have XnK:=zu 53 1 [55,49,21] (by decide)
  have XnL:=zp false [5,17,53] [] 0 0 (by decide)
  have XnM:=zu 57 0 [59,49,41] (by decide)
  have XnN:=zp true [22,59,61] [] 0 0 (by decide)
  have XnP:=zu 54 1 [55,50,62] (by decide)
  have XnQ:=zb 61 1 (by decide)
  have XnS:=zp false [15,23,63] [] 0 0 (by decide)
  have XnU:=zp true [22,28,47] [] 0 0 (by decide)
  have XnV:=zb 13 0 (by decide)
  have XnX:=zb 44 4 (by decide)
  have XnY:=zu 55 0 [53,39,23] (by decide)
  have XnZ:=zp false [17,18,63] [] 0 0 (by decide)
  have Xoa:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xoc:=zb 17 5 (by decide)
  have Xod:=zp true [11,22,47] [] 0 0 (by decide)
  have Xoe:=zp true [31,47,55] [] 0 0 (by decide)
  have Xof:=zu 53 0 [55,61,37] (by decide)
  have Xog:=zb 51 1 (by decide)
  have Xoh:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xoi:=zp false [20,23,29] [] 0 0 (by decide)
  have Xoj:=zb 0 4 (by decide)
  have Xok:=zp true [7,28,31] [] 0 0 (by decide)
  have Xol:=zp true [22,41,47] [] 0 0 (by decide)
  have Xom:=zs 50 (by decide)
  have Xon:=zp true [11,31,61] [] 0 0 (by decide)
  have Xoo:=zp true [41,47,59] [] 0 0 (by decide)
  have Xop:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xoq:=zp false [5,20,53] [] 0 0 (by decide)
  have Xor:=zu 57 1 [56,41,25] (by decide)
  have Xos:=zb 6 1 (by decide)
  have Xot:=zu 51 0 [55,59,19] (by decide)
  have Xou:=zp false [29,63] [40] 0 0 (by decide)
  have Xov:=zu 54 1 [50,62,38] (by decide)
  have Xow:=zb 61 4 (by decide)
  have Xox:=zp false [6,23,63] [] 0 0 (by decide)
  have Xoy:=zp true [14,22,61] [] 0 0 (by decide)
  have Xoz:=zp false [15,29,63] [] 0 0 (by decide)
  have XoB:=zp true [22,28,62] [] 0 0 (by decide)
  have XoD:=zb 13 4 (by decide)
  have XoF:=zb 47 1 (by decide)
  have XoG:=zl 55 0 [54,53,63,39,23] (by decide)
  have XoH:=zp false [17,23,29] [] 0 0 (by decide)
  have XoI:=zl 62 0 [63,60,58,46,30] (by decide)
  have XoK:=zb 18 5 (by decide)
  have XoL:=zp true [11,22,62] [] 0 0 (by decide)
  have XoM:=zp true [31,55,62] [] 0 0 (by decide)
  have XoN:=zu 53 0 [61,37,21] (by decide)
  have XoO:=zp false [5,9,63] [] 0 0 (by decide)
  have XoP:=zl 55 1 [53,51,63,39,23] (by decide)
  have XoQ:=zp true [19,31,62] [] 0 0 (by decide)
  have XoR:=zp false [20,29,63] [] 0 0 (by decide)
  have XoS:=zp true [7,28,62] [] 0 0 (by decide)
  have XoU:=zs 54 (by decide)
  have XoV:=zb 59 1 (by decide)
  have XoW:=zp false [5,23,63] [] 0 0 (by decide)
  have XoX:=zp false [24,29,63] [] 0 0 (by decide)
  have XoY:=zb 7 0 (by decide)
  have XoZ:=zp true [28,31,59] [] 0 0 (by decide)
  have Xpa:=zu 51 1 [50,55,35] (by decide)
  have Xpb:=zb 38 0 (by decide)
  have Xpc:=zp false [30,57] [46] 0 1 (by decide)
  have Xpd:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xpe:=zb 62 1 (by decide)
  have Xpf:=zp false [9,15,63] [] 0 0 (by decide)
  have Xpg:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xph:=zp true [14,28,55] [] 0 0 (by decide)
  have Xpi:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xpj:=zp true [22,31,41] [] 0 0 (by decide)
  have Xpk:=zb 14 2 (by decide)
  have Xpm:=zc 10 (by decide)
  have Xpn:=zp false [3,23,51] [] 0 0 (by decide)
  have Xpo:=zu 55 1 [54,51,39] (by decide)
  have Xpp:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xpr:=zp true [11,28,55] [] 0 0 (by decide)
  have Xps:=zu 53 1 [52,55,61] (by decide)
  have Xpt:=zp false [5,15,63] [] 0 0 (by decide)
  have Xpu:=zu 57 0 [56,59,61] (by decide)
  have Xpv:=zp true [19,47,55] [] 0 0 (by decide)
  have Xpw:=zp false [23,33,63] [] 0 0 (by decide)
  have Xpx:=zb 3 4 (by decide)
  have Xpy:=zp true [7,31,55] [] 0 0 (by decide)
  have Xpz:=zp true [22,47,62] [] 0 0 (by decide)
  have XpB:=zb 31 3 (by decide)
  have XpC:=zp false [15,63] [40] 0 0 (by decide)
  have XpD:=zl 54 0 [55,52,50,62,22] (by decide)
  have XpF:=zp false [29,51,63] [] 0 0 (by decide)
  have XpG:=zb 9 0 (by decide)
  have XpH:=zb 41 0 (by decide)
  have XpI:=zu 55 0 [54,53,51] (by decide)
  have XpJ:=zp true [14,19,59] [] 0 0 (by decide)
  have XpL:=zp true [14,22,31] [] 0 0 (by decide)
  have XpM:=zp false [15,23,51] [] 0 0 (by decide)
  have XpO:=zb 11 2 (by decide)
  have XpP:=zp true [11,14,22] [] 0 0 (by decide)
  have XpR:=zp false [3,9,63] [] 0 0 (by decide)
  have XpS:=zu 55 0 [54,39,23] (by decide)
  have XpT:=zp true [14,31,61] [] 0 0 (by decide)
  have XpU:=zp false [17,18,23] [] 0 0 (by decide)
  have XpV:=zl 61 1 [60,63,57,53,29] (by decide)
  have XpW:=zp true [7,19,22] [] 0 0 (by decide)
  have XpX:=zp true [22,31,62] [] 0 0 (by decide)
  have XpZ:=zb 17 1 (by decide)
  have Xqa:=zp true [31,41,55] [] 0 0 (by decide)
  have Xqb:=zb 48 4 (by decide)
  have Xqc:=zp false [3,33,63] [] 0 0 (by decide)
  have Xqd:=zu 55 1 [53,39,23] (by decide)
  have Xqe:=zp true [19,22,62] [] 0 0 (by decide)
  have Xqf:=zp false [18,29,51] [] 0 0 (by decide)
  have Xqg:=zp true [7,22,59] [] 0 0 (by decide)
  have Xqi:=zb 23 4 (by decide)
  have Xqj:=zp true [11,31,41] [] 0 0 (by decide)
  have Xqk:=zu 53 1 [55,61,21] (by decide)
  have Xql:=zb 55 3 (by decide)
  have Xqm:=zp true [21,22,28] [] 0 0 (by decide)
  have Xqn:=zp true [22,59,62] [] 0 0 (by decide)
  have Xqo:=zs 51 (by decide)
  have Xqp:=zp true [11,59,61] [] 0 0 (by decide)
  have Xqq:=zp false [17,63] [46] 0 1 (by decide)
  have Xqr:=zu 54 1 [55,50,38] (by decide)
  have Xqs:=zc 7 (by decide)
  have Xqt:=zp false [5,57,63] [] 0 0 (by decide)
  have Xqu:=zp true [14,22,47] [] 0 0 (by decide)
  have Xqv:=zp false [15,24,63] [] 0 0 (by decide)
  have Xqx:=zp true [22,28,55] [] 0 0 (by decide)
  have Xqy:=zb 13 1 (by decide)
  have Xqz:=zp true [11,14,41] [] 0 0 (by decide)
  have XqA:=zb 44 5 (by decide)
  have XqB:=zp false [3,17,51] [] 0 0 (by decide)
  have XqC:=zu 55 0 [51,39,23] (by decide)
  have XqD:=zp true [14,55,59] [] 0 0 (by decide)
  have XqE:=zp false [17,20,23] [] 0 0 (by decide)
  have XqF:=zl 61 1 [63,57,53,45,29] (by decide)
  have XqH:=zb 18 0 (by decide)
  have XqI:=zp true [11,22,55] [] 0 0 (by decide)
  have XqJ:=zu 53 0 [55,61,21] (by decide)
  have XqK:=zb 51 2 (by decide)
  have XqL:=zp false [20,23,53] [] 0 0 (by decide)
  have XqM:=zp true [22,41,55] [] 0 0 (by decide)
  have XqO:=zb 24 4 (by decide)
  have XqP:=zp true [11,31,62] [] 0 0 (by decide)
  have XqQ:=zl 53 1 [52,55,61,37,21] (by decide)
  have XqR:=zp false [5,23,29] [] 0 0 (by decide)
  have XqS:=zu 57 1 [61,49,41] (by decide)
  have XqT:=zb 6 2 (by decide)
  have XqU:=zp true [7,55,62] [] 0 0 (by decide)
  have XqV:=zp true [28,31,41] [] 0 0 (by decide)
  have XqW:=zb 37 1 (by decide)
  have XqX:=zp false [29,63] [40] 1 0 (by decide)
  have XqY:=zb 61 5 (by decide)
  have XqZ:=zp false [6,29,63] [] 0 0 (by decide)
  have Xra:=zp true [14,22,62] [] 0 0 (by decide)
  have Xrb:=zp false [15,30,63] [] 0 0 (by decide)
  have Xrc:=zs 61 (by decide)
  have Xre:=zb 13 5 (by decide)
  have Xrf:=zp true [11,19,22] [] 0 0 (by decide)
  have Xrh:=zb 47 2 (by decide)
  have Xri:=zp false [3,18,51] [] 0 0 (by decide)
  have Xrj:=zu 55 1 [54,53,51] (by decide)
  have Xrk:=zp true [19,22,31] [] 0 0 (by decide)
  have Xrl:=zp false [17,23,51] [] 0 0 (by decide)
  have Xrm:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xrn:=zp true [7,21,62] [] 0 0 (by decide)
  have Xrp:=zb 20 0 (by decide)
  have Xrq:=zp true [11,28,31] [] 0 0 (by decide)
  have Xrr:=zp true [31,59,61] [] 0 0 (by decide)
  have Xrs:=zp false [5,15,29] [] 0 0 (by decide)
  have Xru:=zp false [23,29,53] [] 0 0 (by decide)
  have Xrv:=zb 3 0 (by decide)
  have Xrw:=zp true [22,47,55] [] 0 0 (by decide)
  have Xry:=zb 31 0 (by decide)
  have Xrz:=zb 59 2 (by decide)
  have XrA:=zl 57 1 [56,59,61,49,41] (by decide)
  have XrB:=zp false [29,30,63] [] 0 0 (by decide)
  have XrC:=zp true [28,31,62] [] 0 0 (by decide)
  have XrD:=zu 51 1 [49,55,35] (by decide)
  have XrE:=zb 38 3 (by decide)
  have XrF:=zp false [30,63] [46] 0 1 (by decide)
  have XrG:=zl 54 1 [55,50,62,38,22] (by decide)
  have XrH:=zp false [9,23,63] [] 0 0 (by decide)
  have XrI:=zl 59 0 [57,63,51,43,27] (by decide)
  have XrJ:=zp false [15,51,63] [] 0 0 (by decide)
  have XrK:=zl 61 0 [60,57,53,45,29] (by decide)
  have XrL:=zp true [7,14,22] [] 0 0 (by decide)
  have XrM:=zp true [22,31,47] [] 0 0 (by decide)
  have XrN:=zb 14 3 (by decide)
  have XrO:=zp true [11,21,62] [] 0 0 (by decide)
  have XrP:=zp true [31,38,55] [] 0 0 (by decide)
  have XrR:=zb 47 5 (by decide)
  have XrS:=zp false [3,23,63] [] 0 0 (by decide)
  have XrT:=zu 55 1 [54,51,23] (by decide)
  have XrU:=zp true [19,22,47] [] 0 0 (by decide)
  have XrV:=zp false [17,29,53] [] 0 0 (by decide)
  have XrW:=zl 62 1 [63,60,54,46,30] (by decide)
  have XrY:=zb 20 5 (by decide)
  have XrZ:=zp true [11,28,62] [] 0 0 (by decide)
  have Xsa:=zu 53 1 [52,55,21] (by decide)
  have Xsb:=zb 54 0 (by decide)
  have Xsc:=zp false [5,17,20] [] 0 0 (by decide)
  have Xsd:=zu 57 0 [56,59,41] (by decide)
  have Xse:=zp true [7,31,62] [] 0 0 (by decide)
  have Xsf:=zp true [22,55,59] [] 0 0 (by decide)
  have Xsg:=zb 31 4 (by decide)
  have Xsh:=zp true [11,47,59] [] 0 0 (by decide)
  have Xsi:=zp false [15,63] [46] 0 1 (by decide)
  have Xsj:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xsk:=zc 0 (by decide)
  have Xsl:=zp false [29,53,63] [] 0 0 (by decide)
  have Xsm:=zb 41 1 (by decide)
  have Xsn:=zu 55 0 [54,53,39] (by decide)
  have Xso:=zp true [14,19,62] [] 0 0 (by decide)
  have Xsr:=zb 11 4 (by decide)
  have Xss:=zp true [11,14,28] [] 0 0 (by decide)
  have Xsu:=zb 44 0 (by decide)
  have Xsv:=zp false [3,17,18] [] 0 0 (by decide)
  have Xsw:=zu 55 0 [53,51,39] (by decide)
  have Xsx:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xsz:=zb 17 2 (by decide)
  have XsA:=zp true [31,41,61] [] 0 0 (by decide)
  have XsB:=zb 48 5 (by decide)
  have XsC:=zp false [3,39,63] [] 0 0 (by decide)
  have XsD:=zu 55 1 [51,39,23] (by decide)
  have XsE:=zp false [18,29,63] [] 0 0 (by decide)
  have XsF:=zp true [7,22,61] [] 0 0 (by decide)
  have XsH:=zb 24 0 (by decide)
  have XsI:=zp true [11,31,55] [] 0 0 (by decide)
  have XsJ:=zu 53 1 [49,61,21] (by decide)
  have XsK:=zc 9 (by decide)
  have XsL:=zp false [5,20,23] [] 0 0 (by decide)
  have XsM:=zp true [21,22,31] [] 0 0 (by decide)
  have XsN:=zp true [22,61,62] [] 0 0 (by decide)
  have XsO:=zp true [11,61,62] [] 0 0 (by decide)
  have XsP:=zu 54 1 [55,62,38] (by decide)
  have XsQ:=zb 61 2 (by decide)
  have XsS:=zp true [14,22,55] [] 0 0 (by decide)
  have XsT:=zp false [15,29,53] [] 0 0 (by decide)
  have XsV:=zp true [22,28,59] [] 0 0 (by decide)
  have XsW:=zb 13 2 (by decide)
  have XsX:=zp true [11,14,47] [] 0 0 (by decide)
  have XsY:=zp false [3,17,63] [] 0 0 (by decide)
  have XsZ:=zp true [14,59,61] [] 0 0 (by decide)
  have Xta:=zp false [17,20,29] [] 0 0 (by decide)
  have Xtb:=zs 62 (by decide)
  have Xtc:=zb 18 1 (by decide)
  have Xtd:=zp true [11,22,59] [] 0 0 (by decide)
  have Xte:=zp true [31,55,59] [] 0 0 (by decide)
  have Xtf:=zu 53 0 [55,37,21] (by decide)
  have Xtg:=zb 51 4 (by decide)
  have Xth:=zp false [5,6,39] [] 0 0 (by decide)
  have Xti:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xtj:=zp true [19,31,47] [] 0 0 (by decide)
  have Xtl:=zb 24 5 (by decide)
  have Xtm:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xtn:=zu 57 1 [61,49,25] (by decide)
  have Xto:=zb 6 4 (by decide)
  have Xtp:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xtq:=zb 37 3 (by decide)
  have Xtr:=zp false [29,63] [46] 0 0 (by decide)
  have Xts:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xtt:=zb 62 0 (by decide)
  have Xtu:=zl 59 0 [58,57,63,51,27] (by decide)
  have Xtv:=zp true [14,28,31] [] 0 0 (by decide)
  have Xtw:=zp false [15,39,63] [] 0 0 (by decide)
  have Xtx:=zb 14 0 (by decide)
  have Xtz:=zb 47 3 (by decide)
  have XtA:=zp false [3,18,63] [] 0 0 (by decide)
  have XtB:=zu 55 1 [54,53,39] (by decide)
  have XtC:=zp false [17,23,53] [] 0 0 (by decide)
  have XtD:=zl 62 0 [63,58,54,46,30] (by decide)
  have XtE:=zp true [7,22,28] [] 0 0 (by decide)
  have XtG:=zb 20 1 (by decide)
  have XtH:=zp true [31,59,62] [] 0 0 (by decide)
  have XtI:=zp false [5,15,30] [] 0 0 (by decide)
  have XtJ:=zl 56 1 [57,58,60,40,24] (by decide)
  have XtK:=zp false [23,29,63] [] 0 0 (by decide)
  have XtL:=zb 3 1 (by decide)
  have XtM:=zp true [22,47,59] [] 0 0 (by decide)
  have XtO:=zb 31 1 (by decide)
  have XtP:=zp true [11,41,47] [] 0 0 (by decide)
  have XtQ:=zp false [9,30] [46] 0 1 (by decide)
  have XtR:=zu 54 0 [55,62,38] (by decide)
  have XtS:=zc 8 (by decide)
  have XtT:=zp false [5,29,53] [] 0 0 (by decide)
  have XtU:=zs 58 (by decide)
  have XtV:=zp true [21,22,61] [] 0 0 (by decide)
  have XtW:=zp false [29,33,63] [] 0 0 (by decide)
  have XtX:=zb 7 3 (by decide)
  have XtY:=zl 54 1 [52,50,62,38,22] (by decide)
  have XtZ:=zp false [9,29,63] [] 0 0 (by decide)
  have Xua:=zs 60 (by decide)
  have Xub:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xuc:=zp true [7,14,31] [] 0 0 (by decide)
  have Xud:=zp true [22,31,55] [] 0 0 (by decide)
  have Xue:=zb 14 4 (by decide)
  have Xuf:=zp true [11,22,28] [] 0 0 (by decide)
  have Xug:=zp true [31,38,59] [] 0 0 (by decide)
  have Xui:=zb 48 0 (by decide)
  have Xuj:=zu 55 1 [54,39,23] (by decide)
  have Xuk:=zp true [19,22,55] [] 0 0 (by decide)
  have Xul:=zp false [17,29,63] [] 0 0 (by decide)
  have Xum:=zl 62 1 [63,58,54,46,30] (by decide)
  have Xun:=zp true [7,22,41] [] 0 0 (by decide)
  have Xup:=zb 23 0 (by decide)
  have Xuq:=zu 53 1 [52,61,21] (by decide)
  have Xur:=zb 54 5 (by decide)
  have Xus:=zp false [5,17,23] [] 0 0 (by decide)
  have Xut:=zu 57 0 [59,61,49] (by decide)
  have Xuv:=zb 31 5 (by decide)
  have Xuw:=zu 54 1 [55,52,62] (by decide)
  have Xux:=zc 1 (by decide)
  have Xuy:=zp true [7,11,55] [] 0 0 (by decide)
  have Xuz:=zp false [29,54,63] [] 0 0 (by decide)
  have XuA:=zb 9 4 (by decide)
  have XuB:=zb 41 2 (by decide)
  have XuC:=zp false [3,5,29] [] 0 0 (by decide)
  have XuD:=zu 55 0 [54,53,23] (by decide)
  have XuE:=zp false [15,17,63] [] 0 0 (by decide)
  have XuH:=zp true [22,28,41] [] 0 0 (by decide)
  have XuI:=zb 11 5 (by decide)
  have XuJ:=zp true [11,14,31] [] 0 0 (by decide)
  have XuL:=zb 44 1 (by decide)
  have XuM:=zp false [3,17,23] [] 0 0 (by decide)
  have XuN:=zu 55 0 [53,51,23] (by decide)
  have XuO:=zp false [17,18,51] [] 0 0 (by decide)
  have XuP:=zl 61 1 [60,63,53,45,29] (by decide)
  have XuQ:=zp true [7,19,31] [] 0 0 (by decide)
  have XuS:=zb 17 4 (by decide)
  have XuT:=zp true [31,41,62] [] 0 0 (by decide)
  have XuU:=zb 51 0 (by decide)
  have XuV:=zp false [3,57,63] [] 0 0 (by decide)
  have XuW:=zl 55 1 [54,53,51,63,39] (by decide)
  have XuX:=zp true [19,28,59] [] 0 0 (by decide)
  have XuY:=zc 3 (by decide)
  have XuZ:=zp true [7,22,62] [] 0 0 (by decide)
  have Xva:=zb 24 2 (by decide)
  have Xvb:=zp true [11,31,59] [] 0 0 (by decide)
  have Xvc:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xvd:=zb 55 4 (by decide)
  have Xve:=zp false [5,20,29] [] 0 0 (by decide)
  have Xvf:=zu 57 1 [56,61,25] (by decide)
  have Xvg:=zp false [23,51,63] [] 0 0 (by decide)
  have Xvh:=zb 6 0 (by decide)
  have Xvi:=zp true [7,47,62] [] 0 0 (by decide)
  have Xvj:=zp false [24,30] [46] 0 1 (by decide)
  have Xvk:=zu 54 1 [52,62,38] (by decide)
  have Xvl:=zb 61 3 (by decide)
  have Xvm:=zp true [14,22,59] [] 0 0 (by decide)
  have Xvn:=zp false [15,29,57] [] 0 0 (by decide)
  have Xvp:=zp true [22,28,61] [] 0 0 (by decide)
  have Xvq:=zb 13 3 (by decide)
  have Xvr:=zp true [11,14,55] [] 0 0 (by decide)
  have Xvt:=zb 47 0 (by decide)
  have Xvu:=zp false [3,18,23] [] 0 0 (by decide)
  have Xvv:=zp true [19,21,22] [] 0 0 (by decide)
  have Xvw:=zp false [17,20,53] [] 0 0 (by decide)
  have Xvx:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xvy:=zp true [7,21,22] [] 0 0 (by decide)
  have XvA:=zb 18 2 (by decide)
  have XvB:=zp true [11,22,61] [] 0 0 (by decide)
  have XvC:=zp true [31,55,61] [] 0 0 (by decide)
  have XvD:=zb 51 5 (by decide)
  have XvE:=zp false [5,6,63] [] 0 0 (by decide)
  have XvF:=zl 55 1 [54,51,63,39,23] (by decide)
  have XvG:=zp true [19,31,55] [] 0 0 (by decide)
  have XvH:=zp false [20,29,53] [] 0 0 (by decide)
  have XvI:=zp true [7,28,59] [] 0 0 (by decide)
  have XvJ:=zp true [22,41,61] [] 0 0 (by decide)
  have XvL:=zb 28 0 (by decide)
  have XvM:=zp false [3,63] [46] 0 1 (by decide)
  have XvN:=zl 53 1 [55,49,61,37,21] (by decide)
  have XvO:=zp false [5,23,53] [] 0 0 (by decide)
  have XvP:=zu 57 1 [61,41,25] (by decide)
  have XvQ:=zp false [23,57,63] [] 0 0 (by decide)
  have XvR:=zb 6 5 (by decide)
  have XvS:=zp true [28,31,55] [] 0 0 (by decide)
  have XvT:=zl 51 0 [50,49,55,35,19] (by decide)
  have XvU:=zb 37 4 (by decide)
  have XvV:=zp false [29,63] [46] 0 1 (by decide)
  have XvW:=zl 54 1 [55,52,50,38,22] (by decide)
  have XvX:=zc 6 (by decide)
  have XvY:=zl 59 0 [58,57,63,43,27] (by decide)
  have XvZ:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xwa:=zp true [22,31,38] [] 0 0 (by decide)
  have Xwc:=zb 14 1 (by decide)
  have Xwd:=zp true [11,21,22] [] 0 0 (by decide)
  have Xwf:=zb 47 4 (by decide)
  have Xwg:=zp false [3,23,29] [] 0 0 (by decide)
  have Xwh:=zu 55 1 [54,53,23] (by decide)
  have Xwi:=zp false [17,23,63] [] 0 0 (by decide)
  have Xwj:=zl 62 1 [63,60,58,54,46] (by decide)
  have Xwk:=zp true [7,22,31] [] 0 0 (by decide)
  have Xwm:=zb 20 2 (by decide)
  have Xwn:=zp true [31,61,62] [] 0 0 (by decide)
  have Xwo:=zp false [5,15,53] [] 0 0 (by decide)
  have Xwp:=zs 57 (by decide)
  have Xwq:=zb 3 2 (by decide)
  have Xwr:=zp true [7,31,38] [] 0 0 (by decide)
  have Xws:=zp true [22,47,61] [] 0 0 (by decide)
  have Xwu:=zb 31 2 (by decide)
  have Xwv:=zp true [11,41,59] [] 0 0 (by decide)
  have Xww:=zb 59 4 (by decide)
  have Xwx:=zp false [5,29,63] [] 0 0 (by decide)
  have Xwy:=zp true [7,11,22] [] 0 0 (by decide)
  have Xwz:=zp true [21,22,62] [] 0 0 (by decide)
  have XwA:=zp false [29,39,63] [] 0 0 (by decide)
  have XwB:=zl 51 1 [50,49,55,59,19] (by decide)
  have XwC:=zp false [51,63] [46] 0 1 (by decide)
  have XwD:=zs 55 (by decide)
  have XwE:=zb 62 4 (by decide)
  have XwG:=zp true [14,31,38] [] 0 0 (by decide)
  have XwH:=zp false [15,53,63] [] 0 0 (by decide)
  have XwI:=zp true [22,31,59] [] 0 0 (by decide)
  have XwJ:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XwK:=zb 14 5 (by decide)
  have XwL:=zp true [11,22,31] [] 0 0 (by decide)
  have XwM:=zp true [31,38,62] [] 0 0 (by decide)
  have XwO:=zp false [3,29,63] [] 0 0 (by decide)
  have XwP:=zu 55 1 [53,51,39] (by decide)
  have XwQ:=zp false [18,23,51] [] 0 0 (by decide)
  have XwR:=zl 62 1 [60,58,54,46,30] (by decide)
  have XwS:=zp true [7,22,47] [] 0 0 (by decide)
  have XwU:=zb 23 1 (by decide)
  have XwV:=zu 53 1 [55,49,61] (by decide)
  have XwW:=zp false [5,17,29] [] 0 0 (by decide)
  have XwX:=zu 57 0 [59,61,41] (by decide)
  have XwY:=zp true [19,55,61] [] 0 0 (by decide)
  have Xxa:=zp true [11,55,61] [] 0 0 (by decide)
  have Xxb:=zp false [17,30] [46] 0 1 (by decide)
  have Xxc:=zu 54 1 [55,52,38] (by decide)
  have Xxd:=zb 61 0 (by decide)
  have Xxe:=zp false [5,53,63] [] 0 0 (by decide)
  have Xxf:=zp false [29,57,63] [] 0 0 (by decide)
  have Xxg:=zb 41 4 (by decide)
  have Xxh:=zu 55 0 [54,51,39] (by decide)
  have Xxi:=zp false [15,20,63] [] 0 0 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u28 := (R u92 (zs 27 (by decide)) 92)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xaa:=bk1.1.1.1.1.2.1
  have Xac:=bk1.2.2.1.2.1.2
  have Xaf:=bk109.1.1.1.2.2.2
  have Xak:=bk65.1.2.2.1.2.1
  have Xao:=bk65.2.1.1.1.2.2
  have Xas:=bk65.1.1.1.1.2.1
  have Xau:=bk65.2.2.1.2.1.2
  have Xax:=bk1.1.2.1.1.2.2
  have XaA:=bk65.1.2.2.2.1.1
  have XaK:=bk65.2.2.1.2.2.2
  have XaN:=bk1.1.2.2.1.1
  have XaQ:=bk1.2.1.2.1.2.2
  have XaS:=bk43.1.1.1.1.1
  have XaY:=bk65.1.1.2.2.2.1
  have Xbc:=bk65.1.2.1.2.1.2
  have Xbg:=bk65.2.1.1.2.2.2
  have Xbj:=bk107.1.1.2.1.1
  have Xbn:=bk45.1.1.1.2.2.1
  have Xbp:=bk1.1.1.1.2.1
  have Xbr:=bk1.2.2.1.1.2.2
  have Xbu:=bk109.1.1.1.2.2.1
  have XbA:=bk65.1.2.1.2.2.2
  have XbJ:=bk65.1.1.1.2.1
  have XbL:=bk65.2.2.1.1.2.1
  have XbO:=bk1.1.2.1.2.1.1
  have XbS:=bk65.1.2.1.1.2.1
  have Xcc:=bk65.1.1.2.1.2.1
  have Xce:=bk65.2.2.2.1.1
  have Xch:=bk1.1.2.2.1.2.2
  have Xcl:=bk1.2.1.2.1.1
  have Xco:=bk43.1.1.1.1.2.1
  have Xcv:=bk65.1.2.1.2.2.1
  have Xcz:=bk65.2.1.2.1.1
  have XcE:=bk109.1.1.1.2.1
  have XcG:=bk1.1.1.2.1.2.1
  have XcK:=bk1.1.2.1.2.1.2
  have XcP:=bk65.1.2.2.1.1
  have XcW:=bk65.1.1.1.2.2.1
  have XcY:=bk65.2.2.1.1.2.2
  have Xdb:=bk1.1.2.2.1.2.1
  have Xdn:=bk65.1.1.2.1.2.2
  have Xdp:=bk65.2.1.2.2.2.2
  have Xdw:=bk1.2.1.1.2.1.2
  have Xdz:=bk43.1.1.2.1.1
  have XdF:=bk65.1.2.1.1.2.2
  have XdJ:=bk65.2.1.1.2.1.2
  have XdM:=bk107.1.1.1.2.1.2
  have XdQ:=bk109.1.1.1.1.2
  have XdU:=bk1.2.2.1.2.2.2
  have XdW:=bk1.1.2.1.2.2.1
  have Xeb:=bk65.1.2.2.1.2.2
  have Xek:=bk65.2.2.1.2.1.1
  have Xen:=bk1.1.2.1.2.2.2
  have Xeo:=bk1.2.2.2.2.1.2
  have Xex:=bk65.2.2.1.1.1
  have XeA:=bk1.1.2.1.1.2.1
  have XeE:=bk65.2.1.2.1.2.2
  have XeG:=bk43.1.1.1.2.1.2
  have XeN:=bk65.1.2.1.2.1.1
  have XeV:=bk109.1.1.1.1.1
  have XeY:=bk49.1.1.2.1.2.1
  have Xfb:=bk45.2.1.1.2.2.2
  have Xfe:=bk107.1.2.1.2.1.1
  have Xff:=bk107.2.2.1.2.1.1
  have Xfi:=bk43.1.2.2.1.2.2
  have Xfj:=bk43.2.1.2.2.2.2
  have Xfl:=bk113.1.1.1.2.2.1
  have Xfn:=bk109.1.2.2.1.2
  have Xfw:=bk43.2.1.1.2.1.2
  have Xfx:=bk107.1.1.2.2.2.2
  have Xfz:=bk109.1.2.1.1.2
  have XfB:=bk109.2.1.2.2.2.1
  have XfJ:=bk107.2.1.1.1.1
  have XfN:=bk43.1.2.1.1.2.1
  have XfO:=bk43.2.2.1.2.1.1
  have XfU:=bk43.2.1.2.1.2.2
  have XfV:=bk49.1.1.2.2.2.2
  have Xgb:=bk107.1.2.1.2.1.2
  have Xgc:=bk107.2.2.1.1.2.1
  have Xge:=bk43.1.2.2.1.1
  have Xgf:=bk43.2.1.2.2.1.2
  have Xgh:=bk113.1.1.1.2.2.2
  have Xgi:=bk109.1.2.2.1.1
  have Xgv:=bk109.2.1.2.1.1
  have XgD:=bk107.1.2.2.2.1.1
  have XgG:=bk43.2.2.1.1.2.1
  have XgJ:=bk43.2.1.1.1.1
  have XgM:=bk107.1.2.1.2.2.2
  have XgN:=bk43.2.1.2.2.1.1
  have XgQ:=bk109.1.2.2.2.1
  have XgW:=bk109.1.1.2.2.2.2
  have Xhb:=bk43.1.2.1.2.2.2
  have Xhc:=bk43.2.2.1.1.1
  have Xhf:=bk109.1.2.1.2.2.1
  have Xhj:=bk109.2.2.1.1.1
  have Xhn:=bk107.1.2.2.2.2.1
  have Xhs:=bk43.2.2.1.2.1.2
  have Xhy:=bk45.1.2.1.2.2.1
  have XhC:=bk107.1.2.1.1.2.1
  have XhD:=bk107.2.2.1.2.1.2
  have XhF:=bk43.1.2.2.2.1.1
  have XhG:=bk49.1.1.1.1.2.2
  have XhI:=bk107.1.2.1.2.2.1
  have XhJ:=bk43.2.1.2.1.1
  have XhL:=bk113.1.1.1.2.1
  have XhN:=bk109.2.1.1.1.1
  have XhW:=bk43.1.2.1.2.2.1
  have XhX:=bk107.2.1.2.1.2.2
  have XhZ:=bk109.1.2.1.2.1
  have Xib:=bk109.2.2.1.1.2
  have Xie:=bk107.1.2.2.2.1.2
  have Xih:=bk43.2.2.1.1.2.2
  have Xim:=bk107.1.2.2.1.2.2
  have Xin:=bk45.1.2.1.2.1
  have Xir:=bk107.2.2.1.1.2.2
  have Xiu:=bk43.1.2.2.1.2.1
  have Xiv:=bk49.1.1.1.2.1
  have Xiy:=bk107.2.1.1.2.1.2
  have Xiz:=bk65.1.2.1.1.1
  have XiC:=bk45.2.1.2.2.1
  have XiD:=bk45.1.1.2.2.1
  have XiE:=bk65.1.2.2.2.2.1
  have XiK:=bk45.2.1.2.1.1
  have XiM:=bk65.1.1.1.1.2.2
  have XiN:=bk107.2.1.2.1.2.1
  have XiR:=bk65.2.2.2.2.1.2
  have XiU:=bk1.2.1.2.2.2.1
  have XiV:=bk45.1.1.1.1.2.2
  have XiW:=bk45.1.2.2.1.2.2
  have Xja:=bk45.2.2.1.1.2.1
  have Xjb:=bk1.1.2.2.2.2.1
  have Xje:=bk107.2.1.1.1.2.2
  have Xjh:=bk45.2.1.2.2.2.1
  have Xji:=bk45.1.1.2.2.2.1
  have Xjj:=bk65.1.2.2.2.2.2
  have Xjl:=bk107.1.1.2.1.2.2
  have Xjo:=bk45.2.2.1.2.1
  have Xjq:=bk107.2.1.2.2.2.1
  have Xjr:=bk107.1.1.2.2.2.1
  have Xjw:=bk65.2.1.2.2.1.1
  have Xjx:=bk45.1.1.1.1.2.1
  have Xjz:=bk65.1.1.2.2.1.1
  have XjA:=bk45.1.2.1.2.2.2
  have XjE:=bk45.2.2.1.1.1
  have XjG:=bk1.1.2.2.2.2.2
  have XjH:=bk43.1.2.1.1.2.2
  have XjM:=bk1.2.2.1.2.1.1
  have XjP:=bk45.2.1.2.1.2.2
  have XjR:=bk65.2.1.1.1.1
  have XjT:=bk113.1.1.1.1.2.2
  have XjU:=bk107.1.1.2.2.1.2
  have XjY:=bk1.2.1.2.2.1.1
  have XjZ:=bk45.1.1.1.1.1
  have Xkb:=bk45.1.2.2.2.1
  have Xke:=bk1.1.2.2.2.1.1
  have Xki:=bk65.2.1.2.2.1.2
  have Xkj:=bk45.1.1.2.1.1
  have Xkk:=bk107.1.2.2.1.2.1
  have Xkl:=bk65.1.1.2.2.1.2
  have Xkq:=bk45.2.2.1.1.2.2
  have Xkr:=bk1.2.1.1.1.1
  have Xkx:=bk45.2.1.2.1.2.1
  have Xky:=bk109.1.1.2.2.2.1
  have XkB:=bk65.1.1.1.1.1
  have XkD:=bk113.1.1.1.1.2.1
  have XkE:=bk107.1.1.2.2.1.1
  have XkJ:=bk43.1.1.1.2.1.1
  have XkN:=bk1.2.1.2.2.1.2
  have XkO:=bk45.1.1.1.2.1
  have XkR:=bk65.1.1.2.1.1
  have XkS:=bk45.2.1.1.1.1
  have XkX:=bk1.1.2.2.2.1.2
  have Xld:=bk65.2.1.2.2.2.1
  have Xle:=bk45.1.1.1.2.2.2
  have Xlf:=bk65.1.1.2.2.2.2
  have Xlj:=bk45.2.1.2.2.2.2
  have Xll:=bk65.1.2.2.2.1.2
  have Xlm:=bk107.1.2.1.1.2.2
  have Xln:=bk65.2.1.1.2.2.1
  have Xlx:=bk107.1.1.1.1.1
  have XlF:=bk65.2.1.1.1.2.1
  have XlZ:=bk65.2.1.2.1.2.1
  have Xma:=bk107.1.1.1.1.2.1
  have Xmn:=bk1.2.1.2.2.2.2
  have Xmw:=bk65.2.1.1.2.1.1
  have XmL:=bk1.2.2.1.1.1
  have XmR:=bk107.1.1.1.2.1.1
  by_cases h91 : (∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
    have u96 := (R u92 (R u91 (R u90 (zu 27 1 [26,25,31] (by decide)) 90) 91) 92)
    have u84 := (R u92 (R u91 (R u90 (zu 27 1 [26,25,19] (by decide)) 90) 91) 92)
    have u76 := (R u92 (R u91 (R u90 (zu 27 1 [26,25,11] (by decide)) 90) 91) 92)
    have u124 := (R u92 (R u91 (R u90 (zu 27 1 [26,25,59] (by decide)) 90) 91) 92)
    have good : Claims4 f s23667 := ⟨⟨⟨⟨⟨⟨Xaa,(R (R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87) u102 102),Xaa,Xaa⟩,⟨Xab,(R (R Xnn u23 23) u87 87),Xab,Xab⟩,⟨(R u107 XeX 107),(R (R Xno u16 16) u30 30),(R u107 XeX 107),(R u107 XeX 107)⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Xac,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Xac,Xac⟩,⟨(R u90 Xad 90),(R (R (R Xnq u23 23) u87 87) u96 96),(R u90 Xad 90),(R u90 Xad 90)⟩,⟨XeY,(R (R (zp false [30,54,63] [] 0 0 (by decide)) u64 64) u128 128),XeY,XeY⟩,Xnr⟩,⟨⟨Xae,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),Xae,Xae⟩,⟨XeZ,(R Xns u124 124),XeZ,XeZ⟩,(zs 52 (by decide)),Xnt⟩,⟨⟨Xaf,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xaf,Xaf⟩,⟨Xfa,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Xfa,Xfa⟩,Xnu,(R (R (zp true [7,22] [32] 0 1 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨Xiz,(R (R (zp true [22,62] [32] 0 0 (by decide)) u23 23) u87 87),Xiz,Xiz⟩,⟨Xag,(R Xnv u96 96),Xag,Xag⟩,⟨Xfb,(R (R (R Xnw u16 16) u64 64) u128 128),Xfb,Xfb⟩,(R Xnx u128 128)⟩,⟨⟨Xah,(zp true [7,14,62] [] 0 0 (by decide)),Xah,Xah⟩,⟨(R u91 XiA 91),(R (R (R Xny u23 23) u87 87) u96 96),(R u91 XiA 91),(R u91 XiA 91)⟩,bk49.1.2.1.2.2.2,XnA⟩,⟨⟨Xai,(R (R (R (R (zp true [11,22,35] [] 0 0 (by decide)) u23 23) u36 36) u76 76) u87 87),Xai,Xai⟩,⟨XiB,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),XiB,XiB⟩,XnB,(zb 48 3 (by decide))⟩,⟨⟨Xaj,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xaj,Xaj⟩,⟨Xfc,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xfc,Xfc⟩,XnC,(R (zp true [11,47] [16] 1 0 (by decide)) u76 76)⟩⟩,⟨⟨⟨Xak,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Xak,Xak⟩,⟨Xal,(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xal,Xal⟩,⟨XiC,(R (R XnD u64 64) u128 128),XiC,XiC⟩,XnE⟩,⟨⟨(R (R Xam u78 78) u102 102),(R (R XnF u23 23) u87 87),(R (R Xam u78 78) u102 102),(R (R Xam u78 78) u102 102)⟩,⟨Xfd,(R (R XnG u23 23) u87 87),Xfd,Xfd⟩,bk113.2.1.1.1.1,XnI⟩,⟨⟨Xan,(R (R XnJ u76 76) u96 96),Xan,Xan⟩,⟨XiD,(R (zp true [35,47,55] [] 0 0 (by decide)) u36 36),XiD,XiD⟩,XnK,(zb 55 1 (by decide))⟩,⟨⟨(R u113 XiE 113),(R (R (zp true [13,31,55] [] 0 0 (by decide)) u78 78) u96 96),(R u113 XiE 113),(R u113 XiE 113)⟩,⟨(R u109 Xfe 109),XnL,(R u109 Xfe 109),(R u109 Xfe 109)⟩,XnM,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xao,(zp true [47,55] [32] 0 1 (by decide)),Xao,Xao⟩,⟨(R (R (R Xap u84 84) u87 87) u96 96),(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),(R (R (R Xap u84 84) u87 87) u96 96),(R (R (R Xap u84 84) u87 87) u96 96)⟩,⟨(R u109 Xff 109),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 Xff 109),(R u109 Xff 109)⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Xaq u87 87),(R (zp true [7,35,55] [] 0 0 (by decide)) u36 36),(R Xaq u87 87),(R Xaq u87 87)⟩,⟨(R (R (R Xfg u16 16) u28 28) u30 30),(R (R (R XnN u23 23) u87 87) u124 124),(R (R (R Xfg u16 16) u28 28) u30 30),(R (R (R Xfg u16 16) u28 28) u30 30)⟩,bk113.2.1.1.1.2.1,(zb 33 0 (by decide))⟩,⟨⟨(R u107 (R u91 XiF 91) 107),(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),(R u107 (R u91 XiF 91) 107),(R u107 (R u91 XiF 91) 107)⟩,⟨Xfh,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),Xfh,Xfh⟩,XnP,XnQ⟩,⟨⟨Xar,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Xar,Xar⟩,⟨Xfi,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xfi,Xfi⟩,bk107.2.2.2.1.1,(R (zp true [14,59] [16] 0 0 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨Xas,(R (R (zp true [22,55] [16] 0 0 (by decide)) u23 23) u87 87),Xas,Xas⟩,⟨Xat,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),Xat,Xat⟩,⟨Xfj,(R (R (R XnS u16 16) u64 64) u128 128),Xfj,Xfj⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Xau,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Xau,Xau⟩,⟨(R u92 (R u90 Xfk 90) 92),(R (R XnU u23 23) u87 87),(R u92 (R u90 Xfk 90) 92),(R u92 (R u90 Xfk 90) 92)⟩,⟨Xfl,(zp false [39,53,54] [] 0 0 (by decide)),Xfl,Xfl⟩,XnV⟩,⟨⟨Xav,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u36 36) u76 76),Xav,Xav⟩,⟨(R Xfm u102 102),(R (R (R (zp true [31,35,59] [] 0 0 (by decide)) u36 36) u96 96) u124 124),(R Xfm u102 102),(R Xfm u102 102)⟩,bk49.2.2.1.2.1,XnX⟩,⟨⟨(R Xaw u16 16),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R Xaw u16 16),(R Xaw u16 16)⟩,⟨XiG,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),XiG,XiG⟩,XnY,(zp true [7,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Xax,(zp true [28,41] [32] 0 1 (by decide)),Xax,Xax⟩,⟨XiH,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),XiH,XiH⟩,⟨Xfn,(R (R XnZ u64 64) u128 128),Xfn,Xfn⟩,Xoa⟩,⟨⟨XiI,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u84 84) u102 102),XiI,XiI⟩,⟨(R Xfo u30 30),(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u36 36) u87 87),(R Xfo u30 30),(R Xfo u30 30)⟩,bk49.1.2.2.1.2.2,Xoc⟩,⟨⟨Xay,(R (R (R Xod u23 23) u76 76) u87 87),Xay,Xay⟩,⟨XiJ,(R Xoe u96 96),XiJ,XiJ⟩,Xof,Xog⟩,⟨⟨Xaz,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Xaz,Xaz⟩,⟨Xfp,(zp false [5,6,23] [] 0 0 (by decide)),Xfp,Xfp⟩,(R Xoh u128 128),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨XaA,(R (zp true [35,55] [32] 0 1 (by decide)) u36 36),XaA,XaA⟩,⟨XaB,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),XaB,XaB⟩,⟨XiK,(R Xoi u30 30),XiK,XiK⟩,Xoj⟩,⟨⟨XaC,(R Xok u96 96),XaC,XaC⟩,⟨(R u90 Xfq 90),(R (R Xol u23 23) u87 87),(R u90 Xfq 90),(R u90 Xfq 90)⟩,Xom,(zb 24 3 (by decide))⟩,⟨⟨(R u90 XaD 90),(R (R Xon u76 76) u96 96),(R u90 XaD 90),(R u90 XaD 90)⟩,⟨(R Xfr u102 102),(R Xoo u124 124),(R Xfr u102 102),(R Xfr u102 102)⟩,(R Xop u102 102),(zb 57 2 (by decide))⟩,⟨⟨XaE,(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u36 36) u78 78) u102 102),XaE,XaE⟩,⟨Xfs,Xoq,Xfs,Xfs⟩,(R u90 Xor 90),(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124)⟩⟩,⟨⟨⟨XiL,(zp true [47,62] [32] 0 1 (by decide)),XiL,XiL⟩,⟨(R (R XaF u84 84) u96 96),(R (R (R (zp true [21,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R (R XaF u84 84) u96 96),(R (R XaF u84 84) u96 96)⟩,⟨(R (R Xft u16 16) u64 64),(zp false [23,53,54] [] 0 0 (by decide)),(R (R Xft u16 16) u64 64),(R (R Xft u16 16) u64 64)⟩,Xos⟩,⟨⟨XaG,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),XaG,XaG⟩,⟨(R (R (R Xfu u16 16) u28 28) u64 64),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R (R (R Xfu u16 16) u28 28) u64 64),(R (R (R Xfu u16 16) u28 28) u64 64)⟩,Xot,(zb 33 5 (by decide))⟩,⟨⟨(R (R XaH u16 16) u28 28),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R XaH u16 16) u28 28),(R (R XaH u16 16) u28 28)⟩,⟨Xfv,(R (R (R Xou u30 30) u64 64) u128 128),Xfv,Xfv⟩,Xov,Xow⟩,⟨⟨XaI,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),XaI,XaI⟩,⟨Xfw,(R (R Xox u64 64) u128 128),Xfw,Xfw⟩,(R u107 (R u91 (zu 58 1 [50,42,26] (by decide)) 91) 107),(zp true [14,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨XiM,(R (R (R (zp true [22,59] [16] 1 0 (by decide)) u23 23) u87 87) u124 124),XiM,XiM⟩,⟨XaJ,(R (R Xoy u23 23) u87 87),XaJ,XaJ⟩,⟨XiN,(R (R (R (R Xoz u16 16) u30 30) u64 64) u128 128),XiN,XiN⟩,bk109.2.2.1.2.1⟩,⟨⟨XaK,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),XaK,XaK⟩,⟨(R u90 XiO 90),(R (R XoB u23 23) u87 87),(R u90 XiO 90),(R u90 XiO 90)⟩,bk113.1.1.2.1.2.2,XoD⟩,⟨⟨XaL,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),XaL,XaL⟩,⟨Xfx,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102),Xfx,Xfx⟩,bk113.2.2.1.1.2.2,XoF⟩,⟨⟨XaM,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),XaM,XaM⟩,⟨Xfy,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),Xfy,Xfy⟩,(R XoG u64 64),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨XaN,(zp true [28,61] [32] 0 1 (by decide)),XaN,XaN⟩,⟨XaO,(R (R (R (zp true [19,22,28] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XaO,XaO⟩,⟨Xfz,(R XoH u30 30),Xfz,Xfz⟩,(R XoI u64 64)⟩,⟨⟨XiP,(zp true [7,21,28] [] 0 0 (by decide)),XiP,XiP⟩,⟨XiQ,(R (R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u36 36) u87 87),XiQ,XiQ⟩,bk49.1.2.1.1.2.2,XoK⟩,⟨⟨XiR,(R (R (R XoL u23 23) u76 76) u87 87),XiR,XiR⟩,⟨XfA,(R XoM u96 96),XfA,XfA⟩,XoN,(zb 53 0 (by decide))⟩,⟨⟨(R (R (R XaP u76 76) u78 78) u96 96),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R (R (R XaP u76 76) u78 78) u96 96),(R (R (R XaP u76 76) u78 78) u96 96)⟩,⟨(R XiS u102 102),(R (R XoO u64 64) u128 128),(R XiS u102 102),(R XiS u102 102)⟩,(R XoP u128 128),(R (R (R (zp true [13,22] [16] 1 0 (by decide)) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨XaQ,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),XaQ,XaQ⟩,⟨XaR,(R (R XoQ u84 84) u96 96),XaR,XaR⟩,⟨XfB,(R (R (R XoR u30 30) u64 64) u128 128),XfB,XfB⟩,XfC⟩,⟨⟨XiT,XoS,XiT,XiT⟩,⟨XfD,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87),XfD,XfD⟩,bk113.2.1.2.1.2.2,XfE⟩,⟨⟨XaS,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u76 76) u102 102),XaS,XaS⟩,⟨XfF,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),XfF,XfF⟩,XoU,XoV⟩,⟨⟨(R u90 XaT 90),(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u36 36) u78 78) u124 124),(R u90 XaT 90),(R u90 XaT 90)⟩,⟨XfG,(R (R XoW u64 64) u128 128),XfG,XfG⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90),(R (R (zp true [14,22] [16] 0 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨(R XaU u36 36),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R XaU u36 36),(R XaU u36 36)⟩,⟨(R XaV u26 26),(R (R (zp true [21,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R XaV u26 26),(R XaV u26 26)⟩,⟨XfH,(R (R (R XoX u30 30) u64 64) u128 128),XfH,XfH⟩,XoY⟩,⟨⟨XaW,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u76 76) u78 78),XaW,XaW⟩,⟨(R u49 XiU 49),(R (R XoZ u96 96) u124 124),(R u49 XiU 49),(R u49 XiU 49)⟩,Xpa,Xpb⟩,⟨⟨XiV,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),XiV,XiV⟩,⟨XfI,Xpc,XfI,XfI⟩,(R Xpd u87 87),Xpe⟩,⟨⟨(R XaX u23 23),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R XaX u23 23),(R XaX u23 23)⟩,⟨XfJ,(R (R (R Xpf u16 16) u64 64) u128 128),XfJ,XfJ⟩,(R (R Xpg u28 28) u64 64),(R (zp true [21,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨XaY,(R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u87 87),XaY,XaY⟩,⟨XaZ,Xph,XaZ,XaZ⟩,⟨XiW,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),XiW,XiW⟩,(R (R Xpi u30 30) u64 64)⟩,⟨⟨Xba,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Xba,Xba⟩,⟨(R u92 (R u91 XiX 91) 92),(R (R (R Xpj u23 23) u87 87) u96 96),(R u92 (R u91 XiX 91) 92),(R u92 (R u91 XiX 91) 92)⟩,bk113.1.1.2.2.2.2,Xpk⟩,⟨⟨Xbb,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Xbb,Xbb⟩,⟨XfK,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),XfK,XfK⟩,bk113.2.2.1.2.2.2,Xpm⟩,⟨⟨(R XiY u16 16),(R (R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u102 102),(R XiY u16 16),(R XiY u16 16)⟩,⟨(R XiZ u36 36),Xpn,(R XiZ u36 36),(R XiZ u36 36)⟩,Xpo,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨Xbc,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Xbc,Xbc⟩,⟨Xbd,(R (R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xbd,Xbd⟩,⟨Xja,(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),Xja,Xja⟩,(R Xpp u128 128)⟩,⟨⟨(R Xbe u78 78),(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u23 23) u36 36) u87 87),(R Xbe u78 78),(R Xbe u78 78)⟩,⟨XfL,(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u23 23) u87 87) u102 102),XfL,XfL⟩,bk113.1.2.1.2.2.1,(zb 20 4 (by decide))⟩,⟨⟨Xbf,(R Xpr u76 76),Xbf,Xbf⟩,⟨XfM,(R (R (zp true [35,37,38] [] 0 0 (by decide)) u36 36) u102 102),XfM,XfM⟩,Xps,(zb 53 5 (by decide))⟩,⟨⟨(R u49 Xjb 49),(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u36 36) u78 78) u96 96),(R u49 Xjb 49),(R u49 Xjb 49)⟩,⟨(R u45 XfN 45),(R (R (R Xpt u16 16) u64 64) u128 128),(R u45 XfN 45),(R u45 XfN 45)⟩,Xpu,(R (R (zp true [13,35] [16] 1 0 (by decide)) u36 36) u78 78)⟩⟩,⟨⟨⟨Xbg,(zp true [41,55] [32] 0 1 (by decide)),Xbg,Xbg⟩,⟨(R Xbh u23 23),(R Xpv u84 84),(R Xbh u23 23),(R Xbh u23 23)⟩,⟨(R u45 XfO 45),(R (R Xpw u64 64) u128 128),(R u45 XfO 45),(R u45 XfO 45)⟩,Xpx⟩,⟨⟨(R Xbi u87 87),(R Xpy u96 96),(R Xbi u87 87),(R Xbi u87 87)⟩,⟨(R u91 Xjc 91),(R (R Xpz u23 23) u87 87),(R u91 Xjc 91),(R u91 Xjc 91)⟩,bk113.2.1.1.2.2.1,XpB⟩,⟨⟨Xbj,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Xbj,Xbj⟩,⟨XfP,(R (R (R XpC u16 16) u64 64) u128 128),XfP,XfP⟩,(R XpD u23 23),(zb 59 5 (by decide))⟩,⟨⟨Xbk,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Xbk,Xbk⟩,⟨XfQ,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),XfQ,XfQ⟩,bk43.2.2.2.2.1.2,(R (zp true [14,35] [16] 1 0 (by decide)) u36 36)⟩⟩,⟨⟨⟨(R (R Xjd u76 76) u84 84),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u76 76) u102 102),(R (R Xjd u76 76) u84 84),(R (R Xjd u76 76) u84 84)⟩,⟨(R u90 Xbl 90),(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),(R u90 Xbl 90),(R u90 Xbl 90)⟩,⟨(R XfR u128 128),(R (R (R XpF u30 30) u64 64) u128 128),(R XfR u128 128),(R XfR u128 128)⟩,XpG⟩,⟨⟨Xbm,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),Xbm,Xbm⟩,⟨XfS,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),XfS,XfS⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u84 84),XpH⟩,⟨⟨Xbn,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84) u102 102),Xbn,Xbn⟩,⟨XfT,(zp false [3,5,6] [] 0 0 (by decide)),XfT,XfT⟩,XpI,(zb 62 5 (by decide))⟩,⟨⟨Xbo,(R (R XpJ u84 84) u124 124),Xbo,Xbo⟩,⟨Xje,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xje,Xje⟩,bk45.2.2.2.1.2.1,(R (R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbp,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),Xbp,Xbp⟩,⟨(R Xbq u87 87),(R (R (R XpL u23 23) u87 87) u96 96),(R Xbq u87 87),(R Xbq u87 87)⟩,⟨XfU,(R XpM u16 16),XfU,XfU⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Xbr,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Xbr,Xbr⟩,⟨(R u92 (R u90 Xbs 90) 92),(R (R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u36 36) u87 87),(R u92 (R u90 Xbs 90) 92),(R u92 (R u90 Xbs 90) 92)⟩,⟨XfV,(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),XfV,XfV⟩,XpO⟩,⟨⟨Xbt,(R (R (R XpP u23 23) u76 76) u87 87),Xbt,Xbt⟩,⟨(R Xjf u102 102),(R (R (zp true [31,35,38] [] 0 0 (by decide)) u36 36) u96 96),(R Xjf u102 102),(R Xjf u102 102)⟩,bk49.2.2.1.1.2.2,(zb 42 2 (by decide))⟩,⟨⟨Xbu,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Xbu,Xbu⟩,⟨XfW,(R (R XpR u64 64) u128 128),XfW,XfW⟩,XpS,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96)⟩⟩,⟨⟨⟨(R u65 Xbv 65),(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),(R u65 Xbv 65),(R u65 Xbv 65)⟩,⟨Xbw,(R XpT u96 96),Xbw,Xbw⟩,⟨(R u45 XfX 45),XpU,(R u45 XfX 45),(R u45 XfX 45)⟩,(R XpV u128 128)⟩,⟨⟨Xbx,(R (R (R XpW u23 23) u84 84) u87 87),Xbx,Xbx⟩,⟨(R u91 Xjg 91),(R (R (R XpX u23 23) u87 87) u96 96),(R u91 Xjg 91),(R u91 Xjg 91)⟩,bk49.1.2.1.2.2.1,XpZ⟩,⟨⟨Xby,(R (R (R (R (zp true [11,22,37] [] 0 0 (by decide)) u23 23) u76 76) u87 87) u102 102),Xby,Xby⟩,⟨XfY,(R Xqa u96 96),XfY,XfY⟩,(zu 53 0 [52,55,61] (by decide)),Xqb⟩,⟨⟨Xbz,(R (R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u124 124),Xbz,Xbz⟩,⟨XfZ,(R (R Xqc u64 64) u128 128),XfZ,XfZ⟩,Xqd,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨XbA,(R (R (zp true [35,37] [16] 0 0 (by decide)) u36 36) u102 102),XbA,XbA⟩,⟨XbB,(R (R (R Xqe u23 23) u84 84) u87 87),XbB,XbB⟩,⟨Xjh,(R Xqf u30 30),Xjh,Xjh⟩,(zb 0 2 (by decide))⟩,⟨⟨(R (R XbC u78 78) u102 102),(R (R (R Xqg u23 23) u87 87) u124 124),(R (R XbC u78 78) u102 102),(R (R XbC u78 78) u102 102)⟩,⟨(R u90 Xga 90),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Xga 90),(R u90 Xga 90)⟩,bk113.1.2.2.2.2.2,Xqi⟩,⟨⟨(R XbD u26 26),(R (R Xqj u76 76) u96 96),(R XbD u26 26),(R XbD u26 26)⟩,⟨Xji,(R (zp true [37,55,62] [] 0 0 (by decide)) u102 102),Xji,Xji⟩,Xqk,Xql⟩,⟨⟨(R u113 Xjj 113),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96) u124 124),(R u113 Xjj 113),(R u113 Xjj 113)⟩,⟨(R u109 Xgb 109),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 Xgb 109),(R u109 Xgb 109)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨XbE,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),XbE,XbE⟩,⟨(R (R (R XbF u84 84) u87 87) u96 96),(R (R Xqm u23 23) u87 87),(R (R (R XbF u84 84) u87 87) u96 96),(R (R (R XbF u84 84) u87 87) u96 96)⟩,⟨(R u109 Xgc 109),(zp false [23,51,53] [] 0 0 (by decide)),(R u109 Xgc 109),(R u109 Xgc 109)⟩,(zb 5 4 (by decide))⟩,⟨⟨(R XbG u87 87),(R (zp true [7,35,62] [] 0 0 (by decide)) u36 36),(R XbG u87 87),(R XbG u87 87)⟩,⟨(R (R (R Xjk u28 28) u30 30) u64 64),(R (R (R Xqn u23 23) u87 87) u124 124),(R (R (R Xjk u28 28) u30 30) u64 64),(R (R (R Xjk u28 28) u30 30) u64 64)⟩,Xqo,(zb 33 1 (by decide))⟩,⟨⟨(R (R XbH u16 16) u28 28),(R (R Xqp u76 76) u124 124),(R (R XbH u16 16) u28 28),(R (R XbH u16 16) u28 28)⟩,⟨Xgd,(R (R Xqq u64 64) u128 128),Xgd,Xgd⟩,Xqr,Xqs⟩,⟨⟨XbI,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),XbI,XbI⟩,⟨Xge,(R (R Xqt u64 64) u128 128),Xge,Xge⟩,(R u107 (R u91 (zu 58 1 [56,42,26] (by decide)) 91) 107),(R (zp true [14,59] [32] 0 0 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨XbJ,(R (R (zp true [22,55] [32] 0 0 (by decide)) u23 23) u87 87),XbJ,XbJ⟩,⟨XbK,(R (R Xqu u23 23) u87 87),XbK,XbK⟩,⟨Xgf,(R (R (R Xqv u16 16) u64 64) u128 128),Xgf,Xgf⟩,bk109.2.2.2.2.2.1⟩,⟨⟨XbL,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),XbL,XbL⟩,⟨(R u92 (R u90 Xgg 90) 92),(R (R Xqx u23 23) u87 87),(R u92 (R u90 Xgg 90) 92),(R u92 (R u90 Xgg 90) 92)⟩,⟨Xgh,(zp false [51,53,54] [] 0 0 (by decide)),Xgh,Xgh⟩,Xqy⟩,⟨⟨XbM,(R Xqz u76 76),XbM,XbM⟩,⟨Xjl,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u36 36) u96 96),Xjl,Xjl⟩,bk49.2.1.2.2.2.1,XqA⟩,⟨⟨(R (R XbN u16 16) u30 30),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R (R XbN u16 16) u30 30),(R (R XbN u16 16) u30 30)⟩,⟨Xjm,XqB,Xjm,Xjm⟩,XqC,(zp true [7,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨XbO,(zp true [28,47] [16] 0 0 (by decide)),XbO,XbO⟩,⟨XbP,(R XqD u124 124),XbP,XbP⟩,⟨Xgi,XqE,Xgi,Xgi⟩,(R XqF u128 128)⟩,⟨⟨Xjn,(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),Xjn,Xjn⟩,⟨(R Xgj u30 30),(R (R (R (zp true [22,35,55] [] 0 0 (by decide)) u23 23) u36 36) u87 87),(R Xgj u30 30),(R Xgj u30 30)⟩,bk49.1.2.2.1.2.1,XqH⟩,⟨⟨XbQ,(R (R (R XqI u23 23) u76 76) u87 87),XbQ,XbQ⟩,⟨Xgk,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Xgk,Xgk⟩,XqJ,XqK⟩,⟨⟨XbR,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u36 36) u78 78),XbR,XbR⟩,⟨Xgl,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Xgl,Xgl⟩,(zl 55 1 [54,53,51,39,23] (by decide)),(R (zp true [11,62] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨XbS,(R (zp true [35,62] [32] 0 1 (by decide)) u36 36),XbS,XbS⟩,⟨XbT,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96) u102 102),XbT,XbT⟩,⟨Xjo,XqL,Xjo,Xjo⟩,Xgm⟩,⟨⟨(R XbU u23 23),(R (zp true [7,28,35] [] 0 0 (by decide)) u36 36),(R XbU u23 23),(R XbU u23 23)⟩,⟨(R (R Xgn u78 78) u96 96),(R (R XqM u23 23) u87 87),(R (R Xgn u78 78) u96 96),(R (R Xgn u78 78) u96 96)⟩,bk49.2.1.2.1.2.1,XqO⟩,⟨⟨(R (R XbV u76 76) u78 78),(R (R XqP u76 76) u96 96),(R (R XbV u76 76) u78 78),(R (R XbV u76 76) u78 78)⟩,⟨Xgo,(zp true [41,55,61] [] 0 0 (by decide)),Xgo,Xgo⟩,(R XqQ u102 102),(zb 57 4 (by decide))⟩,⟨⟨(R XbW u26 26),(R (R (zp true [13,35,38] [] 0 0 (by decide)) u36 36) u78 78),(R XbW u26 26),(R XbW u26 26)⟩,⟨Xgp,(R XqR u30 30),Xgp,Xgp⟩,XqS,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨XbX,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),XbX,XbX⟩,⟨XbY,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u23 23) u87 87),XbY,XbY⟩,⟨(R (R Xgq u16 16) u64 64),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Xgq u16 16) u64 64),(R (R Xgq u16 16) u64 64)⟩,XqT⟩,⟨⟨XbZ,XqU,XbZ,XbZ⟩,⟨(R (R (R (R Xgr u16 16) u28 28) u30 30) u64 64),(R XqV u96 96),(R (R (R (R Xgr u16 16) u28 28) u30 30) u64 64),(R (R (R (R Xgr u16 16) u28 28) u30 30) u64 64)⟩,(R (zl 51 0 [50,49,55,59,35] (by decide)) u36 36),XqW⟩,⟨⟨Xca,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u36 36) u78 78),Xca,Xca⟩,⟨Xgs,(R (R (R XqX u30 30) u64 64) u128 128),Xgs,Xgs⟩,(zl 54 1 [55,52,50,62,38] (by decide)),XqY⟩,⟨⟨Xcb,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Xcb,Xcb⟩,⟨(R u43 Xjp 43),(R (R (R XqZ u30 30) u64 64) u128 128),(R u43 Xjp 43),(R u43 Xjp 43)⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64),(R (zp true [19,55] [32] 0 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨Xcc,(R (R (R (zp true [22,59] [32] 0 0 (by decide)) u23 23) u87 87) u124 124),Xcc,Xcc⟩,⟨Xcd,(R (R Xra u23 23) u87 87),Xcd,Xcd⟩,⟨Xjq,(R (R (R Xrb u16 16) u64 64) u128 128),Xjq,Xjq⟩,Xrc⟩,⟨⟨Xce,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Xce,Xce⟩,⟨(R u90 Xgt 90),(R (R (R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u36 36) u87 87) u96 96),(R u90 Xgt 90),(R u90 Xgt 90)⟩,bk113.1.1.2.2.1,Xre⟩,⟨⟨Xcf,(R (R (R (R Xrf u23 23) u76 76) u84 84) u87 87),Xcf,Xcf⟩,⟨Xjr,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u96 96) u102 102),Xjr,Xjr⟩,bk113.2.2.1.1.2.1,Xrh⟩,⟨⟨(R Xcg u16 16),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Xcg u16 16),(R Xcg u16 16)⟩,⟨Xgu,Xri,Xgu,Xgu⟩,Xrj,(R (R (R (zp true [11,22] [16] 0 0 (by decide)) u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨Xch,(zp true [28,62] [32] 0 1 (by decide)),Xch,Xch⟩,⟨Xci,(R (R (R (R Xrk u23 23) u84 84) u87 87) u96 96),Xci,Xci⟩,⟨Xgv,Xrl,Xgv,Xgv⟩,(R Xrm u64 64)⟩,⟨⟨Xjs,Xrn,Xjs,Xjs⟩,⟨Xgw,(R (R (R (zp true [22,37,38] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Xgw,Xgw⟩,bk113.1.2.2.1.1,Xrp⟩,⟨⟨Xcj,(R (R Xrq u76 76) u96 96),Xcj,Xcj⟩,⟨Xgx,(R (R Xrr u96 96) u124 124),Xgx,Xgx⟩,(zl 53 0 [52,55,49,61,37] (by decide)),(zb 53 1 (by decide))⟩,⟨⟨(R (R Xck u78 78) u96 96),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R (R Xck u78 78) u96 96),(R (R Xck u78 78) u96 96)⟩,⟨(R Xjt u102 102),(R (R Xrs u16 16) u30 30),(R Xjt u102 102),(R Xjt u102 102)⟩,bk49.2.2.2.1.1,(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Xcl,(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),Xcl,Xcl⟩,⟨Xcm,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u36 36) u84 84),Xcm,Xcm⟩,⟨(R (R Xju u78 78) u102 102),(R Xru u30 30),(R (R Xju u78 78) u102 102),(R (R Xju u78 78) u102 102)⟩,Xrv⟩,⟨⟨Xcn,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u36 36) u96 96),Xcn,Xcn⟩,⟨Xgy,(R (R Xrw u23 23) u87 87),Xgy,Xgy⟩,bk113.2.1.2.2.1,Xry⟩,⟨⟨Xco,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Xco,Xco⟩,⟨Xgz,(zp false [5,53] [40] 0 0 (by decide)),Xgz,Xgz⟩,(zu 54 0 [55,50,62] (by decide)),Xrz⟩,⟨⟨(R Xcp u84 84),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u36 36) u78 78),(R Xcp u84 84),(R Xcp u84 84)⟩,⟨XgA,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),XgA,XgA⟩,(R XrA u124 124),(R (R (zp true [14,22] [16] 1 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Xcq u76 76) u84 84),(zp true [61,62] [32] 0 1 (by decide)),(R (R Xcq u76 76) u84 84),(R (R Xcq u76 76) u84 84)⟩,⟨(R u91 (R u90 Xjv 90) 91),(R (R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87) u124 124),(R u91 (R u90 Xjv 90) 91),(R u91 (R u90 Xjv 90) 91)⟩,⟨(R XgB u128 128),(R (R (R XrB u30 30) u64 64) u128 128),(R XgB u128 128),(R XgB u128 128)⟩,(zb 7 1 (by decide))⟩,⟨⟨Xcr,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u76 76) u78 78) u96 96),Xcr,Xcr⟩,⟨(R u113 Xjw 113),(R XrC u96 96),(R u113 Xjw 113),(R u113 Xjw 113)⟩,XrD,XrE⟩,⟨⟨Xjx,(R (R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u23 23) u78 78) u84 84) u87 87),Xjx,Xjx⟩,⟨XgC,(R (R XrF u64 64) u128 128),XgC,XgC⟩,(R XrG u87 87),(zb 62 2 (by decide))⟩,⟨⟨Xjy,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124),Xjy,Xjy⟩,⟨XgD,(R (R XrH u64 64) u128 128),XgD,XgD⟩,(R (R XrI u28 28) u64 64),(R (R (zp true [22,28] [16] 0 0 (by decide)) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xjz,(R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u87 87),Xjz,Xjz⟩,⟨Xcs,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u36 36) u96 96),Xcs,Xcs⟩,⟨XjA,(R (R (R XrJ u16 16) u64 64) u128 128),XjA,XjA⟩,(R XrK u30 30)⟩,⟨⟨Xct,(R (R XrL u23 23) u87 87),Xct,Xct⟩,⟨(R u92 (R u91 XjB 91) 92),(R (R (R XrM u23 23) u87 87) u96 96),(R u92 (R u91 XjB 91) 92),(R u92 (R u91 XjB 91) 92)⟩,bk113.1.1.2.2.2.1,XrN⟩,⟨⟨Xcu,(R XrO u76 76),Xcu,Xcu⟩,⟨XjC,(R XrP u96 96),XjC,XjC⟩,bk113.2.2.1.2.2.1,XrR⟩,⟨⟨XjD,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XjD,XjD⟩,⟨XgE,(R (R XrS u64 64) u128 128),XgE,XgE⟩,XrT,(R (R (zp true [11,35] [32] 0 1 (by decide)) u36 36) u76 76)⟩⟩,⟨⟨⟨Xcv,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Xcv,Xcv⟩,⟨Xcw,(R (R (R XrU u23 23) u84 84) u87 87),Xcw,Xcw⟩,⟨XjE,(R XrV u30 30),XjE,XjE⟩,(R XrW u128 128)⟩,⟨⟨(R (R Xcx u78 78) u102 102),(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R (R Xcx u78 78) u102 102),(R (R Xcx u78 78) u102 102)⟩,⟨XgF,(R (R (R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87) u102 102) u124 124),XgF,XgF⟩,bk113.1.2.2.2.2.1,XrY⟩,⟨⟨Xcy,(R XrZ u76 76),Xcy,Xcy⟩,⟨XjF,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u36 36) u102 102),XjF,XjF⟩,Xsa,Xsb⟩,⟨⟨(R u49 XjG 49),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),(R u49 XjG 49),(R u49 XjG 49)⟩,⟨(R u45 XjH 45),Xsc,(R u45 XjH 45),(R u45 XjH 45)⟩,Xsd,(R (R (zp true [13,35] [32] 0 1 (by decide)) u36 36) u78 78)⟩⟩,⟨⟨⟨Xcz,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Xcz,Xcz⟩,⟨(R XcA u23 23),(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),(R XcA u23 23),(R XcA u23 23)⟩,⟨(R u45 XgG 45),(zp false [23,39,51] [] 0 0 (by decide)),(R u45 XgG 45),(R u45 XgG 45)⟩,(zb 3 5 (by decide))⟩,⟨⟨XjI,(R Xse u96 96),XjI,XjI⟩,⟨XgH,(R (R (R Xsf u23 23) u87 87) u124 124),XgH,XgH⟩,bk113.2.1.1.2.1,Xsg⟩,⟨⟨(R u107 (R u91 XjJ 91) 107),(R (R Xsh u76 76) u124 124),(R u107 (R u91 XjJ 91) 107),(R u107 (R u91 XjJ 91) 107)⟩,⟨XgI,(R (R (R Xsi u16 16) u64 64) u128 128),XgI,XgI⟩,(R Xsj u23 23),Xsk⟩,⟨⟨XcB,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),XcB,XcB⟩,⟨XgJ,(zp false [5,39,53] [] 0 0 (by decide)),XgJ,XgJ⟩,bk43.2.2.2.1.2.2,(zp true [14,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R XjK u76 76) u84 84),(R (zp true [7,11,47] [] 0 0 (by decide)) u76 76),(R (R XjK u76 76) u84 84),(R (R XjK u76 76) u84 84)⟩,⟨(R u90 XcC 90),(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),(R u90 XcC 90),(R u90 XcC 90)⟩,⟨(R XgK u128 128),(R (R (R Xsl u30 30) u64 64) u128 128),(R XgK u128 128),(R XgK u128 128)⟩,(zb 9 2 (by decide))⟩,⟨⟨(R XcD u16 16),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u76 76) u78 78),(R XcD u16 16),(R XcD u16 16)⟩,⟨(R XjL u36 36),(zp true [28,38,62] [] 0 0 (by decide)),(R XjL u36 36),(R XjL u36 36)⟩,(R (R (zl 51 1 [50,49,59,35,19] (by decide)) u84 84) u124 124),Xsm⟩,⟨⟨XcE,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),XcE,XcE⟩,⟨XgL,(zp false [3,5,23] [] 0 0 (by decide)),XgL,XgL⟩,Xsn,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76)⟩,⟨⟨(R XcF u87 87),(R Xso u84 84),(R XcF u87 87),(R XcF u87 87)⟩,⟨XgM,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),XgM,XgM⟩,bk45.2.2.2.1.1,(R (R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨XcG,(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),XcG,XcG⟩,⟨XcH,(R (R (R (zp true [14,22,35] [] 0 0 (by decide)) u23 23) u36 36) u87 87),XcH,XcH⟩,⟨XgN,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),XgN,XgN⟩,bk109.2.2.2.1.1⟩,⟨⟨XjM,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),XjM,XjM⟩,⟨(R u92 (R u90 XcI 90) 92),(R (R (R (zp true [22,28,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R u92 (R u90 XcI 90) 92),(R u92 (R u90 XcI 90) 92)⟩,⟨(R u49 XgO 49),(zp false [39,51,53] [] 0 0 (by decide)),(R u49 XgO 49),(R u49 XgO 49)⟩,Xsr⟩,⟨⟨XcJ,(R Xss u76 76),XcJ,XcJ⟩,⟨(R XjN u102 102),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u36 36) u96 96),(R XjN u102 102),(R XjN u102 102)⟩,bk49.2.2.1.1.1,Xsu⟩,⟨⟨(R XjO u78 78),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u36 36) u78 78),(R XjO u78 78),(R XjO u78 78)⟩,⟨XgP,Xsv,XgP,XgP⟩,Xsw,(zp true [7,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨XcK,(R (zp true [28,35] [16] 0 0 (by decide)) u36 36),XcK,XcK⟩,⟨XcL,(R (zp true [14,35,55] [] 0 0 (by decide)) u36 36),XcL,XcL⟩,⟨XgQ,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),XgQ,XgQ⟩,(R Xsx u128 128)⟩,⟨⟨XcM,(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),XcM,XcM⟩,⟨XgR,(R (R (R (R (zp true [22,35,37] [] 0 0 (by decide)) u23 23) u36 36) u87 87) u102 102),XgR,XgR⟩,bk49.1.2.1.2.1,Xsz⟩,⟨⟨XcN,(R (R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u76 76) u87 87),XcN,XcN⟩,⟨XgS,(R XsA u96 96),XgS,XgS⟩,(zu 53 0 [52,61,21] (by decide)),XsB⟩,⟨⟨XcO,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XcO,XcO⟩,⟨XgT,(R (R XsC u64 64) u128 128),XgT,XgT⟩,XsD,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨XcP,(R (zp true [35,41] [32] 0 1 (by decide)) u36 36),XcP,XcP⟩,⟨XcQ,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),XcQ,XcQ⟩,⟨XjP,(R (R (R XsE u30 30) u64 64) u128 128),XjP,XjP⟩,XgU⟩,⟨⟨XcR,(R (R XsF u23 23) u87 87),XcR,XcR⟩,⟨(R u90 XgV 90),(R (R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87) u124 124),(R u90 XgV 90),(R u90 XgV 90)⟩,bk113.1.2.1.2.1,XsH⟩,⟨⟨(R XjQ u26 26),(R (R XsI u76 76) u96 96),(R XjQ u26 26),(R XjQ u26 26)⟩,⟨XgW,(zp true [38,41,47] [] 0 0 (by decide)),XgW,XgW⟩,XsJ,XsK⟩,⟨⟨(R u113 XjR 113),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96),(R u113 XjR 113),(R u113 XjR 113)⟩,⟨XgX,XsL,XgX,XgX⟩,(zu 57 1 [56,61,41] (by decide)),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨XjS,(zp true [47,61] [32] 0 1 (by decide)),XjS,XjS⟩,⟨(R (R XcS u87 87) u96 96),(R (R (R XsM u23 23) u87 87) u96 96),(R (R XcS u87 87) u96 96),(R (R XcS u87 87) u96 96)⟩,⟨XgY,(zp false [23,51,54] [] 0 0 (by decide)),XgY,XgY⟩,(zb 5 5 (by decide))⟩,⟨⟨XcT,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u102 102) u124 124),XcT,XcT⟩,⟨(R (R (R (R XgZ u16 16) u28 28) u30 30) u64 64),(R (R XsN u23 23) u87 87),(R (R (R (R XgZ u16 16) u28 28) u30 30) u64 64),(R (R (R (R XgZ u16 16) u28 28) u30 30) u64 64)⟩,(zu 51 0 [50,55,59] (by decide)),(zb 33 2 (by decide))⟩,⟨⟨(R (R XcU u16 16) u28 28),(R XsO u76 76),(R (R XcU u16 16) u28 28),(R (R XcU u16 16) u28 28)⟩,⟨Xha,(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),Xha,Xha⟩,XsP,XsQ⟩,⟨⟨XcV,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),XcV,XcV⟩,⟨Xhb,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xhb,Xhb⟩,bk107.2.2.2.2.2.2,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨XcW,(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),XcW,XcW⟩,⟨XcX,(R (R XsS u23 23) u87 87),XcX,XcX⟩,⟨Xhc,(R (R XsT u16 16) u30 30),Xhc,Xhc⟩,bk109.2.2.2.2.1⟩,⟨⟨XcY,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u36 36) u78 78),XcY,XcY⟩,⟨(R u92 (R u90 Xhd 90) 92),(R (R (R XsV u23 23) u87 87) u124 124),(R u92 (R u90 Xhd 90) 92),(R u92 (R u90 Xhd 90) 92)⟩,⟨XjT,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u64 64) u128 128),XjT,XjT⟩,XsW⟩,⟨⟨XcZ,(R XsX u76 76),XcZ,XcZ⟩,⟨XjU,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u36 36) u96 96),XjU,XjU⟩,bk49.2.1.2.2.1,Xgm⟩,⟨⟨(R (R Xda u16 16) u30 30),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R (R Xda u16 16) u30 30),(R (R Xda u16 16) u30 30)⟩,⟨Xhe,(R (R XsY u64 64) u128 128),Xhe,Xhe⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64),(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78)⟩⟩,⟨⟨⟨Xdb,(zp true [28,47] [32] 0 1 (by decide)),Xdb,Xdb⟩,⟨Xdc,(R XsZ u124 124),Xdc,Xdc⟩,⟨Xhf,(R Xta u30 30),Xhf,Xhf⟩,Xtb⟩,⟨⟨XjV,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u84 84) u124 124),XjV,XjV⟩,⟨(R Xhg u30 30),(R (R (R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u36 36) u87 87) u124 124),(R Xhg u30 30),(R Xhg u30 30)⟩,bk49.1.2.2.2.2.2,Xtc⟩,⟨⟨Xdd,(R (R (R (R Xtd u23 23) u76 76) u87 87) u124 124),Xdd,Xdd⟩,⟨Xhh,(R (R Xte u96 96) u124 124),Xhh,Xhh⟩,Xtf,Xtg⟩,⟨⟨Xde,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Xde,Xde⟩,⟨Xhi,Xth,Xhi,Xhi⟩,(R Xti u128 128),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨XjW,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),XjW,XjW⟩,⟨Xdf,(R (R Xtj u84 84) u96 96),Xdf,Xdf⟩,⟨Xhj,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xhj,Xhj⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Xdg u23 23),(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),(R Xdg u23 23),(R Xdg u23 23)⟩,⟨Xhk,(R (R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87) u124 124),Xhk,Xhk⟩,bk49.2.1.1.2.2.2,Xtl⟩,⟨⟨Xdh,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u36 36) u76 76),Xdh,Xdh⟩,⟨Xhl,(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),Xhl,Xhl⟩,(R Xtm u102 102),XgU⟩,⟨⟨(R Xdi u26 26),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u36 36) u78 78),(R Xdi u26 26),(R Xdi u26 26)⟩,⟨Xhm,(zp false [5,23,39] [] 0 0 (by decide)),Xhm,Xhm⟩,(R u90 Xtn 90),(R (zp true [13,62] [16] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨(R Xdj u36 36),(zp true [55,62] [32] 0 1 (by decide)),(R Xdj u36 36),(R Xdj u36 36)⟩,⟨(R (R Xdk u26 26) u27 27),(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xdk u26 26) u27 27),(R (R Xdk u26 26) u27 27)⟩,⟨(R (R XjX u16 16) u64 64),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XjX u16 16) u64 64),(R (R XjX u16 16) u64 64)⟩,Xto⟩,⟨⟨Xdl,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u76 76) u78 78),Xdl,Xdl⟩,⟨(R u49 XjY 49),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R u49 XjY 49),(R u49 XjY 49)⟩,Xtp,Xtq⟩,⟨⟨XjZ,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),XjZ,XjZ⟩,⟨Xka,(R (R (R Xtr u30 30) u64 64) u128 128),Xka,Xka⟩,(R Xts u87 87),Xtt⟩,⟨⟨Xdm,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Xdm,Xdm⟩,⟨Xhn,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xhn,Xhn⟩,(R (R Xtu u28 28) u64 64),(R (R (zp true [21,22] [16] 0 0 (by decide)) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xdn,(R (R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87) u124 124),Xdn,Xdn⟩,⟨Xdo,(R Xtv u96 96),Xdo,Xdo⟩,⟨Xkb,(R (R (R Xtw u16 16) u64 64) u128 128),Xkb,Xkb⟩,(R (R (zl 61 0 [60,63,57,53,29] (by decide)) u30 30) u64 64)⟩,⟨⟨Xdp,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Xdp,Xdp⟩,⟨(R u92 (R u91 Xkc 91) 92),(R (R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87) u96 96) u102 102),(R u92 (R u91 Xkc 91) 92),(R u92 (R u91 Xkc 91) 92)⟩,bk113.1.1.2.1.2.1,Xtx⟩,⟨⟨Xdq,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),Xdq,Xdq⟩,⟨Xkd,(R (R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102) u124 124),Xkd,Xkd⟩,bk113.2.2.1.1.1,Xtz⟩,⟨⟨(R Xdr u16 16),(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u96 96),(R Xdr u16 16),(R Xdr u16 16)⟩,⟨Xho,(R (R XtA u64 64) u128 128),Xho,Xho⟩,XtB,(R (R (R (zp true [11,22] [32] 0 0 (by decide)) u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨Xke,(R (R (zp true [31,35] [32] 0 1 (by decide)) u36 36) u96 96),Xke,Xke⟩,⟨Xds,(R (R (R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u36 36) u84 84) u87 87),Xds,Xds⟩,⟨(R u109 Xhp 109),XtC,(R u109 Xhp 109),(R u109 Xhp 109)⟩,(R XtD u64 64)⟩,⟨⟨Xdt,(R (R XtE u23 23) u87 87),Xdt,Xdt⟩,⟨Xkf,(R (R (R (zp true [22,37,41] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Xkf,Xkf⟩,bk113.1.2.2.1.2.1,XtG⟩,⟨⟨Xdu,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u36 36) u76 76),Xdu,Xdu⟩,⟨Xhq,(R (R XtH u96 96) u124 124),Xhq,Xhq⟩,(zl 53 0 [52,55,49,37,21] (by decide)),(zb 53 2 (by decide))⟩,⟨⟨(R (R (R Xdv u76 76) u78 78) u96 96),(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),(R (R (R Xdv u76 76) u78 78) u96 96),(R (R (R Xdv u76 76) u78 78) u96 96)⟩,⟨(R Xhr u102 102),(R XtI u16 16),(R Xhr u102 102),(R Xhr u102 102)⟩,XtJ,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xdw,(R (zp true [37,61] [32] 0 1 (by decide)) u102 102),Xdw,Xdw⟩,⟨(R Xdx u23 23),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u84 84) u102 102),(R Xdx u23 23),(R Xdx u23 23)⟩,⟨(R u45 Xhs 45),(R (R (R XtK u30 30) u64 64) u128 128),(R u45 Xhs 45),(R u45 Xhs 45)⟩,XtL⟩,⟨⟨Xdy,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u96 96) u102 102),Xdy,Xdy⟩,⟨Xht,(R (R (R XtM u23 23) u87 87) u124 124),Xht,Xht⟩,bk113.2.1.2.1.2.1,XtO⟩,⟨⟨Xdz,(R XtP u76 76),Xdz,Xdz⟩,⟨Xhu,XtQ,Xhu,Xhu⟩,XtR,XtS⟩,⟨⟨(R XdA u23 23),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u36 36) u78 78),(R XdA u23 23),(R XdA u23 23)⟩,⟨Xhv,(R XtT u30 30),Xhv,Xhv⟩,XtU,(R (R (zp true [14,22] [32] 0 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨(R Xkg u76 76),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),(R Xkg u76 76),(R Xkg u76 76)⟩,⟨(R u91 (R u90 Xkh 90) 91),(R (R XtV u23 23) u87 87),(R u91 (R u90 Xkh 90) 91),(R u91 (R u90 Xkh 90) 91)⟩,⟨Xhw,(R (R (R XtW u30 30) u64 64) u128 128),Xhw,Xhw⟩,XtX⟩,⟨⟨XdB,(R (R (R (zp true [11,13,35] [] 0 0 (by decide)) u36 36) u76 76) u78 78),XdB,XdB⟩,⟨(R u113 Xki 113),(R (zp true [28,35,47] [] 0 0 (by decide)) u36 36),(R u113 Xki 113),(R u113 Xki 113)⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124),(zb 39 1 (by decide))⟩,⟨⟨Xkj,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Xkj,Xkj⟩,⟨Xhx,(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),Xhx,Xhx⟩,(R XtY u87 87),(zb 62 3 (by decide))⟩,⟨⟨(R XdC u23 23),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R XdC u23 23),(R XdC u23 23)⟩,⟨Xkk,(R (R (R XtZ u30 30) u64 64) u128 128),Xkk,Xkk⟩,Xua,(R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xkl,(R (R (zp true [22,62] [16] 0 0 (by decide)) u23 23) u87 87),Xkl,Xkl⟩,⟨Xkm,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),Xkm,Xkm⟩,⟨Xhy,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Xhy,Xhy⟩,(R (R Xub u30 30) u64 64)⟩,⟨⟨Xkn,(R Xuc u96 96),Xkn,Xkn⟩,⟨(R u92 (R u91 Xko 91) 92),(R (R (R Xud u23 23) u87 87) u96 96),(R u92 (R u91 Xko 91) 92),(R u92 (R u91 Xko 91) 92)⟩,bk113.1.2.1.1.2.2,Xue⟩,⟨⟨XdD,(R (R (R Xuf u23 23) u76 76) u87 87),XdD,XdD⟩,⟨Xkp,(R (R Xug u96 96) u124 124),Xkp,Xkp⟩,bk113.2.1.2.2.2.2,Xui⟩,⟨⟨XdE,(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XdE,XdE⟩,⟨Xhz,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Xhz,Xhz⟩,Xuj,(R (R (zp true [11,37] [32] 0 1 (by decide)) u76 76) u102 102)⟩⟩,⟨⟨⟨XdF,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),XdF,XdF⟩,⟨XdG,(R (R (R Xuk u23 23) u84 84) u87 87),XdG,XdG⟩,⟨Xkq,(R (R (R Xul u30 30) u64 64) u128 128),Xkq,Xkq⟩,(R Xum u128 128)⟩,⟨⟨(R XdH u102 102),(R (R Xun u23 23) u87 87),(R XdH u102 102),(R XdH u102 102)⟩,⟨XhA,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u87 87) u102 102),XhA,XhA⟩,bk113.1.2.2.2.1,Xup⟩,⟨⟨XdI,(R (R (R (zp true [11,31,35] [] 0 0 (by decide)) u36 36) u76 76) u96 96),XdI,XdI⟩,⟨XhB,(R (zp true [35,38,55] [] 0 0 (by decide)) u36 36),XhB,XhB⟩,Xuq,Xur⟩,⟨⟨(R u49 Xkr 49),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u49 Xkr 49),(R u49 Xkr 49)⟩,⟨(R u109 XhC 109),Xus,(R u109 XhC 109),(R u109 XhC 109)⟩,Xut,(R (R (zp true [13,37] [16] 0 0 (by decide)) u78 78) u102 102)⟩⟩,⟨⟨⟨XdJ,(zp true [41,61] [32] 0 1 (by decide)),XdJ,XdJ⟩,⟨XdK,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u84 84) u124 124),XdK,XdK⟩,⟨(R u109 XhD 109),(zp false [23,39,53] [] 0 0 (by decide)),(R u109 XhD 109),(R u109 XhD 109)⟩,(zb 5 0 (by decide))⟩,⟨⟨(R XdL u87 87),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u36 36) u102 102),(R XdL u87 87),(R XdL u87 87)⟩,⟨(R u91 Xks 91),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u23 23) u87 87),(R u91 Xks 91),(R u91 Xks 91)⟩,bk113.2.1.1.1.2.2,Xuv⟩,⟨⟨XdM,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),XdM,XdM⟩,⟨XhE,(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),XhE,XhE⟩,Xuw,Xux⟩,⟨⟨XdN,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102) u124 124),XdN,XdN⟩,⟨XhF,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),XhF,XhF⟩,bk43.2.2.2.1.1,(zp true [14,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R Xkt u76 76) u84 84),(R Xuy u76 76),(R (R Xkt u76 76) u84 84),(R (R Xkt u76 76) u84 84)⟩,⟨(R u92 (R u90 XdO 90) 92),(zp true [21,47,62] [] 0 0 (by decide)),(R u92 (R u90 XdO 90) 92),(R u92 (R u90 XdO 90) 92)⟩,⟨XhG,(R (R (R Xuz u30 30) u64 64) u128 128),XhG,XhG⟩,XuA⟩,⟨⟨(R XdP u16 16),(R (R (zp true [11,13,55] [] 0 0 (by decide)) u76 76) u78 78),(R XdP u16 16),(R XdP u16 16)⟩,⟨(R Xku u36 36),(zp true [28,47,55] [] 0 0 (by decide)),(R Xku u36 36),(R Xku u36 36)⟩,(R (R (zl 51 1 [50,55,59,35,19] (by decide)) u84 84) u124 124),XuB⟩,⟨⟨XdQ,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),XdQ,XdQ⟩,⟨XhH,(R XuC u30 30),XhH,XhH⟩,XuD,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R XdR u87 87),(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),(R XdR u87 87),(R XdR u87 87)⟩,⟨XhI,(R (R (R XuE u16 16) u64 64) u128 128),XhI,XhI⟩,bk45.2.2.2.2.2.1,(R (R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u36 36) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 XdS 1),(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),(R u1 XdS 1),(R u1 XdS 1)⟩,⟨XdT,(R (R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),XdT,XdT⟩,⟨XhJ,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),XhJ,XhJ⟩,bk109.2.2.1.2.2.2⟩,⟨⟨XdU,(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XdU,XdU⟩,⟨(R u92 (R u90 XhK 90) 92),(R (R XuH u23 23) u87 87),(R u92 (R u90 XhK 90) 92),(R u92 (R u90 XhK 90) 92)⟩,⟨XhL,(zp false [39,51,54] [] 0 0 (by decide)),XhL,XhL⟩,XuI⟩,⟨⟨XdV,(R (R XuJ u76 76) u96 96),XdV,XdV⟩,⟨(R Xkv u102 102),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u36 36) u96 96),(R Xkv u102 102),(R Xkv u102 102)⟩,bk49.2.1.2.2.2.2,XuL⟩,⟨⟨(R (R Xkw u16 16) u30 30),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),(R (R Xkw u16 16) u30 30),(R (R Xkw u16 16) u30 30)⟩,⟨XhM,XuM,XhM,XhM⟩,XuN,(zp true [7,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨XdW,(R (zp true [28,35] [32] 0 1 (by decide)) u36 36),XdW,XdW⟩,⟨XdX,(R (zp true [14,35,62] [] 0 0 (by decide)) u36 36),XdX,XdX⟩,⟨XhN,XuO,XhN,XhN⟩,(R XuP u128 128)⟩,⟨⟨XdY,(R (R XuQ u84 84) u96 96),XdY,XdY⟩,⟨XhO,(R (R (R (zp true [22,35,41] [] 0 0 (by decide)) u23 23) u36 36) u87 87),XhO,XhO⟩,bk49.1.2.2.2.1,XuS⟩,⟨⟨XdZ,(R (R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u76 76) u87 87),XdZ,XdZ⟩,⟨XhP,(R XuT u96 96),XhP,XhP⟩,(zu 53 0 [55,49,61] (by decide)),XuU⟩,⟨⟨Xea,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xea,Xea⟩,⟨XhQ,(R (R XuV u64 64) u128 128),XhQ,XhQ⟩,(R XuW u128 128),(R (R (zp true [11,59] [32] 0 1 (by decide)) u76 76) u124 124)⟩⟩,⟨⟨⟨Xeb,(R (zp true [35,55] [16] 1 0 (by decide)) u36 36),Xeb,Xeb⟩,⟨Xec,(R (R XuX u84 84) u124 124),Xec,Xec⟩,⟨Xkx,(R (R (zp false [18,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xkx,Xkx⟩,XuY⟩,⟨⟨Xed,(R (R XuZ u23 23) u87 87),Xed,Xed⟩,⟨XhR,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u87 87),XhR,XhR⟩,(zl 49 1 [51,53,57,33,17] (by decide)),Xva⟩,⟨⟨(R u90 Xee 90),(R (R (R Xvb u76 76) u96 96) u124 124),(R u90 Xee 90),(R u90 Xee 90)⟩,⟨Xky,(zp true [38,41,62] [] 0 0 (by decide)),Xky,Xky⟩,(R Xvc u102 102),Xvd⟩,⟨⟨(R Xkz u26 26),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R Xkz u26 26),(R Xkz u26 26)⟩,⟨XhS,(R Xve u30 30),XhS,XhS⟩,(R u90 Xvf 90),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨XkA,(zp true [47,62] [32] 0 0 (by decide)),XkA,XkA⟩,⟨(R (R (R Xef u84 84) u87 87) u96 96),(R (R (R (zp true [21,22,35] [] 0 0 (by decide)) u23 23) u36 36) u87 87),(R (R (R Xef u84 84) u87 87) u96 96),(R (R (R Xef u84 84) u87 87) u96 96)⟩,⟨(R XhT u16 16),(R (R Xvg u64 64) u128 128),(R XhT u16 16),(R XhT u16 16)⟩,Xvh⟩,⟨⟨Xeg,Xvi,Xeg,Xeg⟩,⟨(R (R (R XhU u16 16) u30 30) u64 64),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u36 36) u96 96),(R (R (R XhU u16 16) u30 30) u64 64),(R (R (R XhU u16 16) u30 30) u64 64)⟩,(zu 51 0 [49,55,59] (by decide)),(zb 33 4 (by decide))⟩,⟨⟨(R (R Xeh u16 16) u28 28),(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R (R Xeh u16 16) u28 28),(R (R Xeh u16 16) u28 28)⟩,⟨XhV,Xvj,XhV,XhV⟩,Xvk,Xvl⟩,⟨⟨Xei,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Xei,Xei⟩,⟨XhW,(zp false [6,23,39] [] 0 0 (by decide)),XhW,XhW⟩,(R u107 (R u91 (zu 58 1 [62,42,26] (by decide)) 91) 107),(zp true [14,62] [16] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XkB,(R (R (R (zp true [22,59] [16] 0 0 (by decide)) u23 23) u87 87) u124 124),XkB,XkB⟩,⟨Xej,(R (R (R Xvm u23 23) u87 87) u124 124),Xej,Xej⟩,⟨XhX,(R (R Xvn u16 16) u30 30),XhX,XhX⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Xek,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),Xek,Xek⟩,⟨(R u90 XkC 90),(R (R Xvp u23 23) u87 87),(R u90 XkC 90),(R u90 XkC 90)⟩,⟨XkD,(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),XkD,XkD⟩,Xvq⟩,⟨⟨Xel,(R Xvr u76 76),Xel,Xel⟩,⟨XkE,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u96 96) u102 102),XkE,XkE⟩,bk113.2.2.1.2.1,Xvt⟩,⟨⟨(R (R Xem u16 16) u30 30),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R Xem u16 16) u30 30),(R (R Xem u16 16) u30 30)⟩,⟨XhY,Xvu,XhY,XhY⟩,(R (zl 55 0 [54,53,51,63,23] (by decide)) u64 64),(R (zp true [11,14] [16] 1 0 (by decide)) u76 76)⟩⟩,⟨⟨⟨Xen,(zp true [28,55] [32] 0 1 (by decide)),Xen,Xen⟩,⟨XkF,(R (R (R Xvv u23 23) u84 84) u87 87),XkF,XkF⟩,⟨XhZ,Xvw,XhZ,XhZ⟩,(R Xvx u64 64)⟩,⟨⟨XkG,(R (R Xvy u23 23) u87 87),XkG,XkG⟩,⟨XkH,(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u23 23) u36 36) u87 87),XkH,XkH⟩,bk49.1.2.2.2.2.1,XvA⟩,⟨⟨Xeo,(R (R (R XvB u23 23) u76 76) u87 87),Xeo,Xeo⟩,⟨Xia,(R XvC u96 96),Xia,Xia⟩,(zu 53 0 [49,61,21] (by decide)),XvD⟩,⟨⟨(R (R (R Xep u76 76) u78 78) u96 96),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R (R (R Xep u76 76) u78 78) u96 96),(R (R (R Xep u76 76) u78 78) u96 96)⟩,⟨(R XkI u102 102),(R (R XvE u64 64) u128 128),(R XkI u102 102),(R XkI u102 102)⟩,(R XvF u128 128),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xeq,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Xeq,Xeq⟩,⟨Xer,(R (R XvG u84 84) u96 96),Xer,Xer⟩,⟨Xib,(R XvH u30 30),Xib,Xib⟩,XfE⟩,⟨⟨Xes,(R XvI u124 124),Xes,Xes⟩,⟨Xic,(R (R XvJ u23 23) u87 87),Xic,Xic⟩,bk49.2.1.1.1.2.1,XvL⟩,⟨⟨XkJ,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u36 36) u76 76),XkJ,XkJ⟩,⟨Xid,(R (R XvM u64 64) u128 128),Xid,Xid⟩,(R XvN u102 102),(zb 59 0 (by decide))⟩,⟨⟨(R u90 XkK 90),(R (R (zp true [13,35,55] [] 0 0 (by decide)) u36 36) u78 78),(R u90 XkK 90),(R u90 XkK 90)⟩,⟨XkL,XvO,XkL,XkL⟩,(R u90 XvP 90),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨(R Xet u36 36),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R Xet u36 36),(R Xet u36 36)⟩,⟨(R (R Xeu u26 26) u27 27),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xeu u26 26) u27 27),(R (R Xeu u26 26) u27 27)⟩,⟨XkM,(R (R XvQ u64 64) u128 128),XkM,XkM⟩,XvR⟩,⟨⟨Xev,(R (R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u23 23) u76 76) u78 78) u87 87),Xev,Xev⟩,⟨(R u49 XkN 49),(R XvS u96 96),(R u49 XkN 49),(R u49 XkN 49)⟩,(R XvT u36 36),XvU⟩,⟨⟨XkO,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),XkO,XkO⟩,⟨XkP,(R (R (R XvV u30 30) u64 64) u128 128),XkP,XkP⟩,(R XvW u87 87),XvX⟩,⟨⟨(R XkQ u23 23),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R XkQ u23 23),(R XkQ u23 23)⟩,⟨Xie,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Xie,Xie⟩,(R (R XvY u28 28) u64 64),(R (R (zp true [21,22] [32] 0 0 (by decide)) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨XkR,(R (R (zp true [22,61] [16] 0 0 (by decide)) u23 23) u87 87),XkR,XkR⟩,⟨Xew,(R (zp true [14,28,35] [] 0 0 (by decide)) u36 36),Xew,Xew⟩,⟨XkS,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),XkS,XkS⟩,(R (R XvZ u30 30) u64 64)⟩,⟨⟨Xex,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Xex,Xex⟩,⟨(R u92 (R u91 XkT 91) 92),(R (R (R Xwa u23 23) u87 87) u96 96),(R u92 (R u91 XkT 91) 92),(R u92 (R u91 XkT 91) 92)⟩,bk113.1.2.1.1.1,Xwc⟩,⟨⟨Xey,(R (R (R Xwd u23 23) u76 76) u87 87),Xey,Xey⟩,⟨XkU,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u102 102),XkU,XkU⟩,bk113.2.2.2.1.1,Xwf⟩,⟨⟨(R Xez u16 16),(R (R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u23 23) u36 36) u78 78) u87 87),(R Xez u16 16),(R Xez u16 16)⟩,⟨(R XkV u36 36),(R Xwg u30 30),(R XkV u36 36),(R XkV u36 36)⟩,Xwh,(R (R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨XeA,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),XeA,XeA⟩,⟨XeB,(R (R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u84 84) u87 87) u102 102),XeB,XeB⟩,⟨XkW,(R (R Xwi u64 64) u128 128),XkW,XkW⟩,(R Xwj u128 128)⟩,⟨⟨XeC,(R (R (R Xwk u23 23) u87 87) u96 96),XeC,XeC⟩,⟨Xif,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Xif,Xif⟩,bk113.1.2.1.2.2.2,Xwm⟩,⟨⟨XeD,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),XeD,XeD⟩,⟨Xig,(R Xwn u96 96),Xig,Xig⟩,(zl 53 0 [55,49,61,37,21] (by decide)),(zb 53 4 (by decide))⟩,⟨⟨(R u49 XkX 49),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u49 XkX 49),(R u49 XkX 49)⟩,⟨(R XkY u102 102),(R Xwo u16 16),(R XkY u102 102),(R XkY u102 102)⟩,Xwp,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96)⟩⟩,⟨⟨⟨XeE,(zp true [41,47] [32] 0 1 (by decide)),XeE,XeE⟩,⟨(R XeF u23 23),(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),(R XeF u23 23),(R XeF u23 23)⟩,⟨(R u45 Xih 45),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 Xih 45),(R u45 Xih 45)⟩,Xwq⟩,⟨⟨XkZ,(R Xwr u96 96),XkZ,XkZ⟩,⟨(R u91 Xla 91),(R (R Xws u23 23) u87 87),(R u91 Xla 91),(R u91 Xla 91)⟩,bk113.2.1.2.1.1,Xwu⟩,⟨⟨XeG,(R (R Xwv u76 76) u124 124),XeG,XeG⟩,⟨Xii,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),Xii,Xii⟩,(zl 54 0 [55,52,50,62,38] (by decide)),Xww⟩,⟨⟨(R (R XeH u84 84) u87 87),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R (R XeH u84 84) u87 87),(R (R XeH u84 84) u87 87)⟩,⟨Xij,(R (R (R Xwx u30 30) u64 64) u128 128),Xij,Xij⟩,bk43.2.2.2.2.1.1,(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨(R Xlb u84 84),(R (R (R Xwy u23 23) u76 76) u87 87),(R Xlb u84 84),(R Xlb u84 84)⟩,⟨(R u91 (R u90 Xlc 90) 91),(R (R Xwz u23 23) u87 87),(R u91 (R u90 Xlc 90) 91),(R u91 (R u90 Xlc 90) 91)⟩,⟨(R Xik u128 128),(R (R (R XwA u30 30) u64 64) u128 128),(R Xik u128 128),(R Xik u128 128)⟩,(zb 7 4 (by decide))⟩,⟨⟨XeI,(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78) u102 102),XeI,XeI⟩,⟨(R u113 Xld 113),(R (zp true [28,35,62] [] 0 0 (by decide)) u36 36),(R u113 Xld 113),(R u113 Xld 113)⟩,(R (R XwB u84 84) u124 124),(zb 39 2 (by decide))⟩,⟨⟨Xle,(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u36 36) u78 78) u84 84),Xle,Xle⟩,⟨Xil,(R (R XwC u64 64) u128 128),Xil,Xil⟩,XwD,XwE⟩,⟨⟨XeJ,(R (R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XeJ,XeJ⟩,⟨Xim,(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xim,Xim⟩,bk45.2.2.2.2.1.1,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xlf,(R (R (zp true [22,62] [16] 1 0 (by decide)) u23 23) u87 87),Xlf,Xlf⟩,⟨XeK,(R XwG u96 96),XeK,XeK⟩,⟨Xin,(R (R (R XwH u16 16) u64 64) u128 128),Xin,Xin⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Xlg,(R (zp true [7,14,35] [] 0 0 (by decide)) u36 36),Xlg,Xlg⟩,⟨(R u92 (R u91 Xlh 91) 92),(R (R (R (R XwI u23 23) u87 87) u96 96) u124 124),(R u92 (R u91 Xlh 91) 92),(R u92 (R u91 Xlh 91) 92)⟩,(R u113 XwJ 113),XwK⟩,⟨⟨XeL,(R (R (R (R XwL u23 23) u76 76) u87 87) u96 96),XeL,XeL⟩,⟨Xli,(R XwM u96 96),Xli,Xli⟩,bk113.2.1.2.2.2.1,(zb 48 2 (by decide))⟩,⟨⟨XeM,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XeM,XeM⟩,⟨Xio,(R (R (R XwO u30 30) u64 64) u128 128),Xio,Xio⟩,XwP,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨XeN,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),XeN,XeN⟩,⟨XeO,(R (R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u84 84) u87 87) u124 124),XeO,XeO⟩,⟨Xlj,XwQ,Xlj,Xlj⟩,XwR⟩,⟨⟨(R (R XeP u78 78) u102 102),(R (R XwS u23 23) u87 87),(R (R XeP u78 78) u102 102),(R (R XeP u78 78) u102 102)⟩,⟨Xip,(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Xip,Xip⟩,bk113.1.2.2.1.2.2,XwU⟩,⟨⟨Xlk,(R (R (R (zp true [11,31,37] [] 0 0 (by decide)) u76 76) u96 96) u102 102),Xlk,Xlk⟩,⟨Xiq,(R (zp true [35,41,47] [] 0 0 (by decide)) u36 36),Xiq,Xiq⟩,XwV,(zb 55 0 (by decide))⟩,⟨⟨(R u113 Xll 113),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u113 Xll 113),(R u113 Xll 113)⟩,⟨(R u109 Xlm 109),(R XwW u30 30),(R u109 Xlm 109),(R u109 Xlm 109)⟩,XwX,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102)⟩⟩,⟨⟨⟨Xln,(zp true [41,62] [32] 0 1 (by decide)),Xln,Xln⟩,⟨XeQ,(R XwY u84 84),XeQ,XeQ⟩,⟨(R u109 Xir 109),(zp false [23,39,54] [] 0 0 (by decide)),(R u109 Xir 109),(R u109 Xir 109)⟩,(zb 5 1 (by decide))⟩,⟨⟨(R XeR u87 87),(R (zp true [7,35,38] [] 0 0 (by decide)) u36 36),(R XeR u87 87),(R XeR u87 87)⟩,⟨(R (R Xis u87 87) u96 96),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xis u87 87) u96 96),(R (R Xis u87 87) u96 96)⟩,bk113.2.1.1.2.2.2,XfC⟩,⟨⟨(R u107 (R u91 Xlo 91) 107),(R Xxa u76 76),(R u107 (R u91 Xlo 91) 107),(R u107 (R u91 Xlo 91) 107)⟩,⟨Xit,Xxb,Xit,Xit⟩,Xxc,Xxd⟩,⟨⟨XeS,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u102 102),XeS,XeS⟩,⟨Xiu,(R (R Xxe u64 64) u128 128),Xiu,Xiu⟩,bk43.2.2.2.2.2.2,(zp true [14,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Xlp,(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),Xlp,Xlp⟩,⟨(R u92 (R u90 XeT 90) 92),(zp true [21,55,62] [] 0 0 (by decide)),(R u92 (R u90 XeT 90) 92),(R u92 (R u90 XeT 90) 92)⟩,⟨Xiv,(R (R (R Xxf u30 30) u64 64) u128 128),Xiv,Xiv⟩,(zb 11 0 (by decide))⟩,⟨⟨(R XeU u16 16),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u76 76) u78 78),(R XeU u16 16),(R XeU u16 16)⟩,⟨Xiw,(zp true [28,47,62] [] 0 0 (by decide)),Xiw,Xiw⟩,(R (R (zl 51 1 [49,55,59,35,19] (by decide)) u84 84) u124 124),Xxg⟩,⟨⟨XeV,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),XeV,XeV⟩,⟨Xix,(zp false [3,6,23] [] 0 0 (by decide)),Xix,Xix⟩,Xxh,(R (R (zp true [7,22] [16] 1 0 (by decide)) u23 23) u87 87)⟩,⟨⟨(R XeW u87 87),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R XeW u87 87),(R XeW u87 87)⟩,⟨Xiy,(R (R (R Xxi u16 16) u64 64) u128 128),Xiy,Xiy⟩,bk45.2.2.2.2.1.2,(R (R (R (zp true [22,37] [16] 1 0 (by decide)) u23 23) u87 87) u102 102)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p23667 ok23667)
  · have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
    have u17 := (R (R (R (R (zp true [22,26] [16] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91)
    have u81 := (R (R (R (R (zp true [22,26] [16] 1 0 (by decide)) u23 23) u27 27) u87 87) u91 91)
    have u33 := (R (R (R (R (zp true [22,26] [32] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91)
    have u97 := (R (R (R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u27 27) u87 87) u91 91)
    have u14 := (R (R (R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u27 27) u78 78) u87 87) u91 91)
    have u100 := (R (R (R (R (R (zp true [22,26,35] [] 0 0 (by decide)) u23 23) u27 27) u36 36) u87 87) u91 91)
    have u38 := (R (R (R (R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91) u102 102)
    have u46 := (R u45 (R u38 (R u14 (zu 45 0 [44,37,13] (by decide)) 14) 38) 45)
    have good : Claims4 f s19883 := ⟨⟨⟨⟨⟨⟨Xaa,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u27 27) u91 91),Xaa,Xaa⟩,⟨Xlq,XnL,Xlq,Xlq⟩,XfG,Xua⟩,⟨⟨Xau,(R (R Xuk u23 23) u87 87),Xau,Xau⟩,⟨(R Xdx u23 23),(R XoH u30 30),(R Xdx u23 23),(R Xdx u23 23)⟩,(R u109 Xgc 109),XpO⟩,⟨⟨Xcu,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u27 27) u91 91),Xcu,Xcu⟩,(R u90 (zu 29 1 [28,31,25] (by decide)) 90),(zu 51 1 [49,55,59] (by decide)),XnX⟩,⟨⟨(R (R (R u14 Xaw 14) u16 16) u46 46),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R (R (R u14 Xaw 14) u16 16) u46 46),(R (R (R u14 Xaw 14) u16 16) u46 46)⟩,(R u100 XfM 100),Xsw,(zp true [7,21,59] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xen,XtP,Xen,Xen⟩,⟨Xdm,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),Xdm,Xdm⟩,XgD,(zu 61 0 [60,57,53] (by decide))⟩,⟨⟨XeC,XwY,XeC,XeC⟩,⟨(R Xap u87 87),(R XvH u30 30),(R Xap u87 87),(R Xap u87 87)⟩,XhL,XpZ⟩,⟨⟨Xdu,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u27 27) u91 91),Xdu,Xdu⟩,(R (R (zl 30 0 [31,28,26,22,14] (by decide)) u23 23) u27 27),bk113.2.2.1.2.2.2,Xtg⟩,⟨⟨Xaz,(R (R (R Xou u30 30) u64 64) u128 128),Xaz,Xaz⟩,(R (R u38 XgI 38) u46 46),Xqd,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨Xcl,(R (R Xqu u23 23) u87 87),Xcl,Xcl⟩,⟨Xej,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Xej,Xej⟩,bk107.2.1.2.1.1,(R Xrm u64 64)⟩,⟨⟨(R Xbi u87 87),(R (R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),(R Xbi u87 87),(R Xbi u87 87)⟩,⟨(R u92 (R u90 Xlr 90) 92),(R (R (R XwA u30 30) u64 64) u128 128),(R u92 (R u90 Xlr 90) 92),(R u92 (R u90 Xlr 90) 92)⟩,bk113.1.2.2.1.1,Xqi⟩,⟨⟨Xco,(zp true [28,59,62] [] 0 0 (by decide)),Xco,Xco⟩,(R (R (R (R Xgr u16 16) u28 28) u30 30) u64 64),Xqk,Xsk⟩,⟨⟨(R Xdv u78 78),(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Xdv u78 78),(R Xdv u78 78)⟩,Xix,XnM,(zp true [7,59,62] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R XaU u36 36),(zp true [14,28,61] [] 0 0 (by decide)),(R XaU u36 36),(R XaU u36 36)⟩,⟨Xds,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),Xds,Xds⟩,Xgi,XtL⟩,⟨⟨(R XcD u16 16),(R (R XwI u23 23) u87 87),(R XcD u16 16),(R XcD u16 16)⟩,(R u92 (R u90 (zu 27 1 [25,11,59] (by decide)) 90) 92),bk113.2.1.2.1.2.1,Xuv⟩,⟨⟨(R u92 Xls 92),Xwn,(R u92 Xls 92),(R u92 Xls 92)⟩,(R (R Xfm u97 97) u102 102),Xqr,(zp true [7,11,28] [] 0 0 (by decide))⟩,⟨⟨Xlt,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Xlt,Xlt⟩,(R u100 XhQ 100),bk43.2.2.2.2.1.2,(R (R Xwd u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xas,Xpr,Xas,Xas⟩,⟨Xlu,(R XqR u30 30),Xlu,Xlu⟩,XfQ,bk45.2.2.2.2.2.1⟩,⟨⟨XaK,(R (R (zp true [19,26,41] [] 0 0 (by decide)) u27 27) u91 91),XaK,XaK⟩,⟨(R Xlv u23 23),(R XrV u30 30),(R Xlv u23 23),(R Xlv u23 23)⟩,(R (R (R Xgq u16 16) u46 46) u64 64),Xqy⟩,⟨⟨Xby,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u27 27) u91 91),Xby,Xby⟩,(R u90 XgV 90),(R u100 (zu 51 1 [55,59,35] (by decide)) 100),XoF⟩,⟨⟨(R (R (R (R u14 Xem 14) u16 16) u30 30) u46 46),(zp false [17,23] [46] 0 1 (by decide)),(R (R (R (R u14 Xem 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Xem 14) u16 16) u30 30) u46 46)⟩,(R u45 (R u38 (zu 36 0 [37,38,44] (by decide)) 38) 45),(zl 55 0 [54,53,51,39,23] (by decide)),(R (R Xwk u23 23) u87 87)⟩⟩,⟨⟨⟨Xbc,Xxa,Xbc,Xbc⟩,⟨XeJ,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),XeJ,XeJ⟩,XhI,(R (R XrK u30 30) u46 46)⟩,⟨⟨(R (R XeP u78 78) u102 102),(R (R XsM u23 23) u87 87),(R (R XeP u78 78) u102 102),(R (R XeP u78 78) u102 102)⟩,⟨(R Xef u87 87),(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),(R Xef u87 87),(R Xef u87 87)⟩,bk113.1.1.2.2.1,XqH⟩,⟨⟨(R u14 XdI 14),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u27 27) u91 91),(R u14 XdI 14),(R u14 XdI 14)⟩,(zu 30 1 [31,14,62] (by decide)),(zl 52 1 [53,54,60,36,20] (by decide)),Xur⟩,⟨⟨Xlw,Xpc,Xlw,Xlw⟩,Xgd,(R Xti u128 128),Xok⟩⟩,⟨⟨⟨Xcz,(R (R Xra u23 23) u87 87),Xcz,Xcz⟩,⟨Xew,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xew,Xew⟩,(R u107 (R u100 (zu 43 1 [42,35,59] (by decide)) 100) 107),(R Xpp u128 128)⟩,⟨⟨(R XbG u87 87),(R (R (R (R (zp true [22,26,62] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),(R XbG u87 87),(R XbG u87 87)⟩,⟨(R u92 (R u90 Xbs 90) 92),(R (R (R Xuz u30 30) u64 64) u128 128),(R u92 (R u90 Xbs 90) 92),(R u92 (R u90 Xbs 90) 92)⟩,bk113.1.2.2.2.2.1,Xtl⟩,⟨⟨Xlx,(zp true [31,38,61] [] 0 0 (by decide)),Xlx,Xlx⟩,(R u92 (zu 31 1 [30,27,23] (by decide)) 92),(R Xop u102 102),Xqs⟩,⟨⟨(R (R Xdi u17 17) u26 26),(R (R XsY u64 64) u128 128),(R (R Xdi u17 17) u26 26),(R (R Xdi u17 17) u26 26)⟩,(R u38 XhM 38),(R u90 Xvf 90),(R (R XpP u23 23) u87 87)⟩⟩,⟨⟨⟨Xly,Xnv,Xly,Xly⟩,⟨XdG,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XdG,XdG⟩,Xgv,Xvh⟩,⟨⟨Xbt,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u23 23) u87 87),Xbt,Xbt⟩,XhO,bk113.2.1.1.2.2.2,Xtq⟩,⟨⟨(R u92 Xlz 92),(zp false [3,17] [40] 1 0 (by decide)),(R u92 Xlz 92),(R u92 Xlz 92)⟩,Xfx,(R Xts u87 87),(R (R XrL u23 23) u87 87)⟩,⟨⟨XeS,(R (R XvE u64 64) u128 128),XeS,XeS⟩,(R Xhr u102 102),bk107.2.2.2.1.1,(R (R (R (R (zp true [11,22,26] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨Xdn,XnJ,Xdn,Xdn⟩,⟨(R u92 XlA 92),(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),(R u92 XlA 92),(R u92 XlA 92)⟩,Xfi,bk109.2.2.2.1.1⟩,⟨⟨Xba,XuX,Xba,Xba⟩,⟨XlB,(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),XlB,XlB⟩,(R Xik u128 128),Xre⟩,⟨⟨XbQ,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u27 27) u91 91),XbQ,XbQ⟩,(zu 29 1 [31,21,61] (by decide)),bk49.2.2.1.1.1,Xpm⟩,⟨⟨(R Xez u16 16),(R (R Xqq u64 64) u128 128),(R Xez u16 16),(R Xez u16 16)⟩,(R u38 Xgo 38),Xrj,(R (R Xqg u23 23) u87 87)⟩⟩,⟨⟨⟨Xak,(zp true [14,19,31] [] 0 0 (by decide)),Xak,Xak⟩,⟨(R (R XeW u81 81) u87 87),(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),(R (R XeW u81 81) u87 87),(R (R XeW u81 81) u87 87)⟩,XgN,(R XpV u128 128)⟩,⟨⟨Xed,(R (R (zp true [21,26,62] [] 0 0 (by decide)) u27 27) u91 91),Xed,Xed⟩,⟨(R (R (R XlC u17 17) u26 26) u27 27),(R (R (R XtK u30 30) u64 64) u128 128),(R (R (R XlC u17 17) u26 26) u27 27),(R (R (R XlC u17 17) u26 26) u27 27)⟩,bk49.1.2.1.2.2.2,XoK⟩,⟨⟨XlD,XqV,XlD,XlD⟩,(R (zl 30 1 [31,28,26,14,62] (by decide)) u91 91),XqJ,(zb 57 0 (by decide))⟩,⟨⟨XlE,(R (R (zp false [57,63] [46] 0 1 (by decide)) u64 64) u128 128),XlE,XlE⟩,Xgs,bk113.2.2.2.2.1.2,(zp true [7,31,47] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XlF,(R (R (zp true [14,26,41] [] 0 0 (by decide)) u27 27) u91 91),XlF,XlF⟩,⟨Xag,(R XpM u16 16),Xag,Xag⟩,Xfb,XnE⟩,⟨⟨XbZ,(R (R Xqx u23 23) u87 87),XbZ,XbZ⟩,(R u92 (R u90 Xgg 90) 92),bk113.1.2.2.2.2.2,(zb 30 2 (by decide))⟩,⟨⟨XlG,XsA,XlG,XlG⟩,(R u92 (zu 31 1 [29,27,15] (by decide)) 92),XoU,XqY⟩,⟨⟨(R Xcp u81 81),(R Xwg u30 30),(R Xcp u81 81),(R Xcp u81 81)⟩,(R u38 Xgu 38),(R u90 (zu 57 1 [59,61,25] (by decide)) 90),Xqz⟩⟩,⟨⟨⟨(R u100 XlH 100),(zp true [14,41,55] [] 0 0 (by decide)),(R u100 XlH 100),(R u100 XlH 100)⟩,⟨XcQ,(R (R (R XwH u16 16) u64 64) u128 128),XcQ,XcQ⟩,XfB,XvR⟩,⟨⟨XbM,(R (R Xrw u23 23) u87 87),XbM,XbM⟩,Xgw,(zu 51 0 [50,59,19] (by decide)),(zb 38 5 (by decide))⟩,⟨⟨(R u45 (R u14 XlI 14) 45),(zp false [3,51] [40] 1 0 (by decide)),(R u45 (R u14 XlI 14) 45),(R u45 (R u14 XlI 14) 45)⟩,(R u100 XhP 100),(R XtY u87 87),(zp true [7,14,59] [] 0 0 (by decide))⟩,⟨⟨Xei,(R (R Xrs u16 16) u30 30),Xei,Xei⟩,(R u109 XhC 109),(R (R Xtu u28 28) u64 64),(R (R XqI u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨XdW,Xvb,XdW,XdW⟩,⟨(R u92 XlJ 92),(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u92 XlJ 92),(R u92 XlJ 92)⟩,Xfw,bk109.2.2.2.2.1⟩,⟨⟨(R u38 (R u14 Xbx 14) 38),XvG,(R u38 (R u14 Xbx 14) 38),(R u38 (R u14 Xbx 14) 38)⟩,⟨XlK,(R (R (R XsE u30 30) u64 64) u128 128),XlK,XlK⟩,Xiv,XrN⟩,⟨⟨XlL,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u27 27) u91 91),XlL,XlL⟩,Xic,bk113.2.2.1.1.2.2,XsB⟩,⟨⟨XlM,(zp false [23,51] [46] 0 1 (by decide)),XlM,XlM⟩,(R u38 Xgz 38),XrT,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨XaA,Xso,XaA,XaA⟩,⟨XdT,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),XdT,XdT⟩,Xhc,(R XqF u128 128)⟩,⟨⟨Xes,(R (R (R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),Xes,Xes⟩,⟨(R u90 XcC 90),(R (R (R XoX u30 30) u64 64) u128 128),(R u90 XcC 90),(R u90 XcC 90)⟩,bk49.1.2.2.1.2.2,XrY⟩,⟨⟨(R u90 XaD 90),XrC,(R u90 XaD 90),(R u90 XaD 90)⟩,(R (R (R Xfg u16 16) u28 28) u30 30),Xsa,Xrz⟩,⟨⟨(R XlN u78 78),(R (R XpR u64 64) u128 128),(R XlN u78 78),(R XlN u78 78)⟩,Xil,Xpu,Xse⟩⟩,⟨⟨⟨XlO,(R (R (zp true [14,26,62] [] 0 0 (by decide)) u27 27) u91 91),XlO,XlO⟩,⟨XbP,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),XbP,XbP⟩,XhN,Xgm⟩,⟨⟨Xcr,(R (R Xwa u23 23) u87 87),Xcr,Xcr⟩,(R u92 (R u90 (zu 27 1 [25,31,11] (by decide)) 90) 92),bk49.2.1.1.2.2.2,XtO⟩,⟨⟨(R (R Xeh u16 16) u28 28),XvC,(R (R Xeh u16 16) u28 28),(R (R Xeh u16 16) u28 28)⟩,XfS,(R Xsj u23 23),XwE⟩,⟨⟨(R (R (R XlP u81 81) u87 87) u91 91),(R (R (R XwO u30 30) u64 64) u128 128),(R (R (R XlP u81 81) u87 87) u91 91),(R (R (R XlP u81 81) u87 87) u91 91)⟩,(R u100 Xio 100),(R u90 Xtn 90),(zp true [11,14,61] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XdU,(R (R Xvv u23 23) u87 87),XdU,XdU⟩,⟨Xdf,(R (R XnZ u64 64) u128 128),Xdf,Xdf⟩,(R u45 XgG 45),(zb 8 1 (by decide))⟩,⟨⟨Xcf,(R (R Xsf u23 23) u87 87),Xcf,Xcf⟩,XgF,(zu 51 1 [50,55,59] (by decide)),Xxg⟩,⟨⟨XdQ,XtQ,XdQ,XdQ⟩,(R u100 XfA 100),XuD,XuQ⟩,⟨⟨(R u92 XlQ 92),(R (R (R Xpt u16 16) u64 64) u128 128),(R u92 XlQ 92),(R u92 XlQ 92)⟩,XhS,(R (R XrI u28 28) u64 64),(R (R (zp true [11,26,28] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbp,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u27 27) u91 91),Xbp,Xbp⟩,⟨XlR,XsL,XlR,XlR⟩,XgA,bk45.2.2.2.2.1.1⟩,⟨⟨XbL,(R (R Xqe u23 23) u87 87),XbL,XbL⟩,⟨(R XeF u23 23),Xrl,(R XeF u23 23),(R XeF u23 23)⟩,XgY,Xsr⟩,⟨⟨XdD,(R (R (zp true [26,28,38] [] 0 0 (by decide)) u27 27) u91 91),XdD,XdD⟩,(zu 29 1 [28,31,21] (by decide)),(R u100 XrD 100),XqA⟩,⟨⟨(R (R (R (R u14 XbN 14) u16 16) u30 30) u46 46),(R (R (R XpC u16 16) u64 64) u128 128),(R (R (R (R u14 XbN 14) u16 16) u30 30) u46 46),(R (R (R (R u14 XbN 14) u16 16) u30 30) u46 46)⟩,(R u100 XhB 100),XuN,Xrn⟩⟩,⟨⟨⟨XaN,(zp true [11,41,55] [] 0 0 (by decide)),XaN,XaN⟩,⟨(R (R XlS u17 17) u23 23),(R (R Xox u64 64) u128 128),(R (R XlS u17 17) u23 23),(R (R XlS u17 17) u23 23)⟩,Xim,(R (R (zl 61 0 [60,63,57,53,45] (by decide)) u46 46) u64 64)⟩,⟨⟨(R Xbe u78 78),(zp true [19,59,62] [] 0 0 (by decide)),(R Xbe u78 78),(R Xbe u78 78)⟩,⟨(R XbF u87 87),(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),(R XbF u87 87),(R XbF u87 87)⟩,Xfl,Xsz⟩,⟨⟨(R u14 XeD 14),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u27 27) u91 91),(R u14 XeD 14),(R u14 XeD 14)⟩,(R (R (zl 30 0 [28,26,22,14,62] (by decide)) u23 23) u27 27),bk113.2.2.1.2.2.1,XvD⟩,⟨⟨XbR,(R (R (R XqX u30 30) u64 64) u128 128),XbR,XbR⟩,(R (R u38 XhE 38) u46 46),XsD,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨Xdw,(R (R XsS u23 23) u87 87),Xdw,Xdw⟩,⟨XaJ,(R (R (R XuE u16 16) u64 64) u128 128),XaJ,XaJ⟩,(R u107 (R u100 (zu 43 1 [42,47,35] (by decide)) 100) 107),(R XtD u64 64)⟩,⟨⟨(R XdL u87 87),(R (R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),(R XdL u87 87),(R XdL u87 87)⟩,⟨(R u92 (R u90 XlT 90) 92),(R (R (R XpF u30 30) u64 64) u128 128),(R u92 (R u90 XlT 90) 92),(R u92 (R u90 XlT 90) 92)⟩,bk113.1.2.2.1.2.1,XsH⟩,⟨⟨Xdz,(zp true [31,38,41] [] 0 0 (by decide)),Xdz,Xdz⟩,(R u92 (zu 31 1 [30,29,27] (by decide)) 92),XsJ,Xux⟩,⟨⟨(R (R XlU u17 17) u26 26),Xsv,(R (R XlU u17 17) u26 26),(R (R XlU u17 17) u26 26)⟩,Xfa,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26),(zp true [7,61,62] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XlV,(zp true [14,28,62] [] 0 0 (by decide)),XlV,XlV⟩,⟨XeB,(R (R Xvn u16 16) u30 30),XeB,XeB⟩,Xhf,Xwq⟩,⟨⟨(R XdP u16 16),(R (R Xny u23 23) u87 87),(R XdP u16 16),(R XdP u16 16)⟩,(R u92 (zu 27 1 [31,11,59] (by decide)) 92),bk113.2.1.2.1.1,XfC⟩,⟨⟨XlW,(zp true [38,59,61] [] 0 0 (by decide)),XlW,XlW⟩,(R u107 (R u100 (zu 34 1 [35,38,42] (by decide)) 100) 107),XsP,(zp true [7,11,31] [] 0 0 (by decide))⟩,⟨⟨Xbk,Xth,Xbk,Xbk⟩,(R u100 Xfp 100),bk107.2.2.2.2.1.1,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨XbJ,(zp true [11,28,59] [] 0 0 (by decide)),XbJ,XbJ⟩,⟨(R u92 XlX 92),XvO,(R u92 XlX 92),(R u92 XlX 92)⟩,XgJ,bk45.2.2.2.2.1.2⟩,⟨⟨Xce,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u27 27) u91 91),Xce,Xce⟩,⟨XdK,(R (R (R Xul u30 30) u64 64) u128 128),XdK,XdK⟩,XfH,XsW⟩,⟨⟨XcN,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u27 27) u91 91),XcN,XcN⟩,XhR,(R u100 (zu 51 1 [55,35,19] (by decide)) 100),Xrh⟩,⟨⟨XaM,Xxb,XaM,XaM⟩,(R u45 (R u38 (zu 36 0 [37,44,4] (by decide)) 38) 45),(R XoG u64 64),(R (R Xun u23 23) u87 87)⟩⟩,⟨⟨⟨Xcv,Xqp,Xcv,Xcv⟩,⟨Xbo,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),Xbo,Xbo⟩,Xiy,(R (R (R Xub u30 30) u46 46) u64 64)⟩,⟨⟨(R (R Xam u78 78) u102 102),(R (R XtV u23 23) u87 87),(R (R Xam u78 78) u102 102),(R (R Xam u78 78) u102 102)⟩,⟨XaF,(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),XaF,XaF⟩,bk113.1.2.1.1.1,Xtc⟩,⟨⟨(R u14 Xan 14),(R (R (zp true [26,59,62] [] 0 0 (by decide)) u27 27) u91 91),(R u14 Xan 14),(R u14 Xan 14)⟩,XgH,XnB,Xql⟩,⟨⟨XlY,(R (R XrF u64 64) u128 128),XlY,XlY⟩,Xha,(R XvF u128 128),XvI⟩⟩,⟨⟨⟨XlZ,(R (R (zp true [14,26,28] [] 0 0 (by decide)) u27 27) u91 91),XlZ,XlZ⟩,⟨XaZ,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),XaZ,XaZ⟩,(R u107 (R u100 (zu 43 1 [42,35,11] (by decide)) 100) 107),(R XrW u128 128)⟩,⟨⟨XcT,(R (R Xnq u23 23) u87 87),XcT,XcT⟩,⟨(R u92 (R u90 XcI 90) 92),(R (R (R Xxf u30 30) u64 64) u128 128),(R u92 (R u90 XcI 90) 92),(R u92 (R u90 XcI 90) 92)⟩,bk113.1.2.2.2.1,XvL⟩,⟨⟨Xma,XwM,Xma,Xma⟩,(R u92 (zu 31 1 [30,27,15] (by decide)) 92),(R XqQ u102 102),XsQ⟩,⟨⟨(R u90 Xmb 90),Xvu,(R u90 Xmb 90),(R u90 Xmb 90)⟩,Xhe,(R u90 Xor 90),(R (R (zp true [11,14,26] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u100 Xmc 100),(zp true [14,31,59] [] 0 0 (by decide)),(R u100 Xmc 100),(R u100 Xmc 100)⟩,⟨XeO,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),XeO,XeO⟩,(R u109 Xhp 109),Xos⟩,⟨⟨XcJ,(R (R Xol u23 23) u87 87),XcJ,XcJ⟩,(R Xfo u30 30),bk113.2.1.1.1.2.1,XvU⟩,⟨⟨Xmd,(zp false [3,17] [46] 0 1 (by decide)),Xmd,Xmd⟩,(R u100 XfK 100),(R XvW u87 87),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u27 27) u91 91)⟩,⟨⟨Xar,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),Xar,Xar⟩,(R u45 XfN 45),bk107.2.2.2.2.2.2,(R (R Xuf u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨XaY,Xqj,XaY,XaY⟩,⟨(R u92 Xme 92),(R XtT u30 30),(R u92 Xme 92),(R u92 Xme 92)⟩,Xge,bk109.2.2.1.2.2.2⟩,⟨⟨Xct,(zp true [19,28,61] [] 0 0 (by decide)),Xct,Xct⟩,⟨Xmf,XwQ,Xmf,Xmf⟩,(R XfR u128 128),Xtx⟩,⟨⟨Xdd,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u27 27) u91 91),Xdd,Xdd⟩,(R u90 Xfq 90),bk49.2.1.2.2.2.2,XrR⟩,⟨⟨XdE,(zp false [18,23] [46] 0 1 (by decide)),XdE,XdE⟩,(R u38 Xhl 38),XtB,(R (R XsF u23 23) u87 87)⟩⟩,⟨⟨⟨XbA,(zp true [14,19,41] [] 0 0 (by decide)),XbA,XbA⟩,⟨(R Xab u81 81),(R (R XrH u64 64) u128 128),(R Xab u81 81),(R Xab u81 81)⟩,XhJ,(R Xsx u128 128)⟩,⟨⟨XaC,(zp true [21,28,59] [] 0 0 (by decide)),XaC,XaC⟩,⟨(R (R (R Xeu u17 17) u26 26) u27 27),(R (R Xpw u64 64) u128 128),(R (R (R Xeu u17 17) u26 26) u27 27),(R (R (R Xeu u17 17) u26 26) u27 27)⟩,bk49.1.2.1.2.2.1,Xrp⟩,⟨⟨(R u90 Xee 90),XvS,(R u90 Xee 90),(R u90 Xee 90)⟩,(R Xis u87 87),(R u38 Xtf 38),(zb 57 5 (by decide))⟩,⟨⟨Xmg,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Xmg,Xmg⟩,XfI,bk113.2.2.2.2.2.2,Xpy⟩⟩,⟨⟨⟨Xao,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u27 27) u91 91),Xao,Xao⟩,⟨Xbw,(R (R (R XnS u16 16) u64 64) u128 128),Xbw,Xbw⟩,(R (R u45 XfX 45) u46 46),XgU⟩,⟨⟨Xdl,(R (R XsV u23 23) u87 87),Xdl,Xdl⟩,(R u92 (R u90 Xhd 90) 92),bk113.1.2.1.2.1,(zb 30 3 (by decide))⟩,⟨⟨(R (R XbH u16 16) u28 28),XuT,(R (R XbH u16 16) u28 28),(R (R XbH u16 16) u28 28)⟩,(zu 31 1 [29,23,15] (by decide)),XtR,Xtt⟩,⟨⟨Xmh,Xpn,Xmh,Xmh⟩,Xho,(R u90 (zu 57 1 [59,49,25] (by decide)) 90),XsX⟩⟩,⟨⟨⟨Xcq,XqD,Xcq,Xcq⟩,⟨Xec,(R (R (R Xnw u16 16) u64 64) u128 128),Xec,Xec⟩,(R u45 Xhs 45),XoY⟩,⟨⟨XcZ,(R (R XtM u23 23) u87 87),XcZ,XcZ⟩,(zu 28 1 [30,24,20] (by decide)),Xot,XpH⟩,⟨⟨(R u45 (R u14 Xmi 14) 45),(zp false [3,51] [46] 0 1 (by decide)),(R u45 (R u14 Xmi 14) 45),(R u45 (R u14 Xmi 14) 45)⟩,(R u100 Xgk 100),XwD,(zp true [7,14,61] [] 0 0 (by decide))⟩,⟨⟨XaI,(R XtI u16 16),XaI,XaI⟩,(R u109 Xfe 109),(R (R XvY u28 28) u64 64),(R (R Xtd u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xax,Xon,Xax,Xax⟩,⟨Xmj,(R (R Xxe u64 64) u128 128),Xmj,Xmj⟩,Xhn,bk109.2.2.1.2.2.1⟩,⟨⟨(R u38 XcM 38),XoQ,(R u38 XcM 38),(R u38 XcM 38)⟩,⟨Xmk,(R Xoi u30 30),Xmk,Xmk⟩,XeY,Xue⟩,⟨⟨Xeo,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u27 27) u91 91),Xeo,Xeo⟩,XfD,bk113.2.2.1.1.2.1,XuU⟩,⟨⟨Xbz,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),Xbz,Xbz⟩,(R u38 Xhu 38),Xuj,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨XbS,(R (R (R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),XbS,XbS⟩,⟨Xat,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),Xat,Xat⟩,XhX,Xtb⟩,⟨⟨Xcn,(R (R (R (R (zp true [22,26,31] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),Xcn,Xcn⟩,⟨(R (R Xml u81 81) u91 91),(R (R (R XrB u30 30) u64 64) u128 128),(R (R Xml u81 81) u91 91),(R (R Xml u81 81) u91 91)⟩,bk49.1.2.2.1.2.1,Xup⟩,⟨⟨(R XbV u78 78),(zp true [28,55,59] [] 0 0 (by decide)),(R XbV u78 78),(R XbV u78 78)⟩,(R (R (R (R XgZ u16 16) u28 28) u30 30) u64 64),Xuq,XtS⟩,⟨⟨(R XaP u78 78),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R XaP u78 78),(R XaP u78 78)⟩,XfT,Xsd,Xvi⟩⟩,⟨⟨⟨(R Xmm u36 36),Xtv,(R Xmm u36 36),(R Xmm u36 36)⟩,⟨Xdc,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),Xdc,Xdc⟩,Xfn,XfE⟩,⟨⟨XdB,(R (R Xpj u23 23) u87 87),XdB,XdB⟩,(R u92 (R u90 (zu 27 1 [25,31,59] (by decide)) 90) 92),bk49.2.1.1.1.2.1,Xwu⟩,⟨⟨(R (R XaH u16 16) u28 28),XoM,(R (R XaH u16 16) u28 28),(R (R XaH u16 16) u28 28)⟩,(R u100 Xiw 100),Xuw,(zp true [7,11,14] [] 0 0 (by decide))⟩,⟨⟨(R (R XeH u81 81) u87 87),(R (R Xqc u64 64) u128 128),(R (R XeH u81 81) u87 87),(R (R XeH u81 81) u87 87)⟩,Xfc,(R u90 XvP 90),(R (R Xrf u23 23) u87 87)⟩⟩,⟨⟨⟨Xmn,(R (R (R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),Xmn,Xmn⟩,⟨Xer,XqE,Xer,Xer⟩,(R u109 XhD 109),XpG⟩,⟨⟨Xdq,(R (R XnN u23 23) u87 87),Xdq,Xdq⟩,XhA,(R u100 Xpa 100),Xnt⟩,⟨⟨XeV,(R (R (zp false [9,63] [46] 0 1 (by decide)) u64 64) u128 128),XeV,XeV⟩,(R u100 Xgx 100),Xxh,(R (R Xvy u23 23) u87 87)⟩,⟨⟨Xmo,Xsc,Xmo,Xmo⟩,(R Xfs u46 46),(R u92 (zu 59 1 [58,51,27] (by decide)) 92),(R (R (zp true [11,26,31] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨XcG,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u27 27) u91 91),XcG,XcG⟩,⟨(R u92 Xmp 92),(R Xve u30 30),(R u92 Xmp 92),(R u92 Xmp 92)⟩,Xhv,bk45.2.2.2.1.2.1⟩,⟨⟨XcY,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u27 27) u91 91),XcY,XcY⟩,⟨(R Xbh u23 23),XtC,(R Xbh u23 23),(R Xbh u23 23)⟩,(R (R XhT u16 16) u46 46),XuI⟩,⟨⟨XeL,(R (R (zp true [26,28,41] [] 0 0 (by decide)) u27 27) u91 91),XeL,XeL⟩,(zu 29 1 [28,31,61] (by decide)),(zu 51 1 [49,55,19] (by decide)),Xgm⟩,⟨⟨(R (R (R (R u14 Xda 14) u16 16) u30 30) u46 46),(R (R (R Xsi u16 16) u64 64) u128 128),(R (R (R (R u14 Xda 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Xda 14) u16 16) u30 30) u46 46)⟩,(R u100 Xiq 100),XnY,(R (R (R (R (zp true [7,22,26] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91)⟩⟩,⟨⟨⟨Xch,Xwv,Xch,Xch⟩,⟨(R (R XaX u17 17) u23 23),(R (R (R XqZ u30 30) u64 64) u128 128),(R (R XaX u17 17) u23 23),(R (R XaX u17 17) u23 23)⟩,bk107.2.1.1.2.1.1,(R (R (R XvZ u30 30) u46 46) u64 64)⟩,⟨⟨(R (R Xcx u78 78) u102 102),(R (R (R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),(R (R Xcx u78 78) u102 102),(R (R Xcx u78 78) u102 102)⟩,⟨(R Xmq u87 87),(R (R (R XoR u30 30) u64 64) u128 128),(R Xmq u87 87),(R Xmq u87 87)⟩,Xgh,XuS⟩,⟨⟨(R u14 Xbf 14),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u27 27) u91 91),(R u14 Xbf 14),(R u14 Xbf 14)⟩,(zu 30 1 [31,28,14] (by decide)),bk113.2.1.2.2.2.2,Xsb⟩,⟨⟨Xmr,(R (R (R Xtr u30 30) u64 64) u128 128),Xmr,Xmr⟩,(R (R u38 Xit 38) u46 46),(R XuW u128 128),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨XeE,(R (R Xvm u23 23) u87 87),XeE,XeE⟩,⟨Xcd,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),Xcd,Xcd⟩,bk107.2.1.2.2.2.2,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R XeR u87 87),(R (R (R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),(R XeR u87 87),(R XeR u87 87)⟩,⟨(R u90 Xad 90),(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),(R u90 Xad 90),(R u90 Xad 90)⟩,bk113.1.2.1.2.2.2,Xva⟩,⟨⟨XeG,XrP,XeG,XeG⟩,(zu 31 1 [30,29,23] (by decide)),(R Xvc u102 102),Xxd⟩,⟨⟨(R XaE u17 17),XuM,(R XaE u17 17),(R XaE u17 17)⟩,(R u38 XfW 38),(zu 57 1 [56,59,61] (by decide)),(zp true [11,14,19] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R u100 Xms 100),XwG,(R u100 Xms 100),(R u100 Xms 100)⟩,⟨Xbd,(R (R (R (R Xoz u16 16) u30 30) u64 64) u128 128),Xbd,Xbd⟩,XhZ,Xpx⟩,⟨⟨(R XeU u16 16),(R (R XpX u23 23) u87 87),(R XeU u16 16),(R XeU u16 16)⟩,(R u92 (R (zl 27 1 [26,31,19,11,59] (by decide)) u91 91) 92),bk113.2.1.1.2.2.1,(zb 37 0 (by decide))⟩,⟨⟨(R u92 Xmt 92),Xoo,(R u92 Xmt 92),(R u92 Xmt 92)⟩,(R u107 (R u100 (zu 34 1 [35,42,50] (by decide)) 100) 107),Xvk,Xuy⟩,⟨⟨XcB,(zp false [5,6,53] [] 0 0 (by decide)),XcB,XcB⟩,(R u100 Xgl 100),bk107.2.2.2.2.1.2,(zp true [11,21,28] [] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XcW,(zp true [11,28,61] [] 0 0 (by decide)),XcW,XcW⟩,⟨Xmu,(R (R XoW u64 64) u128 128),Xmu,Xmu⟩,XhF,bk109.2.2.2.1.2.2⟩,⟨⟨Xdp,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u27 27) u91 91),Xdp,Xdp⟩,⟨Xmv,(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xmv,Xmv⟩,(R XgB u128 128),Xvq⟩,⟨⟨XdZ,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u27 27) u91 91),XdZ,XdZ⟩,(R u90 (zu 29 1 [31,25,21] (by decide)) 90),XwB,Xtz⟩,⟨⟨(R Xcg u16 16),(zp false [17,51] [40] 1 0 (by decide)),(R Xcg u16 16),(R Xcg u16 16)⟩,XgW,(R (zl 55 0 [54,51,63,39,23] (by decide)) u64 64),(R (R XwS u23 23) u87 87)⟩⟩,⟨⟨⟨XdF,XsO,XdF,XdF⟩,⟨(R (R XcF u81 81) u87 87),(R (R (R Xpf u16 16) u64 64) u128 128),(R (R XcF u81 81) u87 87),(R (R XcF u81 81) u87 87)⟩,(R u107 XeX 107),(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R (R XbC u78 78) u102 102),(R (R Xwz u23 23) u87 87),(R (R XbC u78 78) u102 102),(R (R XbC u78 78) u102 102)⟩,⟨XbY,(R Xru u30 30),XbY,XbY⟩,(R u113 (R (R XwJ u81 81) u97 97) 113),XvA⟩,⟨⟨(R XbD u26 26),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u27 27) u91 91),(R XbD u26 26),(R XbD u26 26)⟩,(R (R (zl 30 1 [31,28,26,22,14] (by decide)) u87 87) u91 91),(R u38 (zu 53 0 [52,61,37] (by decide)) 38),XsK⟩,⟨⟨Xde,(R (R XwC u64 64) u128 128),Xde,Xde⟩,XhV,(R XoP u128 128),XoS⟩⟩,⟨⟨⟨Xmw,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u27 27) u91 91),Xmw,Xmw⟩,⟨Xcs,(R (R (R Xxi u16 16) u64 64) u128 128),Xcs,Xcs⟩,Xhy,(R Xum u128 128)⟩,⟨⟨Xeg,(R (R XuH u23 23) u87 87),Xeg,Xeg⟩,(R u92 (R u90 XhK 90) 92),bk113.1.2.2.1.2.2,(zb 28 1 (by decide))⟩,⟨⟨Xbj,Xqa,Xbj,Xbj⟩,(zu 31 1 [30,23,15] (by decide)),(R Xtm u102 102),Xvl⟩,⟨⟨(R u90 Xmx 90),Xri,(R u90 Xmx 90),(R u90 Xmx 90)⟩,(R u38 XhY 38),(zu 57 1 [59,61,49] (by decide)),Xss⟩⟩,⟨⟨⟨(R u100 Xmy 100),XpT,(R u100 Xmy 100),(R u100 Xmy 100)⟩,⟨Xal,(R (R (R Xtw u16 16) u64 64) u128 128),Xal,Xal⟩,Xhj,XqT⟩,⟨⟨XdV,(R (R XqM u23 23) u87 87),XdV,XdV⟩,(R Xgj u30 30),(zl 50 1 [51,54,58,34,18] (by decide)),Xpb⟩,⟨⟨Xca,(zp false [3,23] [40] 1 0 (by decide)),Xca,Xca⟩,(R u100 XfY 100),(R Xpd u87 87),(zp true [7,14,28] [] 0 0 (by decide))⟩,⟨⟨XbI,(R (R XoO u64 64) u128 128),XbI,XbI⟩,(R u45 bk43.1.2.1.2.1.1 45),(R (zl 58 1 [59,56,62,50,26] (by decide)) u91 91),(R (R XwL u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Xbv 65) u81 81) u97 97),(zp true [11,31,47] [] 0 0 (by decide)),(R (R (R u65 Xbv 65) u81 81) u97 97),(R (R (R u65 Xbv 65) u81 81) u97 97)⟩,⟨Xmz,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),Xmz,Xmz⟩,Xhb,bk109.2.2.2.2.2.2⟩,⟨⟨(R u38 XmA 38),(zp true [19,31,38] [] 0 0 (by decide)),(R u38 XmA 38),(R u38 XmA 38)⟩,⟨XmB,(R (R XnD u64 64) u128 128),XmB,XmB⟩,(R XgK u128 128),Xwc⟩,⟨⟨XmC,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u27 27) u91 91),XmC,XmC⟩,(R Xgn u78 78),bk49.2.2.1.2.1,Xui⟩,⟨⟨XeM,(zp false [18,51] [46] 0 1 (by decide)),XeM,XeM⟩,(R u38 Xid 38),Xwh,(R (R XuZ u23 23) u87 87)⟩⟩,⟨⟨⟨XcP,XpJ,XcP,XcP⟩,⟨(R (R Xbq u81 81) u87 87),(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),(R (R Xbq u81 81) u87 87),(R (R Xbq u81 81) u87 87)⟩,Xfj,(R XuP u128 128)⟩,⟨⟨(R XbU u23 23),(zp true [21,28,62] [] 0 0 (by decide)),(R XbU u23 23),(R XbU u23 23)⟩,⟨(R (R XaV u17 17) u26 26),(R (R Xvg u64 64) u128 128),(R (R XaV u17 17) u26 26),(R (R XaV u17 17) u26 26)⟩,bk49.1.2.1.2.1,XtG⟩,⟨⟨(R u90 XmD 90),XoZ,(R u90 XmD 90),(R u90 XmD 90)⟩,(R (R (zl 30 1 [31,26,22,14,62] (by decide)) u87 87) u91 91),(R u38 XoN 38),XgU⟩,⟨⟨XmE,(R XuC u30 30),XmE,XmE⟩,XgC,XtJ,(zp true [7,31,59] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XbE,(R (R (zp true [14,26,59] [] 0 0 (by decide)) u27 27) u91 91),XbE,XbE⟩,⟨XcL,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),XcL,XcL⟩,bk109.1.2.2.2.2.1,(zb 0 3 (by decide))⟩,⟨⟨Xev,(R (R Xvp u23 23) u87 87),Xev,Xev⟩,(R u90 Xgt 90),Xom,XfE⟩,⟨⟨(R XmF u16 16),Xoe,(R XmF u16 16),(R XmF u16 16)⟩,(R u92 (zu 31 1 [27,23,15] (by decide)) 92),(zu 54 0 [50,62,38] (by decide)),XvX⟩,⟨⟨(R (R XdA u17 17) u23 23),(R (R XrS u64 64) u128 128),(R (R XdA u17 17) u23 23),(R (R XdA u17 17) u23 23)⟩,(R u100 XgE 100),(R u90 (zu 57 1 [59,41,25] (by decide)) 90),Xvr⟩⟩,⟨⟨⟨Xac,(zp true [14,55,61] [] 0 0 (by decide)),Xac,Xac⟩,⟨XaB,XpU,XaB,XaB⟩,(R u45 Xih 45),XtX⟩,⟨⟨Xel,(R (R Xws u23 23) u87 87),Xel,Xel⟩,Xif,Xtp,Xsm⟩,⟨⟨Xbn,(R (R XvM u64 64) u128 128),Xbn,Xbn⟩,(R u100 Xhh 100),XpI,(R (R XpW u23 23) u87 87)⟩,⟨⟨Xcb,(R Xwo u16 16),Xcb,Xcb⟩,(R u109 Xgb 109),(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28),(R (R XvB u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨XbO,XqP,XbO,XbO⟩,⟨(R u92 XmG 92),(R (R Xqt u64 64) u128 128),(R u92 XmG 92),(R u92 XmG 92)⟩,Xie,bk109.2.2.1.2.1⟩,⟨⟨(R u38 (R u14 XdY 14) 38),(zp true [19,38,55] [] 0 0 (by decide)),(R u38 (R u14 XdY 14) 38),(R u38 (R u14 XdY 14) 38)⟩,⟨XmH,XqL,XmH,XmH⟩,XfV,XwK⟩,⟨⟨XmI,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u27 27) u91 91),XmI,XmI⟩,Xgy,bk113.2.2.1.1.1,Xog⟩,⟨⟨XcO,Xvj,XcO,XcO⟩,(R u38 Xii 38),XwP,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨Xeq,(R (R Xnn u23 23) u87 87),Xeq,Xeq⟩,⟨XbK,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),XbK,XbK⟩,(R u107 (R u100 (zu 43 1 [42,41,35] (by decide)) 100) 107),(R Xvx u64 64)⟩,⟨⟨Xdy,(R (R (R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),Xdy,Xdy⟩,⟨(R u92 (R u90 XdO 90) 92),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),(R u92 (R u90 XdO 90) 92),(R u92 (R u90 XdO 90) 92)⟩,bk49.1.2.2.2.2.1,XwU⟩,⟨⟨Xdh,(zp true [28,55,61] [] 0 0 (by decide)),Xdh,Xdh⟩,(R (R (R XhU u16 16) u30 30) u64 64),XwV,(zb 59 3 (by decide))⟩,⟨⟨(R Xck u78 78),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R Xck u78 78),(R Xck u78 78)⟩,XgL,Xut,XqU⟩⟩,⟨⟨⟨(R Xdj u36 36),Xph,(R Xdj u36 36),(R Xdj u36 36)⟩,⟨XaO,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),XaO,XaO⟩,bk109.2.1.1.2.2.2,XfC⟩,⟨⟨XeI,(R (R XrM u23 23) u87 87),XeI,XeI⟩,(R u92 (R u90 (zu 27 1 [25,19,11] (by decide)) 90) 92),bk113.2.1.2.1.2.2,XpB⟩,⟨⟨(R u92 XmJ 92),Xrr,(R u92 XmJ 92),(R u92 XmJ 92)⟩,(R u100 XeZ 100),Xxc,(R (R Xwy u23 23) u87 87)⟩,⟨⟨(R (R XmK u81 81) u91 91),(R (R XsC u64 64) u128 128),(R (R XmK u81 81) u91 91),(R (R XmK u81 81) u91 91)⟩,XfZ,XrA,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨XmL,(R (R Xrk u23 23) u87 87),XmL,XmL⟩,⟨XaR,(R Xta u30 30),XaR,XaR⟩,(R u109 Xir 109),XuA⟩,⟨⟨Xey,(R (R Xqn u23 23) u87 87),Xey,Xey⟩,Xip,(zu 51 1 [50,55,19] (by decide)),Xsu⟩,⟨⟨Xaf,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Xaf,Xaf⟩,(R u100 Xhq 100),Xnu,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u27 27) u91 91)⟩,⟨⟨XmM,Xus,XmM,XmM⟩,(R Xgp u46 46),(R u92 (zu 59 1 [51,43,27] (by decide)) 92),(R (R (zp true [11,26,38] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 XdS 1) u17 17) u33 33),Xrq,(R (R (R u1 XdS 1) u17 17) u33 33),(R (R (R u1 XdS 1) u17 17) u33 33)⟩,⟨(R u92 XmN 92),Xoq,(R u92 XmN 92),(R u92 XmN 92)⟩,Xij,bk45.2.2.2.1.1⟩,⟨⟨Xek,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u27 27) u91 91),Xek,Xek⟩,⟨(R XcA u23 23),(R (R Xwi u64 64) u128 128),(R XcA u23 23),(R XcA u23 23)⟩,(R (R (R Xft u16 16) u46 46) u64 64),XnV⟩,⟨⟨Xai,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u27 27) u91 91),Xai,Xai⟩,(R u90 Xga 90),(R u100 (zu 51 1 [49,59,35] (by decide)) 100),Xvt⟩,⟨⟨(R (R (R u14 XmO 14) u30 30) u46 46),(zp false [17,18] [46] 0 1 (by decide)),(R (R (R u14 XmO 14) u30 30) u46 46),(R (R (R u14 XmO 14) u30 30) u46 46)⟩,(zs 36 (by decide)),XqC,(R (R XtE u23 23) u87 87)⟩⟩,⟨⟨⟨XeA,Xsh,XeA,XeA⟩,⟨(R (R XdC u17 17) u23 23),(zp false [6,30,57] [] 0 0 (by decide)),(R (R XdC u17 17) u23 23),(R (R XdC u17 17) u23 23)⟩,XgM,(R (R (R Xpi u30 30) u46 46) u64 64)⟩,⟨⟨(R XdH u102 102),(R (R Xqm u23 23) u87 87),(R XdH u102 102),(R XdH u102 102)⟩,⟨(R XcS u87 87),(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),(R XcS u87 87),(R XcS u87 87)⟩,bk113.1.1.2.1.2.2,Xoc⟩,⟨⟨(R u14 Xcy 14),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u27 27) u91 91),(R u14 Xcy 14),(R u14 Xcy 14)⟩,(zu 30 1 [31,28,62] (by decide)),bk113.2.1.2.2.2.1,XuY⟩,⟨⟨XmP,(R (R (R XvV u30 30) u64 64) u128 128),XmP,XmP⟩,(R (R u38 Xfh 38) u46 46),(R Xoh u128 128),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨Xbg,(R (R Xoy u23 23) u87 87),Xbg,Xbg⟩,⟨Xdo,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Xdo,Xdo⟩,bk107.2.1.2.2.1.2,(R Xwj u128 128)⟩,⟨⟨(R Xaq u87 87),(R (R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),(R Xaq u87 87),(R Xaq u87 87)⟩,⟨(R u90 XmQ 90),(R (R (R Xsl u30 30) u64 64) u128 128),(R u90 XmQ 90),(R u90 XmQ 90)⟩,bk113.1.2.1.2.2.1,XqO⟩,⟨⟨XmR,Xug,XmR,XmR⟩,(zu 31 1 [30,29,15] (by decide)),(zl 53 1 [52,55,49,61,21] (by decide)),XnQ⟩,⟨⟨(R (R XbW u17 17) u26 26),XqB,(R (R XbW u17 17) u26 26),(R (R XbW u17 17) u26 26)⟩,(R u38 XgP 38),(R u90 (zu 57 1 [56,59,25] (by decide)) 90),(zp true [11,14,21] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R u100 XmS 100),(zp true [14,31,41] [] 0 0 (by decide)),(R u100 XmS 100),(R u100 XmS 100)⟩,⟨Xcw,(R (R (R Xrb u16 16) u64 64) u128 128),Xcw,Xcw⟩,Xfz,(zb 4 0 (by decide))⟩,⟨⟨Xae,(R (R XnG u23 23) u87 87),Xae,Xae⟩,XgR,bk113.2.1.1.1.2.2,XqW⟩,⟨⟨(R u92 XmT 92),(zp true [59,61,62] [] 0 0 (by decide)),(R u92 XmT 92),(R u92 XmT 92)⟩,(R u107 (R u100 (zu 34 1 [35,42,2] (by decide)) 100) 107),Xov,(zp true [7,11,59] [] 0 0 (by decide))⟩,⟨⟨XdN,(zp false [5,6,57] [] 0 0 (by decide)),XdN,XdN⟩,Xhi,bk107.2.2.2.1.2.2,XrO⟩⟩⟩,⟨⟨⟨⟨Xcc,XrZ,Xcc,Xcc⟩,⟨XmU,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),XmU,XmU⟩,Xiu,bk109.2.2.2.1.2.1⟩,⟨⟨Xex,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u27 27) u91 91),Xex,Xex⟩,⟨XmV,(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),XmV,XmV⟩,Xhw,XoD⟩,⟨⟨Xay,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u27 27) u91 91),Xay,Xay⟩,(R u90 (zu 29 1 [31,25,61] (by decide)) 90),bk49.2.2.1.1.2.2,Xwf⟩,⟨⟨(R Xdr u16 16),(zp false [17,51] [46] 0 1 (by decide)),(R Xdr u16 16),(R Xdr u16 16)⟩,(R (R Xfr u97 97) u102 102),(R (zl 55 0 [53,51,63,39,23] (by decide)) u64 64),(R (R XnF u23 23) u87 87)⟩⟩,⟨⟨⟨XeN,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u27 27) u91 91),XeN,XeN⟩,⟨(R (R XdR u81 81) u87 87),(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),(R (R XdR u81 81) u87 87),(R (R XdR u81 81) u87 87)⟩,XfU,(R Xnx u128 128)⟩,⟨⟨XcR,(R (R (zp true [21,26,28] [] 0 0 (by decide)) u27 27) u91 91),XcR,XcR⟩,⟨(R (R (R Xdk u17 17) u26 26) u27 27),(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),(R (R (R Xdk u17 17) u26 26) u27 27),(R (R (R Xdk u17 17) u26 26) u27 27)⟩,(zs 49 (by decide)),(zb 18 4 (by decide))⟩,⟨⟨(R u90 XmW 90),(zp true [28,31,38] [] 0 0 (by decide)),(R u90 XmW 90),(R u90 XmW 90)⟩,(R (R (zl 30 1 [31,28,26,22,62] (by decide)) u87 87) u91 91),(R u38 Xof 38),Xvd⟩,⟨⟨XmX,(R (R (zp false [53,63] [46] 0 1 (by decide)) u64 64) u128 128),XmX,XmX⟩,Xfv,bk49.2.2.2.1.1,Xwr⟩⟩,⟨⟨⟨XdJ,(R (R (zp true [14,26,38] [] 0 0 (by decide)) u27 27) u91 91),XdJ,XdJ⟩,⟨XeK,(R (R Xno u16 16) u30 30),XeK,XeK⟩,Xin,XwR⟩,⟨⟨XaG,(R (R XnU u23 23) u87 87),XaG,XaG⟩,(R u92 (R u90 Xfk 90) 92),bk113.2.1.1.1.1,(zb 30 1 (by decide))⟩,⟨⟨XdM,(zp true [31,41,59] [] 0 0 (by decide)),XdM,XdM⟩,(R u92 (zu 31 1 [29,27,23] (by decide)) 92),(R XvN u102 102),Xow⟩,⟨⟨(R u90 XaT 90),(R (R XtA u64 64) u128 128),(R u90 XaT 90),(R u90 XaT 90)⟩,(R u38 Xfy 38),(zu 57 1 [59,61,41] (by decide)),XuJ⟩⟩,⟨⟨⟨(R u100 XmY 100),(zp true [14,31,62] [] 0 0 (by decide)),(R u100 XmY 100),(R u100 XmY 100)⟩,⟨XbB,(R (R (R XrJ u16 16) u64 64) u128 128),XbB,XbB⟩,Xib,Xto⟩,⟨⟨Xav,(R (R XvJ u23 23) u87 87),Xav,Xav⟩,(R Xhg u30 30),Xqo,XrE⟩,⟨⟨(R u45 (R u14 XmZ 14) 45),(zp false [3,23] [46] 0 1 (by decide)),(R u45 (R u14 XmZ 14) 45),(R u45 (R u14 XmZ 14) 45)⟩,(R u100 XgS 100),(R XrG u87 87),Xuc⟩,⟨⟨XcV,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),XcV,XcV⟩,(R u45 bk43.1.2.1.2.1.2 45),(zs 59 (by decide)),(R (R Xod u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨XcK,XsI,XcK,XcK⟩,⟨(R u92 Xna 92),(R (R (R Xwx u30 30) u64 64) u128 128),(R u92 Xna 92),(R u92 Xna 92)⟩,XhW,bk109.2.2.2.2.2.1⟩,⟨⟨(R u14 Xah 14),Xtj,(R u14 Xah 14),(R u14 Xah 14)⟩,⟨XeQ,(R Xqf u30 30),XeQ,XeQ⟩,XhG,Xpk⟩,⟨⟨Xnb,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u27 27) u91 91),Xnb,Xnb⟩,Xhk,bk113.2.2.1.2.1,Xqb⟩,⟨⟨Xaj,(R (R (zp false [18,63] [46] 0 1 (by decide)) u64 64) u128 128),Xaj,Xaj⟩,(R u38 XfF 38),Xpo,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨Xeb,(zp true [14,19,61] [] 0 0 (by decide)),Xeb,Xeb⟩,⟨XcH,(R (R (R XtZ u30 30) u64 64) u128 128),XcH,XcH⟩,Xgf,Xoa⟩,⟨⟨(R Xdg u23 23),(zp true [21,59,62] [] 0 0 (by decide)),(R Xdg u23 23),(R Xdg u23 23)⟩,⟨(R u90 Xbl 90),(R (R XvQ u64 64) u128 128),(R u90 Xbl 90),(R u90 Xbl 90)⟩,bk49.1.2.2.2.1,Xwm⟩,⟨⟨(R u90 Xnc 90),(zp true [28,31,61] [] 0 0 (by decide)),(R u90 Xnc 90),(R u90 Xnc 90)⟩,(zs 31 (by decide)),Xps,XoV⟩,⟨⟨(R Xep u78 78),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Xep u78 78),(R Xep u78 78)⟩,Xhx,Xwp,(zp true [7,31,61] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XbX,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u27 27) u91 91),XbX,XbX⟩,⟨XdX,(R (R (R Xqv u16 16) u64 64) u128 128),XdX,XdX⟩,XgQ,Xoj⟩,⟨⟨XaW,(R (R XoB u23 23) u87 87),XaW,XaW⟩,(R u92 (R u90 (zu 27 1 [25,31,19] (by decide)) 90) 92),bk49.2.1.2.1.2.1,Xry⟩,⟨⟨(R (R XcU u16 16) u28 28),Xte,(R (R XcU u16 16) u28 28),(R (R XcU u16 16) u28 28)⟩,(R (zl 31 1 [30,29,23,15,63] (by decide)) u128 128),(R XpD u23 23),Xpe⟩,⟨⟨(R (R (R Xnd u81 81) u87 87) u91 91),(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),(R (R (R Xnd u81 81) u87 87) u91 91),(R (R (R Xnd u81 81) u87 87) u91 91)⟩,(R u100 Xhz 100),XqS,(zp true [11,14,59] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xbr,XsZ,Xbr,Xbr⟩,⟨XbT,XuO,XbT,XbT⟩,(R u45 XfO 45),(zb 7 5 (by decide))⟩,⟨⟨XaL,(R (R Xpz u23 23) u87 87),XaL,XaL⟩,XfL,(R XvT u36 36),XuB⟩,⟨⟨XcE,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u128 128),XcE,XcE⟩,(R u100 Xia 100),Xsn,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u27 27) u91 91)⟩,⟨⟨Xne,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Xne,Xne⟩,XgX,(R (R Xpg u28 28) u64 64),(R (R XoL u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Xdb,(zp true [11,38,59] [] 0 0 (by decide)),Xdb,Xdb⟩,⟨Xnf,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Xnf,Xnf⟩,XfJ,Xrc⟩,⟨⟨Xdt,Xpv,Xdt,Xdt⟩,⟨Xng,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Xng,Xng⟩,(R u49 (R (R XgO u17 17) u33 33) 49),XnA⟩,⟨⟨Xcj,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u27 27) u91 91),Xcj,Xcj⟩,Xht,bk113.2.2.2.1.1,XqK⟩,⟨⟨Xea,(R (R (zp false [24,63] [46] 0 1 (by decide)) u64 64) u128 128),Xea,Xea⟩,(R u38 XfP 38),XnC,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩,⟨⟨⟨XaQ,(R (R XpL u23 23) u87 87),XaQ,XaQ⟩,⟨XcX,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),XcX,XcX⟩,bk107.2.1.2.2.1.1,(R XoI u64 64)⟩,⟨⟨Xnh,(R (R (R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u27 27) u87 87) u91 91),Xnh,Xnh⟩,⟨(R u92 (R u90 XeT 90) 92),(R (R (R XtW u30 30) u64 64) u128 128),(R u92 (R u90 XeT 90) 92),(R u92 (R u90 XeT 90) 92)⟩,bk49.1.2.1.1.2.2,XnI⟩,⟨⟨XaS,Xns,XaS,XaS⟩,(R (R (R Xfu u16 16) u28 28) u64 64),XnK,Xww⟩,⟨⟨Xni,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Xni,Xni⟩,XhH,XwX,(zp true [7,59,61] [] 0 0 (by decide))⟩⟩,⟨⟨⟨(R Xet u36 36),(zp true [14,28,59] [] 0 0 (by decide)),(R Xet u36 36),(R Xet u36 36)⟩,⟨Xci,(R (R XsT u16 16) u30 30),Xci,Xci⟩,bk109.2.1.1.1.2,Xrv⟩,⟨⟨Xbm,(R (R Xud u23 23) u87 87),Xbm,Xbm⟩,(R u92 (R u90 (zu 27 1 [25,19,59] (by decide)) 90) 92),bk113.2.1.2.2.1,Xsg⟩,⟨⟨(R u92 Xnj 92),XtH,(R u92 Xnj 92),(R u92 Xnj 92)⟩,(zu 33 1 [41,49,1] (by decide)),XnP,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u27 27) u91 91)⟩,⟨⟨(R (R (R Xnk u81 81) u87 87) u91 91),(R (R XuV u64 64) u128 128),(R (R (R Xnk u81 81) u87 87) u91 91),(R (R (R Xnk u81 81) u87 87) u91 91)⟩,XgT,XtU,(zp true [11,19,41] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xnl,(R (R XrU u23 23) u87 87),Xnl,Xnl⟩,⟨Xcm,Xvw,Xcm,Xcm⟩,(R u109 Xff 109),Xnr⟩,⟨⟨Xbb,(R (R XsN u23 23) u87 87),Xbb,Xbb⟩,Xfd,(R u100 (zu 51 1 [50,59,35] (by decide)) 100),XuL⟩,⟨⟨Xbu,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Xbu,Xbu⟩,(R u100 Xig 100),XpS,(zp true [7,21,55] [] 0 0 (by decide))⟩,⟨⟨(R u92 Xnm 92),(R XwW u30 30),(R u92 Xnm 92),(R u92 Xnm 92)⟩,(R Xhm u46 46),(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u27 27) u91 91)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p19883 ok19883)
