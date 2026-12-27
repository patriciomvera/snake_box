import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s32577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816755) (lf 17181212708) (lf 57349)) (node (lf 127005875314855) (lf 1335420) (lf 127005875314855) (lf 127005875314855)) (node (lf 11732696719620588355630) (lf 8855301938875533361192) (lf 11732696719620588355630) (lf 11732696719620588355630)) (node (lf 2056347) (lf 950373883201585212) (lf 2056347) (lf 2056347))) (node (node (lf 110511187370119) (lf 3473695) (lf 6936723459416915230756) (lf 110511187370119)) (node (lf 1053944578930204834) (lf 7527028265980833103888) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035271) (lf 954876376337989678) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1153011673687425032) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398543) (lf 3424597) (lf 6789194546121779052586) (lf 44533509398543)) (node (lf 35737416622121) (lf 819738698689396760) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 7084387493895012302902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792478797) (lf 765702099425329164) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 119307280490633) (lf 900827138058944536) (lf 1153049060572987452) (lf 119307280490633)) (node (lf 35737953443865) (lf 112160789856286) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406084) (lf 9371900865823608832078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 17181032462) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335435) (lf 14093884496544902529118) (lf 114360618450986) (lf 1335435)) (node (lf 57728185999399) (lf 1080971125435793466) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620096901296) (lf 131952938975276) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 778319) (lf 747672307484426248) (lf 778319) (lf 778319))) (node (node (lf 7379454317793767399556) (lf 3244331) (lf 7674638258362913259556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 112159850332176) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 116560447045686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256136) (lf 3539297) (lf 8560226092389193351210) (lf 936845489248256136)) (node (lf 91882494649641645491191848) (lf 6863008534118911098904) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192781) (lf 8265006138411358617658) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218401956012) (lf 828755793682972684) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12550660251) (lf 1080971123556745246) (lf 1153055660595642472) (lf 12550660251)) (node (lf 4094124083) (lf 7527109338470707314718) (lf 4094124083) (lf 4094124083)) (node (lf 1777815) (lf 1044957718224109576) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 6936768483318561112078) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074084997) (lf 17248821441) (lf 129754318340146) (lf 11074084997)) (node (lf 101716705222823) (lf 927853686511222860) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907571875973) (lf 12214255662) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942040) (lf 6567680476157833232392) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9887652990688889487364) (lf 3277119) (lf 1153029267752779812) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 864770301614358544) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 113262583201856) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960214593576) (lf 8560226073697495678984) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10268876947) (lf 3482023) (lf 7674692308155511570480) (lf 10268876947)) (node (lf 63225610002451) (lf 9371846792941266337816) (lf 63225610002451) (lf 63225610002451)) (node (lf 132505178595473) (lf 8855355995265201438784) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773485263) (lf 140749836845068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 122056462254222) (lf 107213927448620) (lf 122056462254222) (lf 122056462254222)) (node (lf 1548349) (lf 927828392979054622) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 140751649488910) (lf 5973286937) (lf 5973286937)) (node (lf 2089207) (lf 1153029266276384782) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 17181474884) (lf 13355835527)) (node (lf 8560118009301034123428) (lf 5829855753602429288464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893165191) (lf 918836583665713198) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431687) (lf 3375433) (lf 6936804525309719674918) (lf 113809185431687)) (node (lf 61026184060967) (lf 86871619387416) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 13691224140) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855486620552901755048) (lf 1062927584632881164) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546503) (lf 3473791) (lf 1153052358302613552) (lf 10671546503)) (node (lf 101717107957911) (lf 9371702681051725103134) (lf 101717107957911) (lf 101717107957911)) (node (lf 696403) (lf 1144019866925105216) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 1071984262045827084) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10773348923200854310916) (lf 139651063988270) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362526767) (lf 109962437656616) (lf 4362526767) (lf 4362526767)) (node (lf 1007699) (lf 140751649669156) (lf 1007699) (lf 1007699)) (node (lf 16443580601) (lf 130851816718356) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 155659) (lf 16846250171) (lf 103365233573926) (lf 155659)) (node (lf 1035920284480454790) (lf 878304194132918326) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362543153) (lf 8265069178910537269288) (lf 4362543153) (lf 4362543153)) (node (lf 6510321741) (lf 140751649931332) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499205) (lf 3227941) (lf 1153012775078117412) (lf 110510650499205)) (node (lf 1417261) (lf 7527046280379342618640) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1080980466318344238) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 6936723444023752441864) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398537) (lf 3473751) (lf 1153018273038991402) (lf 44533509398537)) (node (lf 62126769446959) (lf 83571205586968) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 8265006136212335362102) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792233005) (lf 882795691481792524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667668) (lf 878294296917508126) (lf 1153035866970128452) (lf 972878684850667668)) (node (lf 106115288719529) (lf 131951999451166) (lf 106115288719529) (lf 106115288719529)) (node (lf 729159) (lf 1080977168588996686) (lf 729159) (lf 729159)) (node (lf 141303419347153) (lf 7674584203072756809742) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 7158066364012550996100) (lf 1153061709118619870) (lf 17181261866) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 918841539252813888) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 7527172396562072010796) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 882780298318807048) (lf 1827023) (lf 1827023))) (node (node (lf 2885787659) (lf 3178801) (lf 8707664933691781955620) (lf 2885787659)) (node (lf 59926672416781) (lf 9664692240) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 139650191573046) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 1153019370268934152) (lf 16040911047) (lf 16040911047))) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 8781713122063677227050) (lf 82814444134824463330082835)) (node (lf 106114751766673) (lf 7084387477402337886232) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 900822188377571386) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574827) (lf 1062942977795899404) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14832607381) (lf 107213658374184) (lf 14832607381) (lf 14832607381)) (node (lf 3959840811) (lf 9371783745845017919518) (lf 3959840811) (lf 3959840811)) (node (lf 2023647) (lf 122606955347980) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 8707655914397899292686) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 127555697705016) (lf 13221798021)) (node (lf 128104447402121) (lf 1144026468625399884) (lf 128104447402121) (lf 128104447402121)) (node (lf 7822338331541218279556) (lf 13690830894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 7674485120582419595272) (lf 876645) (lf 876645))) (node (node (lf 9887797121270329483268) (lf 3440961) (lf 1153035864822644772) (lf 9887797121270329483268)) (node (lf 846773498580123812) (lf 8855337954478412857360) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827939109294114947140) (lf 12885917760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257833) (lf 8781713103371979554824) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108257235077) (lf 3449251) (lf 7674728336952530599984) (lf 117108257235077)) (node (lf 133603213631667) (lf 927825094444171288) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353741) (lf 8265069192104676802624) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796814) (lf 1062952873400696844) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 319523) (lf 548910) (lf 319523) (lf 319523)) (node (lf 68723839311917) (lf 1080950780309930014) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564368537) (lf 14966718512) (lf 14564368537) (lf 14564368537)) (node (lf 16577880247) (lf 1153035863346249742) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1122313) (lf 3375377) (lf 134154378182736) (lf 1122313)) (node (lf 8560118009301034107016) (lf 7084234350616960499728) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 102262903357486) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 130851011411976) (lf 1990819) (lf 1990819))) (node (node (lf 711647915559436422) (lf 3375437) (lf 1153022670817132582) (lf 711647915559436422)) (node (lf 3154468903) (lf 7379409281792660979736) (lf 3154468903) (lf 3154468903)) (node (lf 100949364644900102929465414) (lf 13825441870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 11140382732) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 10939924496) (lf 1153029269094957112) (lf 1253401)) (node (lf 100617327796375) (lf 7600833264370896437278) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 8265069196502723313736) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 140753461166092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 774711505958748292) (lf 13087752250) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8523358255) (lf 123156577386536) (lf 8523358255) (lf 8523358255)) (node (lf 1827037) (lf 140752455024682) (lf 1827037) (lf 1827037)) (node (lf 17248755897) (lf 1153018271562596372) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 1204357) (lf 68727329235005) (lf 129753513033766) (lf 1204357)) (node (lf 26940786663461) (lf 1008913531129298998) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 1144006672785571880) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389369933) (lf 140753059340392) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187435657) (lf 3162407) (lf 6936741473815424745508) (lf 110511187435657)) (node (lf 59926672416811) (lf 837748699420803088) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 1144037459110920238) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 6494019600652427411464) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015049) (lf 3490139) (lf 6936804527508742930474) (lf 97316511015049)) (node (lf 35737416605713) (lf 105563317338136) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434569) (lf 918834387863830582) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 1071946878649925644) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269787) (lf 13087522846) (lf 1153052359644790852) (lf 1269787)) (node (lf 12416639145) (lf 7084369466302363254814) (lf 12416639145) (lf 12416639145)) (node (lf 974919) (lf 1144030862041382996) (lf 974919) (lf 974919)) (node (lf 141303419314353) (lf 1153011674090078222) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4630585349) (lf 17249067249) (lf 114361021104176) (lf 4630585349)) (node (lf 31339370061833) (lf 105564056027200) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734412128261) (lf 9371846803936382615596) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517712) (lf 1071931485486940168) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3211577) (lf 8707691955289546227748) (lf 13624270987)) (node (lf 59927477723149) (lf 7527091316375616405520) (lf 59927477723149) (lf 59927477723149)) (node (lf 13758980235) (lf 113262180548666) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1153022668803866632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3342697) (lf 7674647272159237783600) (lf 12013723795)) (node (lf 132504104607913) (lf 7379562404179991855128) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573325) (lf 1008908579434659898) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856700463) (lf 882802288551657484) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14765490330) (lf 900827139132686376) (lf 14765490330) (lf 14765490330)) (node (lf 138001394393259) (lf 7822284265248361283614) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023575) (lf 122608163454988) (lf 2023575) (lf 2023575)) (node (lf 68727329300565) (lf 7231970431693979353102) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 107764756545596) (lf 2617319431)) (node (lf 101716168319113) (lf 1080987068958376032) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 16107044910) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 9002650693891923230728) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3547567) (lf 1153052357497307172) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 8855355968876922372112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 123158724870216) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388457) (lf 9529573388) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2080579607) (lf 3391869) (lf 8560226095687728234544) (lf 2080579607)) (node (lf 1089973376418857106) (lf 1143997876692549656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085524113) (lf 8265096213702441074752) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974385) (lf 1098986069003108364) (lf 1974385) (lf 1974385))) (node (node (lf 1368227) (lf 105564055535662) (lf 1368227) (lf 1368227)) (node (lf 12953559227) (lf 819747494782418984) (lf 12953559227) (lf 12953559227)) (node (lf 1777865) (lf 2097363) (lf 1777865) (lf 1777865)) (node (lf 17249001717) (lf 8781713106670514438158) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 40134926016521) (lf 3358995) (lf 17181769832) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 711647909048991760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877828) (lf 954868679756480558) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 6272631650169745866760) (lf 7315726437) (lf 7315726437))) (node (node (lf 927828394321764486) (lf 3359055) (lf 1153029267886997542) (lf 927828394321764486)) (node (lf 7449468971) (lf 8855148807692109463576) (lf 7449468971) (lf 7449468971)) (node (lf 114912858300559) (lf 14228095060) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 12616957964) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573011789929414664) (lf 878307490117713936) (lf 1153051259327840312) (lf 10330573011789929414664)) (node (lf 1107986675685277846) (lf 864777994169073694) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 64327135043605) (lf 1144024264971616328) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 91268994875406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1026915284114751620) (lf 13087801408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523309111) (lf 6863008542915004121128) (lf 8523309111) (lf 8523309111)) (node (lf 1810587) (lf 1004417077924724784) (lf 1810587) (lf 1810587)) (node (lf 1108019664322756792) (lf 97867541135396) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 1204359) (lf 14020088513050138345532) (lf 97867943788586) (lf 1204359)) (node (lf 31339370061863) (lf 878307492936286266) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620096901296) (lf 105564659515436) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14832804045) (lf 140753462091886) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379382255801213173892) (lf 3309863) (lf 1153014974101405732) (lf 7379382255801213173892)) (node (lf 33538124898317) (lf 100065222246416) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906121) (lf 105565330604086) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 1153014972222357512) (lf 1892455) (lf 1892455))) (node (node (lf 96766755192968) (lf 3440993) (lf 8781496949281563050026) (lf 96766755192968)) (node (lf 62126769446953) (lf 123155503644696) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434513) (lf 7379562422871689527354) (lf 62127843434513) (lf 62127843434513)) (node (lf 130307497500845) (lf 1044926379994693644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269899) (lf 878307491057238046) (lf 1153052360450097232) (lf 1269899)) (node (lf 12953526425) (lf 7822239229252087496734) (lf 12953526425) (lf 12953526425)) (node (lf 1777875) (lf 1004392885984198664) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014896) (lf 6936741461720796839950) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2483200005) (lf 141304358904001) (lf 134152230699056) (lf 2483200005)) (node (lf 97318121824421) (lf 927851487487967304) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 9371900847131911159852) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 6051171642093026263048) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42332338626571) (lf 3244349) (lf 1153024869706203172) (lf 42332338626571)) (node (lf 130304007577771) (lf 9371783738148436525072) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 12483264570) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040680) (lf 1153024867827154952) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 46730922074131) (lf 3375473) (lf 8560118009296671146032) (lf 46730922074131)) (node (lf 1080961228892078224) (lf 8265006119719660945432) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595529) (lf 8855337980866691924032) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 1071953475719790604) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080595991) (lf 13087637548) (lf 2080595991) (lf 2080595991)) (node (lf 1126003273486450842) (lf 9371810767442782191646) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973385289) (lf 17181696012) (lf 5973385289) (lf 5973385289)) (node (lf 134706416615636) (lf 9002857862773317533710) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 130854501072956) (lf 11208302727)) (node (lf 128105521225897) (lf 1144046257687216240) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893181639) (lf 864791188308672558) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 96766150443016) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 3260741) (lf 6936768496512700645414) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 9372026932528314974224) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960662733) (lf 113263388508236) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145161) (lf 792711602964119564) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268893319) (lf 3506557) (lf 1153035865627951152) (lf 10268893319)) (node (lf 31339772796967) (lf 6862945487022662680606) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 8855446067257749012544) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856913489) (lf 1071971067906097164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10773096719422698307588) (lf 123158389325870) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362559543) (lf 1144006672784932904) (lf 4362559543) (lf 4362559543)) (node (lf 1007709) (lf 1004406082002976804) (lf 1007709) (lf 1007709)) (node (lf 17249001657) (lf 93468420816916) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 84122371432583) (lf 3490073) (lf 17181868148) (lf 84122371432583)) (node (lf 90068884532267569981440010) (lf 7084261372214724771856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485861384) (lf 1144019866924613678) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 7231862342004387381256) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854093) (lf 3490127) (lf 1153051258119880742) (lf 26939175854093)) (node (lf 61026049777679) (lf 9371702677753190219800) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 139653010145376) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 15838576652) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122774184073) (lf 878294296514854936) (lf 8560226102284798001212) (lf 84122774184073)) (node (lf 1515577) (lf 100066161770526) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 1008918475039309900) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 114358739402766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88859811084653856798556166) (lf 14228676692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 3691372575) (lf 9371783751342576058408) (lf 3691372575) (lf 3691372575)) (node (lf 2056403) (lf 1062965522348212272) (lf 2056403) (lf 2056403)) (node (lf 8523849851) (lf 114360215797796) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 90117) (lf 17114816747) (lf 93469628776486) (lf 90117)) (node (lf 127005875298439) (lf 1597564) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 864783495753891880) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 1004417078730031164) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261111943) (lf 3522847) (lf 7674593222366639472676) (lf 110512261111943)) (node (lf 1053936882281627786) (lf 8855193839290336739344) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 1008919572671741998) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 6272640657369000624136) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175837705) (lf 3473749) (lf 6936768498711723900970) (lf 26939175837705)) (node (lf 26941189333009) (lf 837753097467314200) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092016033906830) (lf 8264979114614571089974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930637) (lf 792723697592205324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119309428007061) (lf 1008913529116033048) (lf 8781713131959281877052) (lf 119309428007061)) (node (lf 1405158271937331240) (lf 113260301500446) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8117540287063797563540) (lf 8855446074954330406990) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 6125057700878335901710) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1597579) (lf 141304358985967) (lf 127554758180906) (lf 1597579)) (node (lf 57727112241161) (lf 107214866972730) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 11543740460) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 765686706262343688) (lf 1040479) (lf 1040479))) (node (node (lf 1138699) (lf 3260715) (lf 8560081973902582349860) (lf 1138699)) (node (lf 59926672416805) (lf 116557896908816) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 123157516910646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375))) (node (node (lf 114361021636744) (lf 3162467) (lf 8707800044979138199594) (lf 114361021636744)) (node (lf 106114751766697) (lf 7084369463003828371480) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750395921) (lf 8855301948771138011194) (lf 53331750395921) (lf 53331750395921)) (node (lf 1067481769849749676) (lf 846770192460890124) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12550627475) (lf 89620801880094) (lf 1153052362329145452) (lf 12550627475)) (node (lf 4094124075) (lf 7822257243650597011486) (lf 4094124075) (lf 4094124075)) (node (lf 1728711) (lf 140751649439752) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 7231916388498450808846) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221568645) (lf 1157564758318907584) (lf 17181327410) (lf 13221568645)) (node (lf 97318121824393) (lf 1008918479804039244) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 12482723886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 6789041405042750504968) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797105876965343236) (lf 3350935) (lf 8560226089090658467876) (lf 9887797105876965343236)) (node (lf 130304007577765) (lf 9371810759746200797200) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 116561118134336) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145191) (lf 1153035862943596552) (lf 16175145191) (lf 16175145191))) (node (node (lf 14295408787) (lf 3506545) (lf 8707709976285125509168) (lf 14295408787)) (node (lf 11289920813158002606098) (lf 8265060162915189489688) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085556937) (lf 918839885421969472) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 882808885621522444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 122056462221454) (lf 1144021519279570988) (lf 122056462221454) (lf 122056462221454)) (node (lf 35738222026797) (lf 954849990743326750) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272277) (lf 14161362986) (lf 15101272277) (lf 15101272277)) (node (lf 2023655) (lf 8560226076996030562318) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 127557308317776) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 6346364587667236257808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503777927) (lf 954865381221548078) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 114358336749576) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3408201) (lf 7674674288259443916838) (lf 113810124972175)) (node (lf 3288719375) (lf 6715326495137909162008) (lf 3288719375) (lf 3288719375)) (node (lf 1062970472298815684) (lf 139651667968076) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1925227) (lf 1071934784021839884) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 3506559) (lf 1153055656837546032) (lf 12282224791)) (node (lf 135802102669491) (lf 94568603549726) (lf 135802102669491) (lf 135802102669491)) (node (lf 942163) (lf 7600977402648716738632) (lf 942163) (lf 942163)) (node (lf 62129722499121) (lf 140753058463756) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 95119098552453) (lf 12215148598) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362526751) (lf 112161460944936) (lf 4362526751) (lf 4362526751)) (node (lf 1007691) (lf 140752454975524) (lf 1007691) (lf 1007691)) (node (lf 16443449529) (lf 17181081620) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144052310303654074) (lf 107763280150566) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 878307492667850806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738222010417) (lf 8855446054063609479208) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389402717) (lf 140751650029648) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001325701) (lf 3260709) (lf 6494019616045590200356) (lf 92919001325701)) (node (lf 26941055131685) (lf 774698309066784784) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 1144030862041055278) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605750796) (lf 3490135) (lf 8560090984400371990570) (lf 10035389090457605750796)) (node (lf 62125695688721) (lf 1143997876691910680) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434573) (lf 864791192335286326) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 936838887815544844) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7969822186296669536392) (lf 878296495940796446) (lf 1153049061109858372) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 10604216350) (lf 106115288719513) (lf 106115288719513)) (node (lf 974937) (lf 9372026966613175435342) (lf 974937) (lf 974937)) (node (lf 141303419347121) (lf 8560027918612425900046) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1089541) (lf 1153061709118554334) (lf 101166881374256) (lf 1089541)) (node (lf 31338833158153) (lf 954870336271843392) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 7600959372857044434988) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 936823494652559368) (lf 2089183) (lf 2089183))) (node (node (lf 2885804043) (lf 3211569) (lf 6936804524210208047140) (lf 2885804043)) (node (lf 33538124849165) (lf 139647641436176) (lf 33538124849165) (lf 33538124849165)) (node (lf 7181279307) (lf 105565599039546) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 6936804508817045258248) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3178857) (lf 1153051258388316202) (lf 10134659219)) (node (lf 132504104607917) (lf 7379535382582227583000) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843385361) (lf 8265060181606887161914) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574823) (lf 1071950177184858124) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12617728148) (lf 11275624488) (lf 12617728148) (lf 12617728148)) (node (lf 103916399648939) (lf 7379562407478526738462) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826967) (lf 116010288283660) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 8781442890692871716878) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 882795696851320965) (lf 3285391) (lf 129754720993336) (lf 882795696851320965)) (node (lf 101716705222821) (lf 1008922877850550356) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412634141899923931268) (lf 13825065006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 8559928836122088685576) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3473729) (lf 1153049058962374692) (lf 1171471)) (node (lf 8707709976289488486564) (lf 900799098633388048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 139650862661696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608430249) (lf 1153051256106614792) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408773) (lf 3187075) (lf 8560172052492199690288) (lf 14295408773)) (node (lf 837769598262853778) (lf 9371873814539030609944) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556881) (lf 8855365002464456196160) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788374734) (lf 140750105313292) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 352291) (lf 1597486) (lf 352291) (lf 352291)) (node (lf 1423172670715281452) (lf 1144001175227432990) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272265) (lf 14966816828) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 8707908115977032499214) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 40133852209157) (lf 3408145) (lf 17181573200) (lf 40133852209157)) (node (lf 1400875) (lf 7526956208386795044880) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1144016568389681198) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 134149546344456) (lf 1597603) (lf 1597603))) (node (node (lf 7600770206283894702214) (lf 3391821) (lf 7231970444888118886438) (lf 7600770206283894702214)) (node (lf 25841409253391) (lf 7526983234382605828120) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 139651802185806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 11408850956) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301641) (lf 13087408144) (lf 8707800052675719594040) (lf 31337759301641)) (node (lf 135801968418983) (lf 10603577374) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 8855365006862502707272) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 140753863868428) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1026915284316102818) (lf 12885426211) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8523358239) (lf 131952670539816) (lf 8523358239) (lf 8523358239)) (node (lf 1810643) (lf 950362887279837232) (lf 1810643) (lf 1810643)) (node (lf 1153056760913527000) (lf 91270471270436) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347548) (lf 130853024677926) (lf 1335429)) (node (lf 31338833174565) (lf 107214598537270) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728433) (lf 11543101484) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101305045) (lf 140753058463839) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261177481) (lf 3211559) (lf 7674611236765148987428) (lf 110512261177481)) (node (lf 33538124898341) (lf 864770297587679248) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668971721) (lf 131949717749806) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 6936741458422261956616) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3318163) (lf 8707691958588081111082) (lf 114908697059465)) (node (lf 62126769446957) (lf 109961363914776) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523123217) (lf 1008906380411404342) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823949) (lf 140748494503948) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3959676955) (lf 819744752982736926) (lf 1153055658179723332) (lf 3959676955)) (node (lf 12416639129) (lf 7379517371482252951582) (lf 12416639129) (lf 12416639129)) (node (lf 581655) (lf 1080987064193646688) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 6936723447322287325198) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1409392645) (lf 17249067233) (lf 127555160834096) (lf 1409392645)) (node (lf 57728186064937) (lf 107215269625920) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 140746615259144) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476885643) (lf 3277113) (lf 1153022670682914852) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 819734305340571664) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772278987) (lf 116560715481146) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 7231970428395444469768) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3309933) (lf 8707664940288851722288) (lf 12013756563)) (node (lf 132503030800529) (lf 7527136356769936703512) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178595533) (lf 9371954898024021098554) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324271) (lf 936845484885409804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 120958896783508) (lf 1008913530189774888) (lf 120958896783508) (lf 120958896783508)) (node (lf 102816351084699) (lf 8265006123018195828766) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 129756532932620) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1675403390463279188) (lf 7674692289463813898254) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 114361826410556) (lf 2617368583)) (node (lf 128105521160357) (lf 123158389555296) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302198343) (lf 1015854) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3178821) (lf 1153055656032239652) (lf 43432789811215)) (node (lf 1062952877965025444) (lf 8265069165716397735952) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871749) (lf 131954818023496) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241481) (lf 738668406630367244) (lf 15638241481) (lf 15638241481))) (node (node (lf 3691192343) (lf 3416479) (lf 8707800048277673082928) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 756691601904173086) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178546321) (lf 8855392024062220468288) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946281) (lf 140750642249740) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1400995) (lf 107215269134382) (lf 1400995) (lf 1400995)) (node (lf 12685107373) (lf 837761893560336424) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 2097375) (lf 14564270233) (lf 14564270233)) (node (lf 16577896681) (lf 1153051256509267982) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 130857722298476) (lf 40134926082057)) (node (lf 90068884532267570048622626) (lf 86871082516496) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135164195684672269221896) (lf 1008911876090232878) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 6493992579054663139336) (lf 7852597349) (lf 7852597349))) (node (node (lf 927828394254614662) (lf 3408207) (lf 8560226090190170095654) (lf 927828394254614662)) (node (lf 61026049810447) (lf 711652312329994264) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 139652204838996) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846282987) (lf 13153894412) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573028832560988180) (lf 1080971122617221136) (lf 7674728343549600366652) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 1008893184392413214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 8265069198701746569292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 96766553096206) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30239724216359) (lf 13423370312) (lf 30239724216359) (lf 30239724216359)) (node (lf 3959808031) (lf 8264961092519480180776) (lf 3959808031) (lf 3959808031)) (node (lf 2056415) (lf 1044951123838697520) (lf 2056415) (lf 2056415)) (node (lf 1153056760108089528) (lf 101166076067876) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 1335431) (lf 114852565098911132447113276) (lf 101166478721066) (lf 1335431)) (node (lf 26940786663433) (lf 900827140340645946) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441906360) (lf 112161729380396) (lf 140750441906360) (lf 140750441906360)) (node (lf 1810645) (lf 639585914816921608) (lf 1810645) (lf 1810645))) (node (node (lf 7379454313395251101828) (lf 3326247) (lf 6567833613938326896676) (lf 7379454313395251101828)) (node (lf 59927477723179) (lf 102264245534736) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769540) (lf 109963377180726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 6789194527430081380360) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941237384) (lf 3473761) (lf 1153024870108856362) (lf 114358941237384)) (node (lf 62125695639569) (lf 131951596797976) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750395977) (lf 7527136375461634375738) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152652) (lf 1062940778772611084) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1532059) (lf 900827138461597726) (lf 1153055658985029712) (lf 1532059)) (node (lf 12416524441) (lf 819742001921966110) (lf 12416524441) (lf 12416524441)) (node (lf 1827033) (lf 950356287525617672) (lf 1827033) (lf 1827033)) (node (lf 9445818464106941382832) (lf 7674611224670521081870) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4630683653) (lf 141304358772929) (lf 17181311024) (lf 4630683653)) (node (lf 101716168335525) (lf 954873085252239432) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840344261) (lf 8855446056262632734764) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441489) (lf 6124958618387998687240) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42334217674763) (lf 3277117) (lf 7674728330355460833316) (lf 42334217674763)) (node (lf 103915460059301) (lf 7379562399781945344016) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710789) (lf 139650460008506) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 7674728314962298044424) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46730922074117) (lf 3408241) (lf 8707691961886615994416) (lf 46730922074117)) (node (lf 1080969475564863632) (lf 8855301930079440338968) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912858284177) (lf 900825486912454720) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 140749299908620) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960965571011592206) (lf 918841537910636588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126003273486385306) (lf 900806795214782494) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 5973385241) (lf 14966439950) (lf 5973385241) (lf 5973385241)) (node (lf 7986896951) (lf 7674728318260832927758) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 17181409340) (lf 13355786375)) (node (lf 128104984289417) (lf 1144046259834699888) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503794375) (lf 100063880069166) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 97865662087176) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3293509) (lf 7674638259462424887334) (lf 87420906365067)) (node (lf 61026184060971) (lf 1143993478646038544) (lf 61026184060971) (lf 61026184060971)) (node (lf 990906280989769924) (lf 116561923440716) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175145129) (lf 846754799297871884) (lf 16175145129) (lf 16175145129))) (node (node (lf 12282175639) (lf 3539325) (lf 1153049059767681072) (lf 12282175639)) (node (lf 3825655847) (lf 7084306415907579953182) (lf 3825655847) (lf 3825655847)) (node (lf 8855446076609906966672) (lf 1008911877969543232) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913457) (lf 1098992666072973324) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10773348923201055662114) (lf 131954482479150) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362559535) (lf 100066832859176) (lf 4362559535) (lf 4362559535)) (node (lf 761883) (lf 1044957720103157796) (lf 761883) (lf 761883)) (node (lf 17248985321) (lf 96766955749396) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 92918464454791) (lf 3522841) (lf 6272640672762163413028) (lf 92918464454791)) (node (lf 102815948431499) (lf 711647914283483152) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614661) (lf 918844280247222318) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 8560027915313891016712) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 3539279) (lf 1153052357631524902) (lf 44531361898509)) (node (lf 1450033) (lf 94568200896536) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 16107143280) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 15972810764) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462613) (lf 107212584632344) (lf 8707800054874742849596) (lf 101715094462613)) (node (lf 35737953558569) (lf 102265185058846) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330671253) (lf 9372026965513663807564) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074417) (lf 127552879132686) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88859811120682653817520134) (lf 15033983072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523276335) (lf 7600923341861002149928) (lf 8523276335) (lf 8523276335)) (node (lf 1728667) (lf 140752455073840) (lf 1728667) (lf 1728667)) (node (lf 8389615731) (lf 127554355527716) (lf 8389615731) (lf 8389615731)))))) (node (node (node (node (node (lf 90119) (lf 17114816699) (lf 96768163708966) (lf 90119)) (node (lf 819747502366670982) (lf 17046986878) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362575929) (lf 9371810772940340330536) (lf 4362575929) (lf 4362575929)) (node (lf 1810525) (lf 1044951124644003900) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432581) (lf 3178789) (lf 8560036937906308562980) (lf 84122371432581)) (node (lf 8633913990596238000266) (lf 9371702673355143708688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 113258019799086) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 6494001586253917896712) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361882121) (lf 3359063) (lf 7674638261661448142890) (lf 44531361882121)) (node (lf 62125695688745) (lf 864774695634190360) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 837769594571014198) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 828752495148040204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 828746454143238280) (lf 107212585271320) (lf 1153051259596275772) (lf 828746454143238280)) (node (lf 11511056563710617518104) (lf 116558836432926) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002018649834406036) (lf 1008919574550937678) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 6493992582353198022670) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335443) (lf 141304358953199) (lf 129753781469226) (lf 1335443)) (node (lf 31339370061861) (lf 1144021520219095098) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 139649520484396) (lf 581699) (lf 581699)) (node (lf 778271) (lf 792708304429219848) (lf 778271) (lf 778271))) (node (node (lf 1006739467) (lf 3309867) (lf 8707655926492527198244) (lf 1006739467)) (node (lf 33538393350157) (lf 123154966773776) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443753096) (lf 131953610063926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 8707655911099364409352) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3195235) (lf 1153035865225297962) (lf 1204243)) (node (lf 97318390276241) (lf 819738703387082776) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843418129) (lf 864793391358541882) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994217999302828) (lf 936842186350477324) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12550627467) (lf 107212987924510) (lf 1153055660864077932) (lf 12550627467)) (node (lf 33539064487979) (lf 8264979101420431556638) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 140752454746120) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 7674638246268285353998) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 3162371) (lf 103366441533496) (lf 11074183301)) (node (lf 128104984289447) (lf 1080976073842098252) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 12885426222) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564909264) (lf 6936615357632695353352) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9887797121270329483274) (lf 3375425) (lf 8707800041680603316260) (lf 9887797121270329483274)) (node (lf 130304812916909) (lf 7527172381168909221904) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132458639373) (lf 123158187999296) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 8781695088973470040072) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268876933) (lf 3277173) (lf 8781496952580097933360) (lf 10268876933)) (node (lf 11289920815357025861650) (lf 8855355973274968883224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178579145) (lf 9371864829330008408128) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 936852081955274764) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 999886538786652302) (lf 376867) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723839311931) (lf 1008893186271871006) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368585) (lf 14966669354) (lf 14564368585) (lf 14564368585)) (node (lf 2023607) (lf 8707800029585975410702) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 129756331606096) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 83572547584016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486430125394151096454) (lf 1008908577555300398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955787) (lf 3424585) (lf 8560118003799113007142) (lf 113810124955787)) (node (lf 7449485359) (lf 6862900447727854010392) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 123159127523406) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 9932275724) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 3539327) (lf 1153035865762168882) (lf 12282159239)) (node (lf 101717107859607) (lf 7379472335485979164702) (lf 101717107859607) (lf 101717107859607)) (node (lf 679955) (lf 8265060189303468556360) (lf 679955) (lf 679955)) (node (lf 62129454063665) (lf 1071986461069115404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 125905692598437) (lf 13087719478) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358263) (lf 113260972589096) (lf 8523358263) (lf 8523358263)) (node (lf 614427) (lf 1004399485335765034) (lf 614427) (lf 614427)) (node (lf 17248887001) (lf 6789194534027151147028) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1106053) (lf 68727732084797) (lf 114360350015526) (lf 1106053)) (node (lf 1035927981061849222) (lf 900827140072210486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187618913452080) (lf 9371954888128416448552) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6241820749) (lf 1062977069569114216) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261111941) (lf 3309861) (lf 6567806592340562624548) (lf 110512261111941)) (node (lf 33538393350187) (lf 9664053264) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668906181) (lf 1080987063388209198) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 8707610875103090622472) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457605750792) (lf 3359067) (lf 8707664936990316838954) (lf 10035389090457605750792)) (node (lf 26941055115281) (lf 100065759117336) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523155985) (lf 9371810780636921724982) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824868412175078228012) (lf 1044925280483049484) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 972878684850667656) (lf 107212987285534) (lf 8781713136357328388164) (lf 972878684850667656)) (node (lf 12953526455) (lf 139648580960286) (lf 12953526455) (lf 12953526455)) (node (lf 729111) (lf 1144027563506499662) (lf 729111) (lf 729111)) (node (lf 132507057660081) (lf 8707601871202370748430) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 872488965) (lf 1153061708850118878) (lf 103365904662576) (lf 872488965)) (node (lf 57728185999397) (lf 1008913531800387648) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 8855337969871575646252) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 1044909887320064008) (lf 1826975) (lf 1826975))) (node (node (lf 10403045515) (lf 3162419) (lf 7674674287159932289060) (lf 10403045515)) (node (lf 59927477723173) (lf 6863008529720864587792) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893214411) (lf 109963645616186) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403094675) (lf 3211625) (lf 1153052357899960362) (lf 10403094675)) (node (lf 132503030833297) (lf 837753101896597528) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192721) (lf 9371900854828492554298) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574799) (lf 140748897206284) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14765211796) (lf 13087604776) (lf 14765211796) (lf 14765211796)) (node (lf 138001394393267) (lf 7527136360068471586846) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023623) (lf 122607358050316) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 6936777490517815869454) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 3293443) (lf 130854232637496) (lf 1105927)) (node (lf 97318121808009) (lf 1080980471888609364) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 14227767342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 8707502788712033533960) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17043571204107) (lf 3506497) (lf 8781713118765142343716) (lf 17043571204107)) (node (lf 1062946280693907620) (lf 7600977371862391160848) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947084) (lf 112163608428616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145189) (lf 1153052355618258952) (lf 16175145189) (lf 16175145189))) (node (node (lf 954846693886673028) (lf 3219847) (lf 8707746005082144538672) (lf 954846693886673028)) (node (lf 1089973376620322978) (lf 8855446045267516456984) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178579089) (lf 927847084676726848) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788341966) (lf 936856480001851404) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 417827) (lf 107214597963822) (lf 417827) (lf 417827)) (node (lf 1423205656064114732) (lf 94569274638376) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1843417) (lf 15839420524) (lf 1843417) (lf 1843417)) (node (lf 17114783927) (lf 8781695092272004923406) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 22541666230281) (lf 3457297) (lf 129757942218856) (lf 22541666230281)) (node (lf 32438747504683) (lf 8264825971336519286800) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 918839882200645678) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 17180983304) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 927820697673220230) (lf 3457357) (lf 7674692302657953431590) (lf 927820697673220230)) (node (lf 61026049810471) (lf 7600770210677578252312) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 11811553292) (lf 16846266603) (lf 16846266603))) (node (node (lf 31337759285257) (lf 878301992559493136) (lf 1153035866164822072) (lf 31337759285257)) (node (lf 828762948696850582) (lf 819741997224280094) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728659) (lf 8855446071655795523656) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 6936642382528994508814) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8412490009117514285188) (lf 12886237248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 3959873583) (lf 11275305000) (lf 3959873583) (lf 3959873583)) (node (lf 1810635) (lf 1004406082808283184) (lf 1810635) (lf 1810635)) (node (lf 1153056760913526968) (lf 93469494558756) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347516) (lf 17181229094) (lf 1597573)) (node (lf 22542605918217) (lf 1144021519950659638) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 100067101294636) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305037) (lf 140753059438696) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261243017) (lf 3227943) (lf 8707628904894762926116) (lf 110512261243017)) (node (lf 24741897609229) (lf 900799095143514128) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 139646433460270) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 7231889363602151653384) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 3375457) (lf 7674692304856976687146) (lf 114910844559503)) (node (lf 62125695672337) (lf 112160387203096) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 9371954895824997842998) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 828753594659684364) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1302683) (lf 878301993499017246) (lf 1153049061915164752) (lf 1302683)) (node (lf 106115288604825) (lf 7527091324072197799966) (lf 106115288604825) (lf 106115288604825)) (node (lf 974871) (lf 1144046255204171888) (lf 974871) (lf 974871)) (node (lf 141303419117745) (lf 7674593210272011567118) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2483134469) (lf 17249067201) (lf 129754184122416) (lf 2483134469)) (node (lf 57727649128457) (lf 1144021520621748288) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 9371864818334892130348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 5460875831733246869512) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624500363) (lf 3178813) (lf 7674692301558441803812) (lf 13624500363)) (node (lf 97318390292645) (lf 9371765723749927010320) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 123157785346106) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227529) (lf 7674692286165279014920) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7231952435987167510576) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 7600923333064909127704) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858316945) (lf 1080966173472718906) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438094895) (lf 1044931877552914444) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14765490324) (lf 1144021519011135528) (lf 14765490324) (lf 14765490324)) (node (lf 846779546229620890) (lf 8855301933377975222302) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1777753) (lf 129757338238988) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 8560136005003482988558) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 127555966140476) (lf 9597689991)) (node (lf 128104447385737) (lf 1144037463741677664) (lf 128104447385737) (lf 128104447385737)) (node (lf 6912811079) (lf 17046683694) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 91268592222216) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3195205) (lf 6936741474914936373286) (lf 43433863553039)) (node (lf 26941189349415) (lf 8855364976076177129488) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 13422788680) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241449) (lf 747675606019325964) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268893331) (lf 3441021) (lf 8781587024572645507120) (lf 10268893331)) (node (lf 1499191) (lf 92369580261406) (lf 1499191) (lf 1499191)) (node (lf 132506252353681) (lf 954868682440998976) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946257) (lf 1044949469739221004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1466531) (lf 109964249595950) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 864783491727212584) (lf 12953559213) (lf 12953559213)) (node (lf 1777817) (lf 950356289404665892) (lf 1777817) (lf 1777817)) (node (lf 16577896633) (lf 1153055654555844622) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 79791760605864921497911300) (lf 3408153) (lf 17181802604) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 6715326490739862650896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754491495030974873608) (lf 1080969471201902638) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047258181) (lf 6789140484234552836104) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 3440975) (lf 1153035864956862502) (lf 1187857)) (node (lf 3154436111) (lf 9371657641756916432920) (lf 3154436111) (lf 3154436111)) (node (lf 131405666967695) (lf 131956428636256) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 13959299084) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560988168) (lf 1144021517400522768) (lf 8560172059089269456956) (lf 10330573028832560988168)) (node (lf 1107986675685179542) (lf 86869740470302) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 102762089264516544363790356) (lf 8855365009061525962828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 101164599672846) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88858040197222780681601030) (lf 13691805772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523309103) (lf 9371765736944066543656) (lf 8523309103) (lf 8523309103)) (node (lf 1826971) (lf 1044957720908464176) (lf 1826971) (lf 1826971)) (node (lf 1153055660596461752) (lf 103365099356196) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 1597575) (lf 14020088509751603462204) (lf 103365502009386) (lf 1597575)) (node (lf 57727649128487) (lf 918841538850160698) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441906352) (lf 116559775957036) (lf 140750441906352) (lf 140750441906352)) (node (lf 1810637) (lf 9126903816) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793297612932) (lf 3162411) (lf 6789194542823244169252) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 105562780467216) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 112162400469046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 6936768480020026228744) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248256136) (lf 3490145) (lf 7674728333653995716650) (lf 936845489248256136)) (node (lf 62126769446929) (lf 10201563160) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 7600923351756606799930) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152620) (lf 1071947978161569804) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671579283) (lf 918841536971112478) (lf 1153051262549065832) (lf 10671579283)) (node (lf 864792845495894168) (lf 9371765731446508404766) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777863) (lf 1004399483054063624) (lf 1777863) (lf 1777863)) (node (lf 9445818463007429755056) (lf 8560054940210190172174) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 4630814725) (lf 17248952545) (lf 103366038880306) (lf 4630814725)) (node (lf 92919941079177) (lf 1008916280780783688) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 9372026947921477763116) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191888) (lf 6272532570977943535624) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 42332338626565) (lf 3309885) (lf 8707745998485074772004) (lf 42332338626565)) (node (lf 130303739125925) (lf 7600923328666862616592) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 109964048269376) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 8707745983091911983112) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1243006692703223812) (lf 3441009) (lf 9002839867066505691184) (lf 1243006692703223812)) (node (lf 1080969475564830864) (lf 864774699660869656) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132506252353743) (lf 9371846814931498893376) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 140749434142732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 999886538786652302) (lf 927848737165393964) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224218816401005428890) (lf 918821193724297246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 950356287928270862) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 8707745986390446866446) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 114362363281476) (lf 10134610055)) (node (lf 128105521160329) (lf 139648916504700) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512007) (lf 1144014369366392878) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 101164197019656) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431691) (lf 3342661) (lf 8560081975002093977638) (lf 113809185431691)) (node (lf 3288719399) (lf 6198817661073102192664) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697860) (lf 123158993305676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789159081) (lf 936826793187459084) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671546515) (lf 3359103) (lf 8781713125362212110384) (lf 10671546515)) (node (lf 3691405351) (lf 8264898036627138740254) (lf 3691405351) (lf 3691405351)) (node (lf 8855446076609906933904) (lf 1080969472007602240) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856716849) (lf 140751447654412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88255274378863047984037892) (lf 10939760686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362559519) (lf 102265856147496) (lf 4362559519) (lf 4362559519)) (node (lf 778267) (lf 1062965521542905892) (lf 778267) (lf 778267)) (node (lf 17248985273) (lf 114359142055956) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 110510650499207) (lf 3359007) (lf 6494001601647080685604) (lf 110510650499207)) (node (lf 129205167038635) (lf 6715371526736136437776) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 109959484866606) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 8707601867903835865096) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854089) (lf 3375445) (lf 1153055656166457382) (lf 26939175854089)) (node (lf 26941189365777) (lf 7379472332187444281368) (lf 26941189365777) (lf 26941189365777)) (node (lf 8191291231262545068174) (lf 139654083887216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 2097164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094462601) (lf 13087473688) (lf 8781587031169715273788) (lf 101715094462601)) (node (lf 35737953558553) (lf 105563719991326) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206549) (lf 1144026463994871884) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363537) (lf 129751902421006) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88859811120685952352403462) (lf 16107462768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523276319) (lf 7822284270745919422504) (lf 8523276319) (lf 8523276319)) (node (lf 2056395) (lf 1062965522885083192) (lf 2056395) (lf 2056395)) (node (lf 8389615675) (lf 129753378816036) (lf 8389615675) (lf 8389615675)))))) (node (node (node (node (node (lf 548871) (lf 16846315707) (lf 101166210285606) (lf 548871)) (node (lf 1035927981128999074) (lf 17047249022) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362575921) (lf 8855355982071061905448) (lf 4362575921) (lf 4362575921)) (node (lf 6510321749) (lf 1062972120223285308) (lf 6510321749) (lf 6510321749))) (node (node (lf 92918464454789) (lf 3195173) (lf 8707610890496253411364) (lf 92918464454789)) (node (lf 1053944578863022218) (lf 7379472327789397770256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013061) (lf 1008922871206674478) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 6789149491433807593480) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398541) (lf 3424599) (lf 8707655929791062081578) (lf 44533509398541)) (node (lf 35737416622097) (lf 927825091356901400) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523156041) (lf 9371783759039157452854) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722466349) (lf 846766893925957644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972861642219094152) (lf 1144021517937393688) (lf 1153052359107919932) (lf 972861642219094152)) (node (lf 1405158271937216536) (lf 123155906297886) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 9003002017000365523092) (lf 9371954909019137376334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 7231862345302922264590) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597587) (lf 9445881521099734106334) (lf 134151828045866) (lf 1597587)) (node (lf 26940786647049) (lf 900827140743299136) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 7379535393577343860780) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 846751500762972168) (lf 1843423) (lf 1843423))) (node (node (lf 1812045835) (lf 3391789) (lf 1153018272636338212) (lf 1812045835)) (node (lf 59927477755949) (lf 131951059927056) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 12214829110) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1153018270757289992) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3228003) (lf 1153049059365027882) (lf 3422724115)) (node (lf 132503030833321) (lf 9371765728147973521432) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 9371810782835944980538) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1044928579017981964) (lf 1957999) (lf 1957999))) (node (node (lf 12684845205) (lf 1144021518340046878) (lf 1153055660998295662) (lf 12684845205)) (node (lf 33539064422427) (lf 837756400431480862) (lf 33539064422427) (lf 33539064422427)) (node (lf 1728663) (lf 122606552645644) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 8560081961807954444302) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 114361557975096) (lf 13221666949)) (node (lf 101716168335497) (lf 112163273277516) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172896167502018) (lf 13422362670) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 7231763262812585050120) (lf 843877) (lf 843877))) (node (node (lf 9887797121270128132100) (lf 3408193) (lf 8781587017975575740452) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 8265042144118633463824) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 131954281152576) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 1153049057083326472) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295441557) (lf 3252619) (lf 1153024870511509552) (lf 14295441557)) (node (lf 102816619585683) (lf 9371864807339775852568) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724066449) (lf 7822347334334842257472) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374758) (lf 1044938474622779404) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 303139) (lf 1335342) (lf 303139) (lf 303139)) (node (lf 68723570860077) (lf 9371954882630858309662) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777877) (lf 14161412144) (lf 1777877) (lf 1777877)) (node (lf 17114783987) (lf 8781587005880947834894) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7305658333200028598407) (lf 3293455) (lf 130855843250256) (lf 7305658333200028598407)) (node (lf 8560118009301034123400) (lf 6715299469142098378768) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 1080966172666970158) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 129751499767816) (lf 1990851) (lf 1990851))) (node (node (lf 113810124955783) (lf 3490121) (lf 8707691956389057855526) (lf 113810124955783)) (node (lf 61026184060943) (lf 7084261376612771282968) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 131955220676686) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 11006148620) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 107212047761424) (lf 7674692312553558081592) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 7527046288075924013086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 8855355999663247949896) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 140753326931980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 125905692565637) (lf 12483584058) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362461215) (lf 116559507521576) (lf 4362461215) (lf 4362461215)) (node (lf 104576584825608356753915930) (lf 1004406082405629994) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248886969) (lf 7674638249566820237332) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1138821) (lf 68727329366077) (lf 127554489745446) (lf 1138821)) (node (lf 1384489) (lf 918841538581725238) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 9372026945722454507560) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389369941) (lf 140753058463827) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001391241) (lf 3326245) (lf 6789167521225479897124) (lf 92919001391241)) (node (lf 26941055131661) (lf 819734300642885648) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 123153624596526) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 1153012773199069192) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605734408) (lf 3391835) (lf 1153019372550635562) (lf 10035389090457605734408)) (node (lf 62125695672361) (lf 102264782405656) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412361) (lf 900819989354315830) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873069) (lf 1062939679260966924) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 972878684850651272) (lf 10940039198) (lf 1153051260133146692) (lf 972878684850651272)) (node (lf 101717107875993) (lf 6863008537417445982238) (lf 101717107875993) (lf 101717107875993)) (node (lf 974931) (lf 9372026969911710318676) (lf 974931) (lf 974931)) (node (lf 141303419314385) (lf 8781388847497343172622) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2483101701) (lf 1148555360443678942) (lf 107763951239216) (lf 2483101701)) (node (lf 57727112224777) (lf 1080971125838446656) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 900814491796176940) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1062924286097981448) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3178809) (lf 8560118002699601379364) (lf 11476787339)) (node (lf 59926403915789) (lf 7084369458605781860368) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 112162668904506) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 8707691939896383438856) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3309929) (lf 1153055656434892842) (lf 12013707411)) (node (lf 106114751733905) (lf 9371783742546483036184) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858317001) (lf 8855446063959214129210) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574767) (lf 846773490995822604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120958896783508) (lf 878301994170105896) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399583387) (lf 7600923336363444011038) (lf 103916399583387) (lf 103916399583387)) (node (lf 1630359) (lf 116011093688332) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 1153019370671587342) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 17181376568) (lf 1006706695)) (node (lf 128104984289445) (lf 1144030866671910996) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 15033172014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 8781289765007005958152) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204103) (lf 3522881) (lf 1153051257985663012) (lf 17043571204103)) (node (lf 1062952877965025450) (lf 8265060158517142978576) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 100344827939109294114897932) (lf 116561655005256) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388489) (lf 1153055654153191432) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1237015) (lf 3375485) (lf 1153029268558086192) (lf 1237015)) (node (lf 1089971177395601554) (lf 9372026936926361485336) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353737) (lf 9371873836529263165504) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983758) (lf 1062957271447273484) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1351843) (lf 107214866432046) (lf 1351843) (lf 1351843)) (node (lf 106115557187757) (lf 11274666024) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101272217) (lf 15973638254) (lf 15101272217) (lf 15101272217)) (node (lf 16577781943) (lf 1153049057485979662) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40133852274697) (lf 3522833) (lf 130857453863016) (lf 40133852274697)) (node (lf 25841543503883) (lf 8855121781696298680336) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729796874249) (lf 927847081589604398) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 6125057697579801018376) (lf 1876069) (lf 1876069))) (node (node (lf 927828394321764490) (lf 3490125) (lf 8707745999584586399782) (lf 927828394321764490)) (node (lf 3154468879) (lf 8264852997332330070040) (lf 3154468879) (lf 3154468879)) (node (lf 100949364644900102929432590) (lf 131955623329876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 12348489740) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330428896601853558792) (lf 878304191582781456) (lf 1153049060304551992) (lf 10330428896601853558792)) (node (lf 1107986675685277862) (lf 837756396002197534) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1744981) (lf 9372026963314640552008) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 90169483231246) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1026913085091496068) (lf 12885450816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 3959873567) (lf 139649252048936) (lf 3959873567) (lf 3959873567)) (node (lf 2056413) (lf 950373882396278832) (lf 2056413) (lf 2056413)) (node (lf 1153056760913395896) (lf 96768029491236) (lf 1153056760913395896) (lf 1153056760913395896))))) (node (node (node (node (lf 1138823) (lf 14020088513050675216444) (lf 96768432144426) (lf 1138823)) (node (lf 57727112241189) (lf 864793393975787578) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115490054320) (lf 102266124582956) (lf 106115490054320) (lf 106115490054320)) (node (lf 1843421) (lf 1071986467847127148) (lf 1843421) (lf 1843421))) (node (node (lf 6198790635083801870468) (lf 3260711) (lf 8781415881189735350308) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 79173159075856) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 102266795671606) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 7674611221371986198536) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559497) (lf 3408225) (lf 8707709972986590625834) (lf 114910844559497)) (node (lf 35737416572945) (lf 116558433779736) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412305) (lf 1144014369366966326) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057627309) (lf 846767993437601804) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269907) (lf 878304192522305566) (lf 1153051260938453072) (lf 1269907)) (node (lf 12953526441) (lf 7600878300367170224158) (lf 12953526441) (lf 12953526441)) (node (lf 103367511432038938879508502) (lf 1004380791356112904) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014928) (lf 8560036925811680657422) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4630618117) (lf 141304358904033) (lf 130853695766576) (lf 4630618117)) (node (lf 57728185999369) (lf 918844288233209928) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 8855364991469339918380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 78074452492296) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 909820593553129611) (lf 3195197) (lf 8707709969688055742500) (lf 909820593553129611)) (node (lf 103915728511147) (lf 8264979093723850162192) (lf 103915728511147) (lf 103915728511147)) (node (lf 8634004080183119200394) (lf 131953878499386) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 8560136001704948105224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3285391) (lf 7674674293757002055728) (lf 1220629)) (node (lf 1080969475564863656) (lf 7822284261949826400280) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573321) (lf 1144016568390221882) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 1062946276330831884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 1126003273486450858) (lf 864777998195752990) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510288981) (lf 17181597708) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 8781496933888400261134) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 129754989428796) (lf 10134560903)) (node (lf 101716705222793) (lf 131954482577520) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217785703672605851654) (lf 837769590141796398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 93467615510536) (lf 1876131) (lf 1876131))) (node (node (lf 43433863667727) (lf 3227973) (lf 6789194543922755797030) (lf 43433863667727)) (node (lf 3288719403) (lf 8855446040869469945872) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 139651399532616) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474212521) (lf 765690004797243404) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671562903) (lf 3473789) (lf 9002947953457562779696) (lf 10671562903)) (node (lf 3825655859) (lf 6715371534432717832222) (lf 3825655859) (lf 3825655859)) (node (lf 8855446076609906966728) (lf 9371900858127027437632) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946225) (lf 1062963868517138444) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1351717) (lf 112163272884270) (lf 1351717) (lf 1351717)) (node (lf 105565801365676) (lf 1008898681950552104) (lf 105565801365676) (lf 105565801365676)) (node (lf 761931) (lf 1004399484933111844) (lf 761931) (lf 761931)) (node (lf 17249001705) (lf 91269397528596) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 79791760605869319544422404) (lf 3424537) (lf 17181818990) (lf 79791760605869319544422404)) (node (lf 90068884532266470469812234) (lf 6862900443329807499280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 105561438289966) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 6936714436824497684488) (lf 7047258149) (lf 7047258149))) (node (node (lf 9346855575561) (lf 3457359) (lf 1153049059096592422) (lf 9346855575561)) (node (lf 7449468967) (lf 92369177608216) (lf 7449468967) (lf 7449468967)) (node (lf 113813078204559) (lf 15033401440) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 15570108428) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560971784) (lf 878288798956634136) (lf 1153029269363392572) (lf 10330573028832560971784)) (node (lf 1107986125593821334) (lf 1144001175226794014) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726248130400632852) (lf 8855446073854818779212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 103363622961166) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88859811120685952419553314) (lf 13826023502) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523309087) (lf 7084387486198430908456) (lf 8523309087) (lf 8523309087)) (node (lf 1728715) (lf 1062946276331118640) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 107763145932836) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204363) (lf 2089087) (lf 107763548586026) (lf 1204363)) (node (lf 31338833174537) (lf 1008913531397734458) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441873584) (lf 123156845821996) (lf 140750441873584) (lf 140750441873584)) (node (lf 794719) (lf 738665108095467528) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399558) (lf 3195179) (lf 6936768495413189017636) (lf 7379454317793767399558)) (node (lf 33538393350181) (lf 109960827043856) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560226109437932765320) (lf 113261912113206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719))) (node (node (lf 114361021636750) (lf 3514795) (lf 1153029268155433002) (lf 114361021636750)) (node (lf 91880723694654925561987088) (lf 139648178307096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535388905489) (lf 7822284280641524072506) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855504637150434525356) (lf 792726996127137804) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 1153052362060709992) (lf 10671579275)) (node (lf 1531963) (lf 7084387480700872769566) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 950362884595482632) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 8781415869095107444750) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000343173) (lf 17248952513) (lf 114361155321906) (lf 10000343173)) (node (lf 128104447402149) (lf 1144024269602144328) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 1144008871808827436) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764496) (lf 6493893499862860808200) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42334217707533) (lf 3244351) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 130304812884139) (lf 8855301925681393827856) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162629) (lf 112163071557696) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960348811304) (lf 1153029265873731592) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1243039678052057092) (lf 3457393) (lf 1153022671488221232) (lf 1243039678052057092)) (node (lf 8855301943827363070096) (lf 9371810764144247308312) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085573265) (lf 8265060184905422045248) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735759) (lf 1044936275599491084) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 122056462254230) (lf 1080971124496269356) (lf 122056462254230) (lf 122056462254230)) (node (lf 1126002723126591642) (lf 8265069173412979130398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288921) (lf 1004417075643023374) (lf 6510288921) (lf 6510288921)) (node (lf 2023667) (lf 8781532962685419290638) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 129755526299716) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 139651063988348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503843527) (lf 864793387331960878) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 103363220307976) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365063) (lf 3293511) (lf 1153018272770555942) (lf 87420906365063)) (node (lf 26941189316623) (lf 711652307095502872) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815690) (lf 131955086458956) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15638012073) (lf 1044913185854963724) (lf 15638012073) (lf 15638012073))) (node (node (lf 12282159251) (lf 3383707) (lf 1153051258790969392) (lf 12282159251)) (node (lf 101717107957927) (lf 756691607138664478) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609772716176) (lf 9372026958916594040896) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695761) (lf 1062977062656868364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10773348921001831055364) (lf 13087244334) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8523358267) (lf 105564391079976) (lf 8523358267) (lf 8523358267)) (node (lf 680011) (lf 1062972118612672548) (lf 680011) (lf 680011)) (node (lf 16443580633) (lf 129752305074196) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 92919001325703) (lf 3440927) (lf 6789149506826970382372) (lf 92919001325703)) (node (lf 837764100167843978) (lf 7084306408210998558736) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 112158508154926) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 8781388844198808289288) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 3391829) (lf 6567833617236861780010) (lf 44531361898505)) (node (lf 62125695688749) (lf 10200924184) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297806) (lf 17046683772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 747687700647411724) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 878301993096364056) (lf 1153035866433257532) (lf 101715094446217)) (node (lf 31339772715033) (lf 109961766567966) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 8855392031758801862734) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363505) (lf 130851414065166) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100616656707719) (lf 16107724912) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523210783) (lf 8265006128515753967656) (lf 8523210783) (lf 8523210783)) (node (lf 1663131) (lf 950367286131720252) (lf 1663131) (lf 1663131)) (node (lf 8523833403) (lf 130852890460196) (lf 8523833403) (lf 8523833403)))))))
set_option maxRecDepth 524288 in
private def p32577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac30152ff8a82140297ec7c50fdd152630a85490c794bee2c98170a5f301bc0b851bd8c5a46f297bc5bd0a5218ca97ac5a90b6246f2441c8d111054bce30a854b0c7d4bc60b992ef923221de4a48876a5db1f0c3df866ca5d7185c2c252e98e7e13ea973c62b037e180441452e58c5646da971c4f50e914b8640188010cd94b7e2b588010f554b763158805105d16162b385848b0310e42c052db8c3a14d425684daa5b31a1438e52d782c646da96ac5670b01247648f891ca5a704bc1a540a182c211742d9409f813e003405052d1900a0f5a951c6cd25454b3e1bc87f2a59b01bc23952cb8ffa0f1440b52c98e6e1cec33652c78c5a4b160b181bea58701e4960c08523a54a862ea92a0a3cb05848f241bd833e036c0de52bf8ba21b643f952ab8c4e1734955495d92be257295ec137035d4aee0d0862d237a0ee40ae8163069d4ae620e87dd082d4ade0b191bca56b0e743f952b3828a050401452b18c4e185c32052af88b2128a956c8f9102d25464a98950a557185c4208640a55311e447fc8ff11c7254c471490192922402953c5610b6e15dc8e791b8a54b20143e0862b106a20a247cc8f912a14a8e3e0862b0d8619b44018737104d4a860ad8188a53f034c086529d8ace1edc379866ca537056c94cc7cd06e14a5e3fc88168e4b189c39252958b8e1fba0eec03d03b94a4e2e2861b0b054a4630c84390b05224603a889112962152947c6f70e8d49e6402924d8f9a20a2357c1d10d5e493293bc1d124ee0d9c2d986af24f149de0e8820723b31f0c8ec41338cc21994099835090f3247c43c524986b61a7c93b51ad8d4e4922460c0b30c05228e4608937114522268d68888a51b17442d9528b8de20a0249ac1d512694a2637582d0a50f1ba417980ab04e9227e35382452479191e02982eb038e227c0fc86470c96076c9369280913f071c448889312962534442889f03b61924940528580ba16ca45dc93711754a0e3508746a50302ac1758274a4ff21cc49b888aa4fb1f1493dc5d10dbe1fc293cc065041149de0e3821305ee07da93ac405079549ce0a692718c3606c2937c0af050549b644e8884a4d707543d2834ea4d307543d4834e91b7244c46d5267a46e22120f0c1c703c149960ea8653069d498e34e86bca4c332ac92fc3f716f9497605480c6a4b7108c2b88434a477221c91d8320a4b3071c34081daa4af029407c80c0917322244a388b9079549563a8871aa4a717142d952518d0e1b82927c1c70cee0782926c0650415476635785b28feb011c8ec47ed8fda167c3fa524b8dd61c720d1c1a5034600a2924c05f0419491e205832090c325344304845908a002a922c6910e3946b64a388b8915b073c8d6487b929622b2429c17510a621ea921c5fd09bd07be0e7868b03dd4906348923f839e07ba227c427089d251603285b290971a8437047b391b2212c4a287b2a47b017c104523b929a22aa91cc69503d7073c0f551f9839e47e249ac12f240d213e4278934a46f252c4484895839e012434b81ee908f211c44a523589f2180a919c6e704e548c638d922f8dda1bbc301522d8352180a915c321115322444a588a8a45319b401482030cda00a43e7922782ca0dd20f8c1cf0d2a1e940f88011069d4896054828f04e1488e4499221929a227a907c239039e48840f6864f0ca2483a910c00d001e082432c8282a43f1bc4141521d839e003c0f8521b83360ee245ac0a905320f2c138889d116948660e781f0a42f227442f5215884e012434b844aa427109c0248697089948460e7868b03d522764a5889ca41f082400b828289c716841ba44dd89c617b426e520d8962137a499d1d303651c3638680c7126621964898864a417186c2c2520990c6235e4a388d6a40f1e941a841e9839e07a2902c1cf00921a5c0f65203928e2222900c67d007207828ffc6fb016a0a12493c847124e19328fec0af23f71bdc14151f986960d34008865303e11c9630985c30c7d1c8639086510e4921f60e5805305d607e2078c95f10f903be077801701e146960ea819703360d42741ce8323413a46028869d03f13a0e8d28753234d0b5e16b8e8305ba3a4216bc2e905ae3a128fbc0b50c0547d62cd8599015a02c430151f3815e1bc414351f18dd61d3a8f7c6270b96154431f51e581be47928f6c795067947ae31385670b8616ca8f4c21d042239ea8f3c6270b9a20f432051e5832a06f28e5c629239511f6246847d0b65478e37b8748a3c31be414151df877a477640488070cd9476e8df81c5094b067c014449f894a167424f51d9884e15fc349844ea3af073c34b81f0a3ab03448ea46f38dea1bcc30151d595be035457651d3832e066401451d18ba606328e7c9170d83254c47f46bf8d82191c35f51cd833e02da47cc953122d214642888f8a397116428051c9900a20aa72dce5d1caa0d6472d51c7900a1ea41a851c59d0a3a6c1108ea28e9b1bdc143474b8e9a19643a551c3872647062ea818c876f09fc141819b0df2063e37d8602830b063c2d08184875f0ebc0598284876b0edc30083b4a37f05740ce81c4a37b06840df51bb8846149c2908432a373187c2db86070c6946de0ca81bea36b187c29685bf0c7146ce304861f0a4646c62df8630a35f199432891ad808a07c28d5c12f069d46a60e381dc9e133c2401a802f1c513c26784802d1cf1) (ReplayFast.packedGroup 6 0xed4404926ea73b06840e2539b807e02628fdc0af23f521fe43f88f512814e669868826a72f164c23946f38dfe1daa27cc6f309f212da9cac45909f94e4e25884daa723114c27547338e66242635c890912594e3e0218448a71b1a343f8538b8d1a1c729c4c4af0c054e1e2e6883d0c89252e0b2894aa39f473c2b953118c3a4c42481c5750d82245c31a48ed885e15d426488ed12054cf62ba86c1122e18ca471c60d085e4cf42ba485190a2250a238c47111c613229c2c61726214e0e0ae8028a7031c0c3b5537f8b7e0d0a9bec5a103854dee2e886df254612829bcc6b30fe14dde349844aa6eb12b427d53738e6213ba9b8c6170c7d4dbe33b91a8826b057409a536d8d560832485c6f30e912136426890aa6af1f34414534f8d12112a913c1ff244d4bfe3818766a3af01248eb52f7922a0d0a953c4a909d14a8e2d687f0a53b1fc421686b308e14a2e023844aa50312b427e44d189a2180a919c72d09d148963e287f0a403116424d51e986fe4d3a8edc7ad10253a4601f80430b05257e0b2895380b616ca4a6c44325a918f6309863c9297057c01449498a161c0c26484e911e223a24a3c7b5253925063109356916b072c45a49378c5a476a1dbc1d3076d24c641892a29253181c95348d18a722342492c62925fd248e30f92f683bb1a0c0ee40a18c5a028248fc1d32515244e0e492809223086c8f4490f84463a42486c1cb244918e60e592328c6f071c90041f5839207d21a1c61f0c7107360e68342868b07341a241f9839207e20fec1c903f907de0e481f684eb072c13a4271839609c213bc1cb04ed09ce0e5827284f3072c13c4433884610ca21ac423086910de211843683b7071c0ed44eb8c4213aa2bbc5610aed15ce2b085728c4b187c31b41bb8c4a06ea410c623104113be31084ee89d3188427444ed8c4213b20efc1c703bd07660e381d88bcf247c2f34849923e2122473c91f11cd21664a388589213253448448d5929a235245bc94d116d221e4a6888691db2504476486d928221b2438c94910e1237e4a988de91d7254c47548a792a6229a483c95f120d04a64af81289187230c49848dd9186237222bc91308ad219e489886690b7244c42d48b3926e22ca439c93710e519364a5864c908b252c422464d92461932485c9290c992426492864c8bcf24442f34907921a179a46fc90f0bcd165e484859690e3241c2cb48499216165a22bc8df08ad04a6438812880172124005536b8d3a07ee0e481fa8c63187c31853698b7e18ce30f8632a6cf007c1a845818b8a18642c05365832a055c0df52f38c4e4bca99ac5d526694a861c992a0a5a7075496952938ace4a4a8d6c1d123594a1e0e59286a4df074c937527d872249f291ec1d12479479631691e4a3e7074c8f9520783aa481a9b1c6ab23c547860e991e0a39318ac8e451c783aa471a3a6c1d30e99111e2138446889b109c22647ab8ad61eaa1d7c1d3075d04d62b6813483db073c0f6420b83a2082a106c1d1041909fe0e9827e8c87189c32146418c4e190231fc6270c7d18f6313863c84130744104420783a2081a102c1d10409161e2b385868b07159c2c144b7885612da224c4270891112e213844a89fb18a427e46458c4e1912232c42908c90a1e0e982868503074c140428583a60a12141c1d3050513fe31484fe89f718a427d45018c521402281c6290a0520be315882e904f18ac413482b8c5620aa1a8c1d506a10d4e0ea8352869f07541a7434b83aa0d2a1a6c1d5069946ae0ea91aaa387056c8e141c38c5a070a0dfc62d037d070631681c0905318ac414482d8c5620b29a1c5cb26854b7e3e392de913f074444f51ff83a647fa907c2b5241d46fe31691bea6c300a49598155030d4c1e30b9306a6bf010c26d535d826e06b20e2c62d038946de31691b6a6b718740d653598a421c0c8cb5357837617942755355895213229a9c03f013a4d4600c814ca69f054c8d8c5bf0c3e05d497791b0a69b12b426f485390a624829a5c6d90fd54b5e31592d6a693186c0a581aca68f18a422c85b2837b18b40de4485890a16ca9a2c16306e14d0e31386150a8618fa9a0c31b0ed923be48f88ee8a93189c2a448e391c623aa99fc68b0dc14cf647f847081bf036c06f8028a677055c8de46358c3e18d2472c94911c94ce6977816ea66f01cc54353358f8a0e4c3f953078c4e4c1a926c62d249915d62b08574a66717dc2d9533188a611da997c7c10fdd21360058913109947ee0e991faa65b05440b952798c5649e2974c2371d01234622c92e890df234443748f192be23c290fc6a10e892bf6036807115f905de0e9921e82df05dc2c6816e85af01cc16b532b92ba24e2994c3e918254c9e43b88c88b03159c2c052918ace4a42992c921119e103249fc941127d4c8e2d085b10fdd47f63e691fd25b94c86203905aa38b437411b91c4a63f254446351fd900a06848fe931d8c5a058c0d081c4a63712b4301436f890616ca1b6c36d0b620dba98cc14702b617240c453178bde17c41dc52b78c5a4ada98ac4f501dd4b162f885e925894c4e04891d0a623474c0d6530f810a01e401452c3a5860612482c95f120a165a986c7c70f9619b2905c5672415233e46888cea617258447bc94111ed4c260378174a60f155432151fda3fa0eea982c3d1082d4c0e0ca92c68c6316f42938630a603)) (q (ReplayFast.packedGroup 6 0xa1c1645521927e246a854c33508393a167428229043a08d47374e85a15208bc10b8e84aa3f547ca909146a15342a47395521a14e0aac79d551faa3e42e41508f4aaa3f0a7c1528f12aa3b00fc04e5515aa2a426479682ab22355456a8a829905263c4aa8ad5152171546e77e82ab2001543ea8d950f1e460a5c783550f853a543aa8dcf49216e0a5488b5519aa320a641559094aa333ca41498f0eaa2f21bc49055159e960a5488d55139dd60a4c7735511a16a3d141509140aa1f0abc848545b87de516aa86d0a71e260aa48675133875240a2886c26d205143fe37b8280a153088c83e509b849a07a2846d08d213644cc14590a8a1370a4414b909aa11b443487f82a32119542e34888ac968b1a440f54a6f8c26170c3204a6b94d6148c2968b4494d729bc2908a6aa73f06849cf550987f62bfaa83c4ed2a0b175c3195503905620b43e592e0a8b70fb45b546dd8dba516aa80c6090c6553fe30485210c65039e07380e5005153f607e8f80a9f724bc35d54f983a2073c13154f7808a161aa7ac0450092160aa79c65d0cc61d22a78c6510e9153be10687cb0d5620baa76c61b25a953ae305860919c1507ea758705283d53ae67094e98e0e308aa73c60b0c655396439813ea9c707540e983b513cd53860cd81b0a73f4e7c0e054df869a1ea43d38828a9bb17bc2f883baa9b7476410652918b8a4a42a4ec61b293906d630d814b036953660ca81b081bf52b406f53c987764f241da54d78d0a098a938d1d324e1037e06f84a5a95a070c0e0816109495356986882ca9a7186ca68c1950359533e0cc8197299b021c03d8028835706ac2f881b4902f1ff440b54cb832a06aaa64c54702454f1e29493c6a98f14e439f879aa98b204c05f9406a98716fc31a54c187a21072a5fc805107220a2a5ec8c3111d52ee30e81aea973083413154b783420702a5ac5a10b5e1282a59c6772352499c0fc541da83a10caa58c553024504d60ce8134a95f05748de54ad82ba46daa55c6bb00ea216c49752f5900a4bd441454a989ea156aa53c509294b12a4276538382c24e0a919c51d0952114c91946438c2a190a6c0c7351efd20ee41d94a4991736043988c8aa94b4efc32092e78b3e168497353bf8be217bc9df8828a947172c2a886448c87152c32154a18e061ff440c549f832e06baa4ec19b07a206ba2f3c5e712b115de2298576a937200c417549984fe5222a4bd20310c552563848818a9270b248f982d2a9231684320548f87e20ff45bd5489a9125244a47910305563c7aa48c28b05420a7c791548f85260a547975489a912427c781829921155226a448f01054a4242a46c28b05460a7c88b548b85260a5c8a15489851e0a3478354878256059a9a8c00d26a1521602294838d2a4862a40d48107fe0fd45c7548196da0fdc62b547f87f20fb41fd8ba8a8fb003c00f814ca8f7011c22753c780de46c22bbc06f278d124e30685768903124c24085b28d4b1a9435185b2a8f3181c2bb54778a3a4aa2a3ac52f09b5222644481daa8e74bc48d9547182a605caa37c12f029951b62178574a8d7247431954698f4e46aaa33c7a5235547861dc91e1076951960078282a8c709f433654618b961902a2fc46d20c1488691088aaa8bb3b4471b81031ee5516e22c8539094551662968624a527066ca17443f887e052c9495457871a1f14a225337979a01b499b5455923246e2a29c5d10db2126aa28c00f01314bf61c692fc91db16e4476544f815e00a2922c6f1248951361ff8c12a89714cc27f54498856180aa23c92110de0432a22c83f257d510e22980d509dd51063038632a87f1cfc27d543d861650ee068810ca8731a8497054378d421a1c33654358df602d414154338dd619b2a18c835265d50b6007942ca85f20141dc542d8c3a24caa15d2090865179606985e509d950a636f87f2a84f034c0dd54258c3a180aa11c1ed001a0822a10c227227d507e3818c1aa3d301b48f4541d91ba223aa0dc06d0c1647a23a1c6db0fd91d063a187410cd9506623285b2a82f034c9c853d9a7b206eaa0ac4b109c1504e0ac809a92b721bc4ad541181a63de2a07c15b0319503622c84faa81701fca04c159030d501e2f184cca76b1c0c9da84c8a80b256448e8624a80702440c254018952241a9ffc54d09bd4ff62cf85b1030d4fee2ff84dea7f3114c95353f78baa1b6c1cd87f2a7eb181c2db851b085e4cf29f9c61d25b612b49f8c44d0d1e137a9f7c05f04194fb641887c10fe54fae1cd93e9811e06129f3c157037a479495953e586921eaa9f1c6d50cd94f8634b844ea7bf16c40c653dd91ee246a9edc15703194f662c984eaa7af142495353d582b24d829e9c72d09de13b42c985e58bca06ea9e8c4590ab54f3e375871ea79b1a843a452a9885e18349548574a7971c9c41053c98f5246aa424c62302a61ef4424896310414c2e274930b10414f1e0a880d302e221fe43b887ea78b039c0e153c391ca11e29e0c61703614efe2d881bea72b14e49ca53bd8a9e185c2e5863ea777058c0e153b991ca11ca97dc47908ee15c497d53b7899a4ed62f18812a533058c94c53b38b2605d29d8c5fd09c14ebe10087cf0d614eb63e287f2a7571f3441753a98dbe1b5422553a780aa02629d2c805105115be2b7842f271e463a9d1c7f910414e862f188208c7b170c31e539f8772) (ReplayFast.packedGroup 6 0x234631588d083bb071c0ee561d8f4e198432d87490f5220ba99ec5b70c0e4cf28f7c61723dd57362e195cc8c6318c4293891b2c3724fc3b747cb8f961f1c97092c91055494e2b3925289f3180c05884f8929312a43088948aa9312a4aa456198ad210a42ea96178f8216cab0ac3c52941584e2028407205557ee1f783f31399448e8919153051a45ea4e0c4272a4a199c32a87b92bf60f444e09611866a291e41f84209383066c1e8960f1382109ca9286670caa1ee4a1892ab148d583e30e81b0948f005432a923f0cc61c6c52389b913f2280c4fa89ad13fe281c4fd94eb0b6e14841878633123624fcae4872f1395291e19482d293830f440cd84272a4a199c32a87b92556023c9f4937b026e06c430e89f913ea27ec9fa89f2937726ec4e08a470e0e295ab06c08f0dc1582e33186552c0e1c74b04c427085618742a684daabf757ec14484272a4a27a44fc8a03078e1ff4b048a030c1e198c32a883f25561c744ff89fb2c0e507c2db89f510321484a35d46b12b158261cc85d528621fbc50387c507e22792afdc9b92c16198c0118287002a19541ea960906520b2491f808f02461e2438d832907aa109c30e92db29b257eab05c66300460a1c00a865513720f54194842105920e5491f56098cc6008c19483d5050e0b3a4dfc5c729d926ee4dd87030e1226fa4ddca450e0a26eab03c61d2bed58161e89292aa4b186ca9255f58b86184c96a49c38856198c214865d0a7e57d24dec9bd13861cb44df56038b9a580630a8640abff0e643e088352ab557f64058602abf7005433180230caa007414380f305920464047923ea8630e642ea9430abf31ffc3fc8a22abef109c21584e0abeb1d1c27d55f38a8e136aaf8c7470a0557be12681ecabdb1cb40698fccabc352d452d873513b552d6398872d13c1244674295e1122242141138e8aa3a352d48e855eba9e620aaaf4c3310db6099aaf3c06d236157660eb950f055a5462889ca4122260a8c8804a4185160a5c89d4a398f9a576251bca370a12146c51c4a379482143c51b55258b925492af2c5412bc710ac214943eabc33a1475190a3042a4372a29c4270852514aaefc5c70c36160aaeec5c70b05576e2ea856908521f14aecc15b0b65575e15c871e949f292451f842f149d575606e84b509f9574e418882aaba3550c38d86ed104d4e062929380a40314e490055cf8e4e1acc3cc55cd8c26160aae5c57f08994f8e36493e2903b0c54ae44815902a176440e55c98e0a1daaaaec6172ab9570e55c83ef156927764ee89df0cd9508e35382390d16508a6ecc27f0502003cae14dd781aa2f026dac44d09b5369e6ec8db11b4e0ab46da490f83aa074c1de41c98392243a6cccd991bad571e32c8282ab8b074c14286630051570e32881ecab834c948dc4de99bd20a546dc55bf8d4e081aadec7a1068956ee01a8df4ab73005c14155af8db6210a93fc68b04aa01040f64e07849256ba6eccdd9055e0aac703413d827a49fcab055b780ea377e42d888c9bb7196438f4dd99bb20ac46ef45a98b5218ac313859b10861e443f84da18c56189c3ca88429b3336646d082271bb536661148d98aa6312a43fc9530ab6b00d40528df5ab2e07826ebcdd71b3a08bc6fa55b381a636eaac8d591177156c61fb8d00839b1e8409381ccab5f1a9c02c820aab5b18b45bb95ad07fe0fd45cf55ad8c5618b45dc83f31a4d366611a8d98ab571cb46424d898e6a3622ad4c6ab040d562e02f820496ef562c5bb55a798de034c54955a587d60ff462c4b778c5618b45bb8c6b07d62dba5bbc62b0c5a0f741ef8b76ab4700fc04d55a180b20822acfc0590409560e02c8dbf8d4e08226cbc6290c4e03d408181071b2e36fc3c29582ab3b03dc0604b5796ae2d841fc8bf496af0ffc1fd8b56ab37119c2ab5267a4ce55eaaccc3eb07ca0f7c5c75597911a2194060559587fa0fc45cf55938c5618b462f8b7107ee31e2abcc0512af156461f78d26ab1f090c02c958d8d560822ac5c62b0c5a0fa41f383db1751562602881faab0f03d4077558580aa03caac1c4970ab95606314862b0e9555fe3748274aafb1a6c35d557b80a60be4abcc69f03f155de3a89542aaeb1c44336557390fa488c943557180a655be34e81f8aadb1df43a5556b815e1d32ab4c6250686175c2c484eaa88316dca20554d8d76226e461889a85b302ac16c954d063d559e314862b2acb1d443a555638d5648f2ab0c03503b1557e057805f01e555762e78640aab717543f95559845208bc74d55578ba2175404e548782f2521a061c037086648240615555805e46a2aa9c691057a1c8aaa8c6f1057249ba971c6eb0d561dd4971554f806a46a2aa6d22104e9552e2e792f2aa93114c28784eaaa8f1cc428a84ec9ad735ac6b3850f1ae9358e2908d62aa8b142c2888d649ac714542938d629ad7142428d8d6aaa871bac38d554180ae05e4a8e553f8e7a117c27d553d81ca4732a9dc4910d12010c22655398d0a1a343f555378b7a143c319412d825a02b401442e785ce0be486d55358b7a539aa99c5bd068554c628a872d12c620842c585910c664f74274496392c2258c47b891d09d21624319552f8b9202140a48186aa5b051c30d81acaa573cbc84f82af228554a616982808dab1b543f8552780861a24248844aa0df41cc81b876120dd54960a38582aa47))) (q (q (ReplayFast.packedGroup 6 0x7a29f9c53527e55d0e7369001042a4052ba0c1190246032c28284eaab330facacc573f843655e2b9ec405081240b2b9dc1d503a60ed2b9cc0452cdd5cde229850708e55cd602f820aae671a3c34692d4ae63114c06b87310ed923ee47d888303755cbe347871ca50314d494054a58a12035ca5252c38cb21c726dac61d26b6061496185ff010a195c6da572d83365cb2961d2c326b55ca60479728875f1bc41d7572d87a2583ab95d41f20e95ca61998122a6bf18742ff935f23a55c9e2ff81b0ae4b199438e537388a64dcab91c3c710314a160309284ae431e2c39056458c1659129dac61127695c7e2a68122a7e34fc426d571d8a9a1372b8dc3070219533e2a694ceae3312b429a84dea99f0ccc9ad94cf02455c5e34181e0a64f4c9c206571589925b3440953f98a0e4fe2a04c4392a494c3ea9685c9028e54940cc8197088a00a49879408ae27168c301543b860e50eab88c309060e2a9ab87c5310c7d4ee69dc8918ae1b066cb07570b87ae5c2638b84deae0f182c31a476d8eda21442775495862657222ecc709017e1764a4a57058c2220642f184c8ae070c6420656dd87d65b72b80c3dd07c6325ab7fd5252c62051c0218184ab630ff4ad856e989525ba2b7ec3e7189d5bee0698ce4adf31f3496e56f782b60e3c0c556f38ba6051c21f81872a4a109cb7956f587a606aa8b2c4590a764592b79d1d32a59525630883c929295bc630892ca960f03440698b06addf211c4315633862658ca25bc6fb096d5bb618e840cadd71c9c96e56e98a1a13aaa0bc51f0952505ab73c3d3035d5b9630b9640adc70d842d94a8b8e061c1c54552eb8b864baab70c591254d5b7e28f810eadbb0f9c62a53b791d625449db56db87f23112b6cc3f918f15b5e13d82ceadab0c54b69c33b20695b464308856ad9f0fcc63c56cd885a1eb4afa53078ff21ff469351f787e6311241bc837260d0ede8fb83b6acc31844b3048918392014444856cbad96323418c8bd6ad970c041848c0a8d6317fc0d9446388c61ac2a03c50b01ae501ab64c74d2d465b1e0cc8602ad23193cb4855fd8cce198c21595fc896b10ac25a92b2ad8b097c8d6826892bf06642fd815b2c4e58d44af92b2abe319742148663085657c2b61d41f20d95b06281877d09f95afe0ad8374ad7b0ae439056bb80aa03a2b5cc37506da1f241a854b1812252c29f0c04927c15ade0378e6c909b04e442656b5808a48fab59c6510ca6202ab58c12f06a15abe23085b2ad5b0814103806323b15aae2e192eb26ee5732b54c48b1d22112ab53c7072d4b0c5405f8f36ad4702d4143525388ba494ab50c6f105095a7e0e781d305915a760ea83472451133e1ea87208997132c2eb84ceac37586c4ab534f89124d3ab4dc19b2d3320141dd569781a20c2c08556958d1e1bbc38d56938de21c6ab48c6590e355a3e3788286ad1b01140a654fd9cda53f481d568b901e4672ae1c59f0b420dc2a63c5a10b3e0dccb1394c6955b570c1fb83fd15595a2602a8096ad0f412c7ef816d1ccd5a16161872082bf0db41ba815f06a15a0e130964d04d15a060a89426acff1f34416459b8b36180a2c3c68d0d1e161ab3ec6530cc21c6ab3dc5092a0159e63489218acef0f44b3ac839215159ce19a8839083d59c613d83baacdf1a5491f5399a7320fdc1ff8c64a7334e64699566d87da2dca367c73f0d9d59ae2308502acd3186c30156678c52116492954fb87e6313aa63c1ff00514e661f98c90884b1094a7d46cf91a2531c2fe84b30d9e4e62b32c3d50355343e687806f156559863fe9660acc71c3c33644e38b3e138a005d4e5001559861e39494acbf1c2405f84cca8e7054ca39565d81c6070ab2dd30319494f4625093d1093d5966347947aacaf1c2489151cf8a3610bc8e78632acab13fc28184590abd594e3469651aa86526c38d564f8c5620148fb83baac9b016410654c592a223ac30887092989592e29195009593146c56456218b925882b24c3ff18a10e261c4832f2609591e2df86092c8b4cb4b21d2ef298559060cd83d3036156661f183dd1a0d2e76acc8b9d175158fe398940710a21daab1ec5250e62501c4289380a80f1cc4a5245d98bb2501ab1dc143029600a2b1cc7031029385e85293ff220d38366fc8e0d0eb6385ab1bc199036158d621485690b6558ce383876aac6354942e493772c414f562d093d4ac5f11842ab5169a2d245c42638f40ac5b0564033562b8bde18040d65629833212d405b562783aa07441b945a58b4a15ac1a88372ac4b0fac1ef8b7a973b0f745ce516589461274344844e874b44948b283a522fd2b4e29285210a162b4aa97d5252c4254bc9bb499582b6023c1c7818c9327264c4ca8028830f05640408186ac47021403c9384ac43051c90554918382070c2f894908f8f1f343e3834eabd3172c29b863eabaf1cb4285876aab5b14fc31f859d0b4213f42ff81c4a8db1834a364b9d87b20f7c5ce4d9781f2365aa50c611294151de2dc9476a55316e495448e38b72238aad2c3972bd1565637895d6ab270f94aca555987fe5692aa9d5ad2b2535ae6b18d6aaa8b1454aa2548f845a5562a45c6f12aa54ffe145948a8acb523ca4044578c3a4ffa094c565025110962128456ac3318acb0c55cb8d26572aa43c057290d54f625a953ca137010484d561f815e09fa9c9c61d2725) (ReplayFast.packedGroup 6 0x3b29dcc5bd08a64ee29bbce9126ed5aae3098e912d55584e34287eca08b584cb9e9044b02b1f0441658138d121132c08c4bf08d610caa8cc6852a1f0a2438e47b38ae21ecc92d54e587420ea480e527786ca49da933c6590dc11abe65d9625195510de357820b00c616ca0efc4112075071e93381de827f03ec77640bbaa1e5464158829b1e01002e2b881c70cfe108ca7281e1001602ec21b813ea9cb15c4a72888a9bbf00c46ef8074815702ac94380d910ce2292c07c1f9000a09d2a38c60103894c261be9470825b170498440898246047c0d881ab011201f409656a987aa53620cec19d038956b629f95aca8270624a098184aa5f5884a928693028e186c2e481852d521c92a4ec5c92de64c3ca975133828e5272439d133208510de4398436b01b085411390deb01760249e8855eb01317442e6855eb00f12cc28158058032007c07658038eb61d848d158018e5a5faa6efcddf03b95ffe29180bf2fb25ff6a8b810aaff709c491181f6aff3490416781e8afef4fa404788ad04bd5fd6bfa915b0eb24562bfac75d0eb64652b84c61d095a14ccb8451cdae5a186c2b3862d032a4794a6c935b2c760f5406d84b1239a5f7430157f3809e00b407b8074912719d40e4843311aa224abf8d493008a490491f82cf0ca25dfe0578286aa57145cb4a4f07801e03b22c6d52b1e0d11de2c6859308ed05ae2e0859302d611da2d5c185031a05142d385ab02b25dfabf7c62d032a5122bf6c14503555fae478895d27415fa61c59318adc3257447887352dc22082322c5cd0c895f9e2ea87eeafcb01040f7403380660302bf1c2292a9d0b7e02982df03f15f8684e90af043a41fabefc195038154aebef952b053e0a847a4552bafbe3cdc155952aafbf0ab415782a31e5d3c1ebef8f071e060ac4a954f07854e3c1abefd0a51e1e0a9485b5419a3b25062beec6f905015f6e18e86f2afb318242918624afaf24e44a188f1123a18941a185d70b1213a2beac5670ad61ee2bafc5292ebd5f4e0ca83d103614e8627784ed0b224e82be8c34706be00a40f18262ab5b038cad685ed0be213f4be7c5af038923ee1c593128bb7145c07889150bb623eabe6c805104d5f2e0cd9272af9300b433884c72f8f11b421957c5857a59e2be1c3992ab55f062aa9386af7f17344198640a7ef1f0441893f6af7b1bc493757bb831a105cbb5c05904860822bb0c15b2c4f1f141c99626aeb71b4c36392e0ae47349c3968d2281e323c40789760ad472204bad88f70b1213ba47dc6250686175c47d56958c161892accc0d301e223c441687272ed5554e3059722929b1edc2e3894c973b56645ce54798b6e51e22b9c5b70ae54f963e493e489a7134cb4a546d8b7251b20c3c5d3030d2dde5bb95528df71becb5152fb8b824bea2b7c4670add49c60da9270a5775cec95d56158c225852b97d72f09b55ee625786fcaf6f1e943dc53cb86361adc0868477019611442c893cb0a0523ee2c688fa8bb7176c31248fb81a623ec27645e581a6145c3128915105e03c447887270bc95ed636687f0af6754ec021844d0d261fc2bd8c5292a655ebe0cd83d329755b661f183e718b95416aac96d91a19250628b80d30b7a248c22989152a0a23c44a057ad8a2a5252bd5c6db0fe55ea635b86309e0f0aa478357a7922a1892bd2c027002a0532b46c12f2d194bc697891b4af474f8c13457a18d1622b2977d2ef02e15e7e34687b8ad3b0d24b4e579d8ff220627d2cedd02063e92bcdc56d0ad60d3abccc8310f824cbc3f586db07395e5e4189278af2b2474b835793895a59aabc8c06d2f21591629691e8827716fcb22406b80d604ec0b8579186fe05d2b89c8090e725c4abc7c01d004610a407484fcaf1b16fcb8357138c5212b4299971326e95b8628496e090e3131c438578b8c0e336abc4c3f719fd34061f98d00adb75b6c64c53b58f5a4ed2bc3c4b1016d319e18e830718cd51262b49448af0b182c40c578399d2034c06b8a96af0314b41a1577fa3a6180abbed70719914a5e3059296aef712b427f56e783365b9abbcc7fd0c165c1c46cc8f9103121ce43988d88ae7181c2b957238ffa1c14b91544b86220f24206531b895a512a2c1c629263511162228582aeef0fcc1f78c40aeeb0fe45e953d381a64f4abb9c3f918a95dc68bf880f232d4ed621693b4aedf1c9c3b557698b5a019a2f2d7690bc95db646a892c8bcb145c2f2576181a65daa379c4ad0a5e5d8426f87270de55dae2f297698b2613babb3c3150edd5d9630e871905a61a5c270576380e211dabb0c4ad0a5e5032bafc06f0219541644080f111ee2454a8284eaaa7f18a4a9f9300a7b3145c3048633122a03c447893d8a60319b48ee9300a7b312a406993d8aebb06ec2f285db11e224549b4575b910203c447b89152a0d50fe2568533287d54de2a0943e8d631ac426d53b98a1e4ee4a9b4ec19d82430c10a90f2ae631444b9857598e6a31d2babc45f0b654f7e0a381848b3f167c9ef48f5885a21c609b85748bc31474919872d0952114c47a930b0bc221c23e5c7cb10515cc617f9730aeab066c4875753a002084480a540b8b92502c2c1844500515d36ba6904eaea3175c27455cb808e572a0ffc1ff00cd5d3e1579034ae9b40ec205905aae97143c3939748a6ef160c9bb8584ae93114ca9989152e8f23c49eb5745808a)) (q (ReplayFast.packedGroup 6 0xa7414881f1021501de1078127053a1b9c14881cb03e209bc17582ed00ee042e70e8eed049a3b9a03bc67b084601440e6892b125a24bc91b864d108a235442d95890ac66044b4c843500ee01d40a983410f761c1c25d85bb0272042c434886d11e204a427685dd084a165a0e6c67b0d79072637f98a082db1a7423680310cf6224c0e487072a99049e0b6901b29ee407c66681f11fda1bfc1448127039a092cc4d41cda04e19ec23381e903d6003402280411dd6193c3458fd91cae131c811857124b6234c43d902715ee088c801820b06aa0d7c0e6901895ef2f8c2c08be682db53dc66681f11fda0a241bc901d03d207ac02280410d163f6472b91d1204608dc0b68af6a03b07c47f686ff024e07c47f69839203a0a9c80b94f7049a33341bc937ab073083ca7b901f0cf607c47f686ff051262ecc1e98370472395cc1c8eeaa4b700ec92d54f783e23fb4667c28923ad33360f88fed051233348eb901e999b07c47f698b531763334125824f2046395c236842d317a62a47754ccdb17607c47f68289199a60f48114ccd83e23fb41449745316a395c0f88fed0512481480f846d1fb23bac26381e92472409c2b88ccf199a1864a7b58bd9fb2395c80d818502da2c4ac5dc6ff313562d637f98b5313562e602081e8b16b07c47f6988f8512426a0f8c297055e3baa0bec05702fa025a093c28924725214a41820f0056012402098b9311e62d4c1e8239049662ec8128fdf20be629483696872022072c05484230d3a014403b8855246e2114ac4812706aa07c482058bb853a3f6480f90232036400c23697c902da014446e885d00ed62e610782891dca4e8477c8ef31c3a60f411c824b0cf63bdc7748eef08da1a74028816d00ee215c42e88d5118610cc38386bab14362847788eeb05363be2c5bc57120c11ae634e86b8b16b399c14e8e56abdf0104af751a5ad6246940d658b38b5a1faac58c7eb0f8a1efc1a758afb15e3fb4155901cb15f0a6414a8ff4b15b60f43f658ab8cc21ee2c54c289115a19bc3488289307a00b402281e9041e08e4c1c829d20da417cc5290110d3a014435e892d125e235442d8433017e01d2c1cd0252046407c80197c908da1a74c1c58a784961fb2c52d06d08da417ac51d02305324152c50d8a1204a0a6482b58a185620a7480e576daeda3bac1458ee6aedb0a841478fec8d7f5db435f589f8cc21c8ac4ec4670131626e9d0988fb11e0aa414e9016b11f40941479034a7433bb477c82911dd52596047988e88ef11dc09648839106259444088f701a61cb49d054298ba21f141c89428b133149466e539ba73606b2c46d88d28d953de02494f6b12f4e0c2d952518f8a175499a92510fdd62561c587cd06e9624e0a385c90315623e2ea988eae83114c2549740b1230cbc047811889df114c28984ee89d71f0427584ed08a21c9c2d985f92ba5597e254965eb02f605ca20588f87360632b13c6070c1633c29e2c1572c4e055c0e180e5278a18b495095db2565534630b94d0b11b23f447893f8b1170ca420b58898f824e92c43c2fb082d49ee3e0927ab10b0c5c08658838f8220cc9d2588190821734320587f80820612a97d6210fba54bac3ec64f0d421ee43f553478ba24d1ac17c3d1305d5aa630e96a8b0f74f540c658798c3a06549f381acb0ef4c3cb799630b0eb13d43a558738c3a5902c38c61d2e4e13825b0d87107e60fd45b0587196b20ffc5fc580fa9ba5382be3c1d503a20db2b4cc6752f8d3b060d0969892271a7c37482ed301d21f691b889d10fa192c489489b9136420c1118ec09137075c1178ec08d7307e444d86b89f7f144c7df87811f773eec7e14fbf9f9a3efc2368e4ea23b3b348cf846d23213eee724846d1f753a5e88e846d1d2d3c260188f08b0df1a1438d479792621e5aad7d2952b5e1fc2c36c7c50726175499a87ef0d0e5edabcdd79b23561ea43015619ac3228d29e2c159278961ae99c8634b0d3156c2c0855cb0cf0f6c609586587a60ceac31cb8b078a2deac30c4b101d9617ea4b80c6b0bb15ac1a855a382ae070a0c4c15b06ea06340c480592b45616e18d8bde94ff17dc05b430d861a300418a8a7e861b0c341878abeb0b302c407658579dda03dc72c58558c22597ab80d70130a62e3c1ed8b6cb0a70f641f08b6e947318ac51c585182b2254ac26d84d1fdd37d6157867d1be9613e14e908aa587193c961584da02e0a54776584b98be2dc41f78c5898af0ea4174835d18ad61263ca833a986f1cbc39a8c36b08f04dcc22c5c12611610e30b91e6a7ff5f7487f88268d471a8c352847d251b171c22650b78dc21f14946509fa13e52349ff9102a13f427c85b8291212161063bd8930b07f051c0d5568bad164682840c22b043e4202c1ec24f242159c601481a32ce160ee3e6929b238e20a2be1d7c30d0e50c2078c51901e160e6bb686bcad1305fcb4443b783360ec41db58378582426ab44c03f04ae0444b445277a4ee5ab2c1ac67d055e553ac19c72d0a321fe49c08939254f23c44ae92a70b222082c18c38d0f8a0dc2c17c61729b160b60ad8370ae1f1854b87582b87164c12c14c5210c49609e32786a70f721fc2bcad79512b160962de851b2cc2608e47c9500b0434e24336581f80ca0822c0ec5cd256124c649888012ba5606e419955cb033173c9b85817afd62452b9ed47d26a2) (q (ReplayFast.packedGroup 6 0x22041c687e3105a053406a8e351c8e39442b889f89103197400e82090cc6008c14385170cce009c1ba8353105a035471e8e431c7639041ac82ed025226ba416c9df1352506c4e6416785ae03d44e08015003a05f404c9517106a27dc0dd85170f82197432a85a1105a059c3f9888113061b843bc8e63133f01bc03689b09307545c3e08835105a059c2d087f30cc619744c1488193ee145c331865d1102260e36d87489103260407a8015003a026432e86550dc225e43bc80711cc5059e16b89c1003a009c1c6816701ea13be00e8023135905f6a8b88350f8220b4a8b87c10c561744b1a82d701ea53cc2e88427002a10a4a2286d9072e05f425041bbaf560b5c07a95170f82576451689f7138206ec41a88290c0213bc50883ed13b113be011801d02c603b40e241bb906a1f040dd8727105906ee4cf898302a2064c06981bb110224fc47b9817071a13bc51e85d128ae50a43f98a5113661acc28c9340b02f267c1f78a10a39f16dc8e7568193ee198c32e87510e5a1d142ad9198aa2f545c503561983265a02526ca4d2d3228ea16bc2d712d526b607697de85af5864a8b8a070cc60e7c01189c1050e005432e801d302e0cd4b4c9673071a0e5c106809d12fa272c4f982d71359605e33187c1106a19743a4882cac3357644f855f3884e10ac30e95f2abf72454b3d551787ea0fdc1f8898d26062732529c61114a550c60a989e49383586433395fb1382109c32a95250f7250c4a8b83ef07e2269a916c42b0ad2069c91657fd8f721fb2b0cd5fb2bb20fbc4cc815707e25862afdc9c10baa57644fb8023003a57ec4b88a0b2bb650644cc80eb2b6557ee1cc89c1073e199c01395172bf6056c3e2864caa2f008c00e81572a2d57ee00a802700460074afd8992afcb20d4c0a49c1abb227044f857ababb24aac4f857918e5a2522badc833107a296ab81c5cd0c5a15a430b8195256220ccafe56638a9e514a2a4c5cd107a1522aecd5d907be598ab4cc55328a524261c08908a8bf517c838566387b62782aecc3dd13220f6496b89e4ab13173441992b0ab070e04b81556d900a5126313861703365122aa6c7c1274a4b7441894f2aa2f03b40e15507af760dd2a7bc0d11c6d50e632e801d287153d612a97e48177576405d5461906a106aa1cc32f041150663e2862d02c658d29e8c137254127061cc89c0a74317e42f985b2a65317a42f586a4a5f35ff43195239aa2e5d7a451cd4f0e6231e2160c2c124711c5638a966284f310044518278a59b48bc96c494988a610bc4a451e98e421bac38e864f0d1e4b6c3a451e1808a07b28e8d8a31ded409e07c8e1c9e0f00347835023923a5a5280fd1e1050619841a7501d8196070a80dc22521bd400e39692a69fdb145439698169fb3084c89c4c278f8a0e446134ef3b0ea41da744d447068533363e6838d106a13b44144c3dac3e21ca61bc06927a130b61c5940e985710bc9664c29811a1b762e886dc984f173441e97aa96cb171c9054af7a5563062545c50b0e061fe4bce872d15134a9c4a745e78bce5282320ca890c82610c616464195124aac60c864116ca30f45448af718521854bdf464195122a2c3208c2a95172a2457b8c290c2a14c4543c63f0b4246da320ca892556306457b8c290c8230dc2728a8730ce309a543c6150c4e06848de88050b4e05843019861038119069558c19151230dc543831d15ee30a430a87510b9a190431f8531151630aa61bca8915ee30a4617c5cd25e52bde54492ab183230bc3818c37199a2d94ad68c2b0a16304c398830915ee1dac49d89512c2a52dc6134ccd951230bc381875109721c849558c1920ea20cc61ec3eb186130de5448c2f0e061d4425c872125563064543831d2da52bde28580cb2c7e304a544cc3725562a22545cc132ada0cec57b9036951347bc3a893430e4230f45448c19151630fe1848c1295172a2c3a896d2987b185ca308c19187a4ca44198c3e987b4d0c8f78c1b18320c743a887210e065b4a61bd3bd18412bde2728c370e6230f24a2c5c125f121fe069851308a6054443f812c926353d4a41492b83a2073c13048d3928a5062449c7c50b65063e0c783be84930dcc124958290d3403c1168fea8d871f0c36187f2908b04dc0d547bb8cb61f3c326c35106e1177601896988b2f007401381672c69158e2e387f289db1f042e8975b0fe512ee872822921ad10d68408e88884b151c26f44238f826054a1c882886831f04498955a85e317ec0d842ef807e0532137c5bf03e3054cbc84183830605ec2d941cd838607042d8860110510726103958b040a197400684a48273148c8f441298b7e01b4181851701aa0434434886d11e2246ca834127826e4c2203bc1f1024e0a7403b8ee68217173431f407780ee049c14e8ccf1de501de093829d03e23b9c03b8127053a3bdc093829d0dfe0a24c1e93a080ef07c4093810b00ee11b40e48127053a0a4477698371c3901de093829d05223bb403b81c9024e04a414e8289027207a4c1b81eb001a387432782091dd205b6111816c82730a7417482f105de3ba477d95631da101de093829d03e201dc0188ee702720a741268e1c82730a741488eec80ef07c40938291053a01dc7768ee70d3a04e203bc127053a0a447768077024e0a74094813984723ba2094c1f1024e042e14e8ee680ef083c03b816d024e) (ReplayFast.packedGroup 6 0x6e40b3898d2a9a5c0c50f41b9920a06e427786330b2e28b4aa6897b131b28b44f092b707c228524bdca2d034227dc254897b2a9a296c99d81c1130e278406585bf2a8e4f74a7f497b938228d419a883f298118ce48284ef0b2e18cc4fb81670a1225ecafc896292f71cd44e74633920a06e4277859713ee26342848609296e4cec4bd80cb0b7e18cc48a88f12fd6552439689f913a9263628486090e6a52dc0658881afd65e9a2cbc167143a165caa68a488b2f059c50e92b713ae0fec50744ef8372241427785971102275c0b38a1d07fe53cc52489418f824b72440c905037213bc2cb816713ee182428489411102189448a88f1280e273a440c905037213bc44089858f8253cc96e49419102165c0b38a21254a28bca7996f907c63292440c5971102296c1ff89da910327dc28486090b2e2204312891511e2501c4f048818cce1954331865d13ee26244a04597934226744fb8881134e165c398898c910336044d04597910227dc4ce89a10c561f0451e8509084e10a4ba497d713361d9c2e886b30b2e024425048818cc619744d089f7133a059c4cb87492df236ea277c1b9120a059c4fb9699146e22042778985132e295c51389a6930b27dc0b3890503725a6451b8881133e26124d2c233045a39ca4cfca572d3226945248a3f2a662454478899f2a9126961ff89ca930b5a6450e8a1b0b7a59ec48a88f12a92035c4e744efad3213bc4d289bd2e9229444c249bdad32295c4de49a5ad322692440d699146e059c4fb872709de22044d2c99d2e92266a440c8810cc619744c2881f0e9d26164e08a4891035a6451b89f70e4e5a6444084272a4a18244c2891511e24fe44f94985a6d25a544c248818ea2220447889152cf651042de8a4c91031c9cb4c93f9294a2752277ca1d143616f49fc88f12bf506e6482816713ee25ac277888103721c9c4d285db132d26964e0872713ee145c2ed899d134a269c3fc89628373198c333865d0caa06e44d28a2314ae297c4a0c3ff13b906e64e681b9132e295c4d341b98c16291452b8a4913c238d41fc8a1528ae28fc2de894103724f6271ac3e71469295e3e088312f99291628b8a250f8220c4acc89151c69273628b8a452d2a0ff41ff83eb122a23c4528941713a62734a2b89d494a30ffc4eb4a458ff2145c4ce8963144f1cd44c649638c1212a44b192a7104224542c586328ee71dd43b98f5d01f24562440ca570c5e156c00e802301d627dc4b5851702ce198c32a871b14a2289c3e0880511023f1472189a1148a18242f24e43947a5bac2ed4a3d933a1c0c4d24a278caa198c38d862f0ab6007401180eb13ee145c5138a3d10864d647e480d31341295e317855b003a008c07589f712d6145c0b386630cba2944952874514ae034c4ce89a11b77269c6c0c9891349295e28b95e11f8d294632a86630e36287451189971442034c3818fc4947b297c421968114ad289e52288432d0229224d8c5d1094126b652489a987ca283a4c4c6092a6124164828a3d12d524164c4890493271cd44d64989803a28f401189a901d627dc5168015004e19744408dbb2bb608347b88a511362264c0f989890736289a4d8c9f7145a2944440801d147a008c075865d0cc60fe44d8874f1b022852528c98d139a0ff44d889e0944f0d6c7ba488181a622024d4ca2d147a262e011801d02ae03b49ce490592fa27dc28b8a2d084e009c2df898b14a218744d889050b8e4b544ef941924d604dc7218343135228fc50683e5144d390e1e896a9273d26a648c887728622512482c98b145a28f400e802313e626a44fb8453145a262c31097b1136218742df97d3120a285450583e91399241648c8877122a054c096890506fa1584515490582a60df448287bd14692946528861d145a195433198730e3a57da4d6c72d13b5262e00e8a3d004603ac4fb8517145a18bc00a89b1135a0264c39898b0aba5044721498b8a2e262c0698e3700de26f651f83ff13a9262e4cd898b00de398c736883f0f2a26641888e58935b198c51689b114a218740cd801d147a008c07589f7002a10ac2b4865530e6390c06989ad2b6626f4301871d1efa01dc1d88f77055a48647b74e438a2e269c4d0898b0e5a5f5c40e89a49c831cb43de88209c6b54ac5114a518a8a514a51ec9b3145b059c4f449f9ad32276a4efc6192bb927661cc841e93831f0441893a4936761ccb0549b1900a18ac2158569033650924d7c06d310926b60a880d30a2e5a8cbae49a981da4c724cfc0d713c1260e1c5967293030e2cc1d4979a22a441414f9092910303544c645e78ffa188425485e68c87190c5378a4e905b0a3c77e42d78ad210a42e48a3883775734a4295f482fb49340b1947082cf57644f889f705ae06ec28b80f513825eac1cf8427002a198c011865d003a05f404c882d1302059c4bc8071050e03b4104897b01aa0c0c7248e3d1c7638fc2ae82ed0f263efa0b3c82d02ce0b5c07a89c1002a00740be809913ee06ec28b95172f560e7c33180230cba0a1c4bd898301aa0834440482d873e5eac4e082d72a2e06ec0be8167105a03d400a801d013220d44fb85170cba260c10695a50aba41aa4c1c3970f82199c013864c9103008c00e80ed0cc61974ad2855d0e923e6c7ca82ed1f8d20b63e0862b2c6a171c07a8015003a02644fb8517084e009c011899f01da))))) (q (q (q (ReplayFast.packedGroup 6 0x1c82276c801100617e4315815b0726175499a84ed06824f8c35292509c6b15b4c2e4df58e06586cb0a4ddd91a60dd26ddc5fb0bd606b215fc2bf123d2d4e5ec83fd16a536061cf91f285bf122c9c7421d843a0b7a459c21d2dde0b7a44bc8b3112d15a62b58569286d359e3ba95429acb1a040f04c57847a5682613c2db2afd2d3612981ee85bf1a7416f4b438cee085c34e86ba95ab119c04f4ac78d0a1e143704a6d85c25cfa52dc6a114b50bbe0bf82ee94b715ac2b486852865294e3bb88998dd61d22433c79509f5013e02780fd00e9166e2fb85670bd64fc422445998b32166a06cc89910ce0362528c28d1e9129365268a511e3e0a6c7974a5185620a748814a4d9e6e441c14c9142948b291415082a9051e4252522ca451e1e0a2c7944a4585220a8c7804a4385420aa46ee4a3d8c9e19443a34a378a5214b46b34a338ace59a2517c01d004603a2516c61d27e128a651485250a422b1a514cac50a5a359225fc4bf1ea64624261918e89ef18a42d184f70c0512fe25f919709823d9a25fc4bf098e3d72513c0af01d1288e30e84de94431d1c9479288943f33c42178cd4943b49b413b463983ea488c31c4a198dd20bb450c4a1b8dd20bb40548a19aaf2488c13a49dbaeda61324e9c1a1285d25c60b3853d8a7a4e1a4b3c967145e274c185897092cf259c4ed830712e5259e184831d12cd0bce3c094a881570bcc0554039ae02612a005c0390015285601a8df4932f0c2c4cb4683807a1a0a190c611064106e62e081b88273182409c4a1382b66252508c5c32d55283e1e8841a941b19ecc084a0b87c6614a504c7c12f8527e615097e293ef18248e745a58ada16924c6c0231319278615e924493bb182452949d7858a5c824eac0691e11273e33f925a931710ac4c549c3abe2059a25bc9c302cd0ebe15f83ae816b02d425b494d8c3225324e6d5e302cd26f6af28166936b48f432c926e93671864a0549adaf8e48a22f0c6230bc1257e2fa895e93531bdcb6449a18a324f4a4cfc5bf28e52676285963e932f0354b1e456f897215ba035c5bb00d5264e2b495fc91db0694b2745a58b4e1692306c60d11d92636010942c93175e3c0b349878b7e4cb24c2c3eb2b6125fe41a87c12f8657fc4e589c7084525ee327865b0f861b242b1c5630f7111c667985b9085e23b423881370d6e4fac5f74807900e4f924b7c61d0c36113a341c683283a07724b6d0750ea641c2482c2a305523b9a222c619088922a64548905214208748614905842e08448a848a9a1e6436c11490828f6719fc3d94883910622a48e2823304623a2a454c8831d0e435c11a90e49107220c454821b043a3ab2454c8831d36088c89c48838432088410f8ea2897712ec44197e10432088485144bb915212ec112822d21b922a683f907d04664212441c211042e3f62427ceb1042a42ca41dc62d0c06169c0df470b8ca262aa372c50915a912965358a6d169a14945a142b783a6003c01180af0949067eb0f819e83830adcb0f81c08c6f4194263905c86bb19f4aaa43218a1a597a172d06f05ca1d5c3ad906c85cb40d43a9903283830adc0cfc1c1033e09fa15bc3cf056e1d34ab581d3001e008c25242bb82c65ae215bc2b7057e0f3c15d828905ca1b94a568321206e3f6c7f790350c6e221491b924903be40aa190c403064241cc7ff8fe10c6e084444588b320ee1044826835b07050c86201832104221c2c7728fdf306a1d5c91d43218d3e100c7fe875706ba0c8410c8ff308224002190c321115207da1aec35506ba0d2c7f8470b8d3e084401c81d9110a221c91b88ab03ee0c841aa875706960d7482046e585ca100c80990051fae3ba47f590110c6e1b943ab867d111e221c42788ab0e160c8425c84c70452089c805900f2a4e3952172c83b20260b94802483b85ba0bdc81b4643a082409462b90108c7b41dc835875520e918ce8de85b125b915de28a97d72f5913bebe581aa8373144c2bb416782ce13bc4c8416782ce27c495581b882cf06e40b383eb0c665624512463387d606e431989f70c7a1d444c28a068c7b189caed8427002a0074bad9279130e296c2a49663184e292451f89b5013a141c1c0807310fe25d42aa863d149e3aea319c1b902ce0f8c50483eb2ada28520dcc1b913f5165e28c888289df06e44fd859709de18cc3218751140e20ccbdf85ef2bd5190e31985cd2eb64ac2319d703103e18cc2e6941913ee198c32e898b0c861d443a2883b07ca284a41dc31d002a0074c1989a9268602643968e6910760f944bf483b80de0f9450646438c2e479c4ff46338b9a50640b3896f12da620c1f289748b2f13bc2cb92ab30861734a0c816713ee198c32e865512e228645058a2f0a3228cca2487f7100a28d43a28e410e5a258449f881d183261cc514871b0e0641ca2cbc1b902ce287c0d084ef0046007407681c089df06e427789fb02ce173497985970c66190c51a98831431190e32a86630b9a4bccbe0871b13ee109c32e883b10821d1452d8a5f2946190ca5a8703231918ce524883b1451165e2e694192556282c1fd89d289df06e40b389f709de165c25c86330b9a5f04a0c970328925b949b887f7137614144c992a71272241465283fb13b52416aeb9633187d18ce0b381b909de287c95b83e51421165e2cb8a1f1366290a2cbc81f0b9a4bcca0c89ac89df) (ReplayFast.packedGroup 6 0x4592645c159031932263b090629903322c6448d7f0e5e3202645cc8b1b1d322639a872d191149be32f86650e9149b63e095392ba13f5eb2a855a8f973f5c3e5526bafba20aa934c38d106a107c197815ea4b70e4c3e297e6a4a30244b06524584da3402920c1032055086610c84baa477035c9b952298d161a543f852238a06059a811d02312b1450e28a97eaa27f1f0441751178a5a2072852d14f08da3a9a84fc31d2649212648e978c8bbf4c2c2ef8848a12b1cb43fc86110e0612a495388e9129e5c526c6d0951b1a1cc464a50958e5e56aa05ac0b50c0513de03085a30c0613dcc2c508b83a6522416489b6a03708241ba48838976220c02092409fe7332c791cc451bdb0fec64c49258a3654ca0abc03f0235048607181c302ae038c6f685411e46047c0e181630b621684492877f0ef64ad46d48333299a0482794c5bf30d53c8e6f680e30a822494791812106661dec3bf81c30b4216c40b1815725693c8e4928013003637b40718541023e0ccc3bf81c30b62058c0ab903d013937b60718541066a047a492c0e30a8213fc49285ff2f9d25e62e4817f26ed0a2e4bc8ded05260a2a6f6cded2169385e1ca93e89c0f014434e94aa9b5310ac6d442318bda17c405b42198432385c7038231227e084487442318426406a10cd0b3214e08c410c8e811c0e422270bce171d6208947534e17845650826f6c979051a4282145d115051645026f3c429085613ec0b34de5a13e37946f3828d054e42526f3d0a50536422a6f2d09f291a0ab470b4dad885210ac0b385411b5a13ea6d8c59d316536b68fd943509f936a62148ff302cd29468a1939916e60fd45e34a4d949a37b46d682991bc929365268de7054a36a2526c28f051a36c2148ca4d05223c8c1478a509e470a4488b82a51e510a4615382a905223c8a90ed7532075473e0f4804102313fce2a084fc94833fcc520497f92fe2bfa8e2c5d525fa056c95089353061450e9cc8ba49483290484e502583d25d148834d0180ee4092482cd01120a3ff41508ef89a033fbcba78eec948b2914680513984fe587c05981c4a227010493f94830fd94406020823d03d14266140827f0ca24872498c93125a941263e2932306e93f6614582a11e593c7e7ec90a68ee31bac3b892829a03340478f82af309d3c7e78182971e3d406680c8c4307e2310280cc3f507f6325a7f9d1131fe5401e1fb8c549fe7423c14890b09fb3442414a8f3a9de7457c1578f3a97cb145c5f24c0f9e26429c1479098981b194432993670509301e11f921097f319441404a41948244025fac2fb021203f47d242a385f6543415182a11ecd2f66611831515512f4e83a84132069105e0df841697a3066c1dd4869ab42470a110c22110d2401a110c2212092084c7fd4221842e08847f94b618a5a511c8da4a838a5a1dba53ed73929ea1fb20dfc32314fa06fc5e78b6116aa4adc5ed83fb15052d861918bcf14fa0ffc541c83517dd2a061da926907750aee15d8a830a422a0215dc52d0a46301a0dfc1bf06460aea5abd4e51fb20e8c80c42bb97ba2f3c1f683f317b60aec5aa4b538a5a51aa53ec1bf07aa106a0afc15f26ad0aeea56816303860aec3dd923c83931f0441441bf86520cac191840f082a07241c6958931022d4c45c85f1037e0584a4894ad0bde173432294dd262e4aec826926b3162194c32d85370dc122e65ab8bd117a60fc45ec41c9882a103c19181c9117229f45b08bf38f8220a4542c5ef0c0206c253ed2a517de0ffc5aa48b986462f3a0e4c323179e1054207832906560c8c45c973b25ea52dc95b81c914fa0fec6078c0d150a14b480a906b05ee3bca53ecca514fa2fcc5fa852d0e5e3bcc83548b9864622e41c68b5796ae0fd41f68bf496af2fc41fd8bf8917310540e68323071a562c45c4b5396ae2d4c5e848b986462f3c20a840f0512100c82d901505d20bdc17a902920ee3e0415c82b52ad641d48008efd073e22e4c1a5107810a0612857c6190b8e4b52851d0af045608c485150afa272089c85750f38c1658542909404a1cb023c19797f704be1a2c13350dd866a5c7a86dc0e32fbd435e06f81952691430e29092fea12720141df4d01948a429488382951e6d00e6b8080391a020fb41fc8b9e9a0334045c848ed850223b414144f989f20712842c5d10f8220c49a5507f872e4f8c3f6507dabea4a2c975506f8b82239443b93b308e510ce33d80370865413605780ec9c6f04040848e36a08340c473181031de940f61ce92bea02719dc11791a8a01f1ba417682749bb7193c6ed500b84460bb44484a198152085414a8a18912300b4448447d8d1211f494685b28deb1bd426f4ff18c3a4d327f0c0771df2409414a8ffc9fbf18642c14fdb8b8e16ca31bc6371de90b1e34882c711591936a2d977716f10dfe57f8bcf06fe31020afc801100a1f340af967f0d56082400c81650c993f66a72903c9faf200440192c929a93efe290982329413dd63818d589ee308041ba4f49ae661c6a784c42902ce26f4517873f0a0526064c0967e9dcb60148e34e9b91f2204a728c5a11ca24c8a509c6890d0e4b524c0c38b1426260494d841f025e563c0c240118022026a47dc15b11f53a2e1ec8c429d0f0f6c1f08c969ce75c44546831d18a1394634387f289db18acbb095db09d9391e02281ee9c871a44a6b45f9ae5e)) (q (ReplayFast.packedGroup 6 0x5ee095817b029956ceba281aaab63081410380172b8d49ae8e4926a94af295c935557faf062dd27edc5671fb545ee8bd90b5055e3d129e6c6f727994a563da9294a75b4eb4abf55af8cb661f24c6c98d2f5e0a1a4bdc97b0fd956ae3169896ab4f4e0c0e1474f8c9e1d3a9d6c10902063d121b9c391275903264a58372818b2184001c0c500060322acec7c50739555e9a89556ab3300b403a557f9c4e55f60838e629057065c0a645638fda20ac3e088010ac555e604d809f0baa6142915c89d122529b653682e1245555d623385588897119c225555581ea03a292ec29524b9525ea4b9554aadb00f4ab6554fa4ba525caa7556da4065c5a92ec03524b9545e02a9516a67f125c99f551d82fe5472aacc02f2b2e404a99fc779267d5536a9094fea79f1dd49e7436786ce16ca562cac5146f148c51b4ad18c9e0822372c6e515a155263a9957caa8f5354b68804eaa8b093444a5533842e2d0ca5e9834aa631a4416195eea9af0294a6b542ba8560322a6bc0fb29ad54ae43e888503b9548e144967881b3029410e805301b1545e089809aa67f1a8412a933ea9e7066ca514ac9a9460b22562cac50a422b22a74c5ed2e4d53960bf81aaa9af11a4260867501852b16568852715895356052959ca99f54145c88b7107f62ee258ccb1906fa328aa5ac4f523c53566b658bff1ab20c1463954abb0da4dcaa22c6512d6902862e880a0a84345dca108f4a8df31be4bbf4d69aa8a35a428e8d729b0f361c39794449b0f361c3988c90957b52acad380d101ae2af2a55ca79175e03545b854a5852a3d2aa51c6f129431bec4608286a92304cc30145e78326179aa29c6112f39485e5d68703176d364e1fb83eb1a4930ce6198d9329d235e27bad217184d30ee7ba8d3e9867514c61d87031865523638287091af5190e03b8642a90757d426b8724a8ef194c330871ca8e71be44055471851213848ff989aa8bb01dc839539780de17044728877272d516e03b90569feb0a847fa5399a0ae4e647fa545785120ceaa29c7050e1235daa24d733273d511e10d9088a88b1cb46415437b17207a40228184a84f194cc4f507d87fe3112549ca930e0a1c1c6a14a939aba1c246a04a139a7210bc6a049a187ee3462124c39902b61f14616986d04924cd24b0c3ff1525184e30985cd20fa284c3f848f78b2e1cb4a1389a10b2a23dc4b093a2a86350c4a19c72f0e5a31baa18d7591a954776b918d1c95174774545542f882a416a9cbd397128950b6a168c510e5a312aa16c72f0e6a339a2efc5c10f7a177a84ac50b2129177e39684530bbd1f263e48349268950a664c83f11955471641f91c4948f0cac5234f718f9e3dc236ad6dd0daa2e3227cc62d09f11b460f286d0a84b07941694da982ce038c6d489c2a4a7159c929962f0b65506e007941aa2871cb48a15421898e4612a0ec31106262b62a0dc4b127e12a2ea3183ba92c714244b147b38c222a2a3cbc8310f2d00ee01d87b292bf05fc4af508b839e422a0efc40f03bd0bce08a82f285e317ac17843bf900a0efa809c02f202510ce26384329ca316c47284a0d80622832504c835141127e633b89f8931b005c4c6473b8e761cdc39f81670cd94c5608a9314a60353e4be844eb8c5613aa97fc65b304d1a8e32786a2a5134bfcbd147738eee1dca1a0c83106811e5e6f38796876f0f4c1db5223ac12533a4afc18112bd226e034889aa04f189c9a1970f11a503f6a2e985701fa409a64ad325192a0f6c69b520d834a12c498041bba3ae06ea8b2c54d24191ce639c827d22c915f6254857ca3b310a421592229bbb160c4854d89ad9a58e20c7d1dd031e19b2366c5c70f6e1b343f54a398b7a18d24a3c5c70f6e5ed236ac3e916d515f6283939082930e4c2e385671472056c3e0862b24f25be41b8837525120d2403291d9011e5bdc0a481a30daa15f44a346d58b8e1f041ba85670c56476436a87411bb9324e6c48c92a83360148df527f834218b493f541780da0e040ba54118e7e574a93fc7c524fd502e2b3894d0c3250168ee9820a7131f0c97691dd271150062c1880923ba4bb4bab4c8d8f8a171c2b38c8d06e14c961f49324a7cb1f142e383912b5d37763e285c70ace0e4493e8ddc8243575409053dd8ace5ccc9184c8d86ee0e4493b430187020c042064c0b994a32340f98c0a99b3145466c53d989fa059a9e9c52729294a0e3819282a7671c44a91539fa45e1c72310c621280106760ce8120a6430ffc62d4d0787560dc25b6c3e916d931769908d0707b63172991c3e526454c861f09320a7330abc778538f8bf60712900c6d90ba248029c3c3910e8549fe93f931c96db100c1f2955916d94de63e2982ca6e747641b9536795324d2e1f78a72a683056403c818ca3b316cc8ec981ea65b4de43b7532792ba4e8a992c3df18d14c8e1ef8c96a6430f64635530b87c2315297fc1d1039e097a5afcbc9177a2d7c5dd92fd8d6e51da97ac7192ae91b4632786d12d05238e229850711c548ee288923aa5ab1854298934ca5930df49939308a56b4c8481d52b1a5ba16c49ce43bf83420efa784c42b1e114ab69569706a517196c94544ed89da20aa94dd2e1105505ae4a2852b02d54a2e3308748a503038c94052898d521aac2d987e906e94a0e290876a8a2701bc289810ca4ff13dc2d9516589661bf26bfc5d30122) (q (ReplayFast.packedGroup 6 0x152c5604437886e364e1e98d92a71b185c31392eb2906069c9ee52419cb240cc1178fee9ddf61d4172487f87fa326221bc0732556214441e87e70fb2185c0858c19062a03d42e6862710fe1c8496193430a620f5c0cd81ad2a164e7c07a91c307360cfcc2b8bdf12225cd46de843690ff185c0858c19062a03d419d903515261c1443f93430a6235845db8d4d1a760e6c077874b2bda1adc601487f95261c145db887f16792326390854b153921fe9a185310a9634ec6a6887f15812146955861700e620f431388c9032a2a1c8db863b0b4e16c477783d318324e3492088511ac1490698192411a160fec63b524187a6214460c4eef91923976955807319964c0ca144d0d9cba4904777447188e256446864985930a3582464d2ab0c2e364c085807307a630644649609255601cc41e854b13ae564ab04d2ab107a61929cfca9d16fa32f4660887f16214e36966938d273d23266c992ab00e620f446454498ace5122464c5cd07a6306446492f30e42564e549904a91930f4c60c88c91539517684a8bae9b274aac6c4c0731b1126166c98bb688e326142384d8996fa2ca665583f71995232e59483f715cd232618a902a918f47eca5b48518e0a412a238d593172104b638189511b124dc2039c12d23de232c30b8851107a189c41985cd096e33f4502810b19ae4bcc282853f19c633ac30887030952114c2388b1f00e62e340ca81ad026e183486b8cf288e35174238407399fa338c38183dd1976066c1e98c250e420c4c6e68e67206a02d40398fe117de475c12798a4825b232c30b8851107a0f044198cfd15560c74b04819526ca042c58f8505025a32ecb1f88c71192254443b961519c64d0c27b8cd7035a611c654563fa6ca2c7cb76837d260632a2096d365163e0f041e992b7184a32a40a9837d081a231c46488eb12a221dc2ec812d19c64d0c66b5609919620cc5c683dd1976214441988cb155620f430b819b07a658249a18b6919ae33acb1f8b1f23865b62b1fd35d0371582667e8c250e0a2aac67195eb8e4202fc77c44f78b9a5c3c0ca81630f8a13dc0e2537191d62544b8240b5876202d2078c0f112712db630b8b698a62042a465c851107a0f042e695eb16da4dc4979853f11962da495b960896d30facafd48cb87ca329495b88ca96cf2d9c3d98b6896db57ac5b6963da56e58d61f4961387ca31025b6cb6d2386584ab17c72d0a322072b0dc70328a5584e1e0883d10a257ac1e988cb0b9a185cb06960b07d62d8c57087052e1e57a439095e516fd58363fc960b07d62d8c5c187050e5a146440e8939127623c44ae895110425e742c89750ac170fac539560987ca57f227bc6170c4e4d0c0d684f71fb65cf227bc06109ee119432c865b10154c8e9819322abd70f7caf555fd993a1ecc64f55fb97061ecc5c055f999621ecc657531fa63e5852af5c3e918855176b1081470fba06126e7cb8907de32da687c3e918a1232e1f58b8890a3232c9b288cb3036214264ac5193001232e58e883d2bd63254afd8833107a4adc68783d31846185c31388cb2b5a30bc3a58d8d0e42373c1db945c9a1f0df465348cb8c2e042c28283d318460c4c95b83c1081a23244658877127e343c68b8adb02a604b46b893432bd235f46c696329a1f100c30b83d318460c4c95b95f9067639641f28d0eabf357a43a595f8abf720cc6ca92b707ca329264ac833192957e66c6833b206d57de14483d6abe3053c80e55ef87ca0f7c9818d04abd720cc428d5d719fd1c1e3838850abcb01bc73355e18b464dd2aebc3eb07d22dd2adbc83d19f5214691988512bad54763088cdaa96b04040838e1a9db3041476c4a878c2e2a1a9bec61726fa18fa14ec0771ccd0a5e14e8297052a3d928b9d1731dc604147e35097a2523cac1579096853b433414e8f10a02700bc117846f2b6e404a8b9c0ff01ee3d6276bd1731e4a03fc76b517381ee04147cd4eb78de20ae4a5a871c9ad33adc6b44d6b857a5ef26a9c38b012d0d9e3278d5286cb0d941b34ad78dca2b5a6a9c6590e45284e5098d528b5b16742d695388a0f35ac6b68d770a0e360a098c131069535a68bc8eb508da45ca6b1cd631ad13e86a8e95e11f41578e020923eaa830a3c7a246b18c3a1ac29ecc42908564f62a8ed51d1db53e867d080fb2281547679781011e89514600b94508d4700fca8e954126a2006402d8fdb0bea49ca2cdc49100861b842cd95410d45578608380f91f654eb69d68e9d1e5e04148a055dd8ba20dbaadfc05b0a0556e63469612a16f62bc7784f77855e3d2a353c6a72b7d36fe7bb8e5e8d4f1a9c6df8065216d438635590e1251d52d632786512b7208223bcc779296957662d8976886bb0d7402895b68d7f11b435f85dcabab119c2af54b58d4252d27bbcef101ee3dda536c75714d9574e04e895380ae254aae8c0412cdd1f7e00081f88fa71f4c3ef84852af157360289598a7ff1f04952832927fd519672f8ef1020a414a0f5c1eb03d21944a3252438bde490a9d8c5ef27614fee2f893faa16f018c85b4eaba9c23aaa8bec61d2e31438635595a90412005c93c874ca1574c5ca7050818c3a61cc755d6370e9939de876911505da45f2514c52b145110d673b843521c139de73b8215210242aa73bce7704263aaaae3c697009248fc19392189d6f3adc8ba846f1d653ade234846b1d6d) (ReplayFast.packedGroup 6 0x56c1c985a4831f03240dd9365031d0cee5c6820187ba32ea0c7c0c9031e06eeb6e8b8c831f08040c781bb00e6185c4b0934301920f045558cbb19c64c7cb1f4201907a032467e41bb8c2e032441e818f00e625849a1846707a61904390941d291a0f4c42096d2831f33fc064c33b019201cc042883d096a0f040c781bb0402552cc0c853f07be57e2100c7f923de552cb1898190a7e29fc9508137171233bc6698cb719be339c2b0860f28da064c47e41bb903e12dc0dd83f7197106ee8f7954b010a58c404780691786268c5af81372c45063e41e833b0192606429f8073022e552c04784b507a61c84c5c818f03760fac1e0890516cd06ee19d80c907a620f4aa598190a7e12d48f78c2307d61c1a0c7c07301920cecc0c8617033606b409b83d323de552c04296310a0a20f41e095b719de334c6108cdf0e12177a064c3eb107a03241e084b5150e0cec30b810b0a7e57ec5c440c9a64a2a1c40f833b107a12dc8f7861700e60f040cd83d30216045c29f81ad166203240c783e52bfa30820c7c07303360cec30b883d021606b401f853f022e2a1c1e987210c4e2b42064c073007e17341e9819b0c2e189c3e280c90ace06ec4eb809d0722184c3ed87b50f6e24ac130820111a60da40c74b3180e6066c19d8617107a042c0d6803f0a7e045c54383d30e42189c6118ad1958605342b680b531352b0e313856703762afe05a8a4481931f1401f935128de51f40a6809d004a15b4095839111a60322383cbbb17822ef45e483130e0d2a1e617833a94d34d6c2ff935f002628b225ac33b059a01ca1d5d8190226568a1b8c7c502b65d84950839314d212d40d383711c6a0eaa2d2c7c50fe216ccbea8ad10b4929fe6e78ca494f3173c3e293792d7238d48134a6980b21694c2843ab8c061ea4b58433b867629a20c4c07302f205fcbb087c503364d0c2e7937903120dd491383ab204e29fc9594a69903e1b523d9c19b0c2e06b219dd3650f660cecb1247b394d201cc30b8961277a57a49a183c11a1e0fa462487b3189529a6af7833bac7a0f4c55f83eb107a2104534963d07a60f045398b8914f22a1c5b6833b0e425a9a55fc3eb16c52a1e534883d2c7a0f4c1e08a7916da2e0253cd60d171129a6b1e95d693af015c02d91ea92c306544b0801d273525860ca939b28a2003400d80552b4d23f631088fc92ab20f459d483b8eb64cc237cc33b2d49175e28c929e859b5f7c0898a86852f57145224073859a0a5c8f792ab0c2e01cc41e83c10bae20cc08585050a7e178c37c8d6112aa3064549883a92ab0f4c69283f518ed1be62eb829723de01cc9558833107a185c08585050a7e0f042f185cd0c4e1be4381861110760f4c9838819129e165c4aa819527ba1d2c451907292ab184438193071032253c4788955212a0fd46374955a3de2ee46a78d3d247631e241dc6170c4e30641eb87210376066c6e646f98bae01cc9558cbe8bc7332465f84f7199632f46609433129113de6ab87f909ed177e308946d0c1a24042f18955103113a659f8b3d16662cd484a84e88baf30bc14b45979a4e346c8ee92a71a3913de6ab8cdb09ee351a274cb3f167a2ccc5988b372f222cd2190cccb09d214646604297906601cc955829706424c0c1e9883a86434aac0398a9d00e64aac41e8597198d0a5e4198d9300e64aac60c82970c2e20f41e08a930e42175c6ae8abf1a822ed44198d5f28a6256447783fd064232946a591c32bd22cecaf28d388baf20cc95580730b2e29e44b08ac28b2f4aac41e8073052e1c8460c8a932da913de3968a892c350a5e955829700e620f441985d7198e0f4c2e6970f0c2e042c282934306f2165c4eb84f71992332c9838b11198232f42ef8c988b2f2a741e986f9199626144658cc10b2e23de92f8b9e8b2f165cb0c8d1911ee06e40c8935c8df30f4c1bc940f08e1175e9558073107a331c955883d00e620cc30b810b0a0a1734b8786271996332454e8c190e0a0f5c0cd83c10df213a63fc87052866207449c893b11e225744a888212f3a16442eb860f09d2351a078ca69167e2cf45738b352c5e1cb40784b9199821fe4b17893912ba325472080d31721232e4658b3e93af173c9ed48518e0a0c545e9429790660a5a37cd4492da910de1fa8c74852f0a5c166c073107a4aac6634297886e1be461795ad107a4aac30b810b10a21f9c0398627059a04544eb81c32b46169c0b1839d04960c9460c83d711461d2c1db8296859b30bcad680f50c2e042c0ca862711461d2c16683d318321c849cf8e0d22ba3d9405a828f22510b3608c80db032a185c0d68c2f23ca12dc1eb93651b660e446c482cd008a5a44a5c4db3a6060e72166c617059a078c6c4d4f916d34e0c8db46f9907a4aac6c483d306761be214bc297212d1be64288437032a185c0d692ab1b1236cc03983d3107a1f9c3ee85cd0df21c849c68b69153a51f49a880ed01f936ce9b284369b13397421b483ba852332a37cc61702163bbcbef42cd832a0b3437d97df0df220ea557ca7915860ff455748a3a862228a21bd2ab086e0f4c6c448c98bf64a1221bc83d2556185c085843710a2173403983d729060e444648617033606b4ba2810b18324e7c3138db3067e14fc9798dcd9fc2373405a4db3ae8a306430b8627148a0edc521cdf9148636caa41c0732556533a9cfca930e0a)))) (q (q (ReplayFast.packedGroup 6 0x4e52090c541033a16bc0ae8120833b038c0de819c91ff174499948fda03e2a0247cc52120450eae29183aa91ef1cd409448efa85e40b2470d2e127561bdc37582ca918f18cc4638ec091b3142c80148a38ea2228a10dc21b14d90b5e364897a81b303e406c414985ae0522469c83527fd141e6b18506919703d45144891805a5352404c6712a9107fe0b281fe8e73202439c48838f7e4a5243fc629280121d60b1927e90830084906483da80636d20a4d761029120ee1118e068f871f0c97f47d180e640b23dbc20f11051db61118890872b0e548724707827235ea37cc30b15051886ac5820502c24e72309cd8d19263652307d06f1231179e19a883f13b1086610382188bc70a244ed96a11209176620989da85470a242dc891f05463bcca8645b99e3e3f6460745a587be497a2cbc7ad210915861be95c08ab31eb421b44f783a6513c49b44e98c0e1c1446c91b8896f182c95644378c1610da25ac83121fe295a239d4412a425722238c61d1bb9114eb2e85af250110debca88168813171c94e90ae8757182405f92f886e35f6447c97d90a46245c47585d8867f158430788de8643182caa9851528d50c363058b532aa50b7e8148413202d0b3603b9074840316fc7df418f9e76063c8af41bba1fe49aa0c9c77521fe29120c7c4c7229d062610b8e8e825b3f8cc5b907881e301bcb6f40c9885a4e5a039c073303902d65ce847080e7189c1e080731082185c05a80c901e204b48f78189303660640478085075614142aa81170a7e58c40c78cc7037626141b484f70ac2064c6a28d4f0bce349a0c9c98509ee06ec0c992a1026e32fc38185df134106ee5d68bb917562ebc5d89791176d063e0cd83d318321c84c5c8a9314862afa0c4d1ef0c2e20cc4aa810b0a7e13a2096c83301e2063ca97818f3032173c07880b50c2e21040398627025a20f40c4855926ca0dc4a67419390fe2df20c4c12d031e60642e780b5108201cc31380950102125c2419365037611c2096c073031e606407882df0a0a02d442083c107a6306441e8a93025a14dc9b28189197e064c5518abb155e4f442ef419387a630645498cbf198e1c841e986f88313306454987211582355469d8d43085e02fc7a7412d816a21041e98c1901e220f454987210336063cc0c861700e6189c2ac8095061a0cfcc5c8df9157d03c606480b5108203c4aa58b1081e3032442080b501e2606c58840f1816a185c42080730b9a04b40c48e91268603c4b109525028e54b43ee84270332066c0cb94131366285c1f989d081e304b40db80c9016a210407888ca831304b405a884100e6063c0c48193028254140bc817f14f1064e4208189016a04b40c781b7254211c20c4c841016a20f4096818f198e01cc1e98c190312332cc0c85310402064a0c4d8190a62059c09681b7254203bc0c44201836e2e445574193b03214c40b385430a0a185c0348ac11462355469d8d4d062a16e4069872d08a61db464a86b711c224e460184730ed6022c03f842d0dfe4e14a0a92b2831f032405a8841162103c642080c9016a255409681b707a62db40788c18825b01cc42080b5019204b49b28b7c825b04b457340c99066063c8f780c9016a185c420807300d2189c1e08321107a042c2e68505022e14fc2048a11034e4f7425a9307059a12dc30884370e0620644a7895911e2165c47381930b4a34f46a785c10c4208049fc45a58a7e42541ff8c6e886f357c21b8d22896f346c1f98c6c859b185c085853f197e0b345da945d177112d605a861710820f4c5618c188813063c4208617107a042c29f8505064247bc05a83c10bc6331a190cc2f031f20cc190818f107a032405a8841153a32fc663870316520f4caf58c18864302d44208a9d10660c8405a8841081212d45dc88f7078202d44208321081212d45dc80c9031e2eb490b945312ae24fc4ac88ef212a2ebc29286170b8601cc748816907a6306418a98552b9257a4253872701324e9cadf44b59082032430b8073031e05a405a89612bd2332c65f909519811026420883d016a331a190c8330192063c1b4883d02d202d430b884100e60f045be8cbf12c2042caf48505198e1c0c1908c1907a64c1c6658cc1103250cc54443698c1e54720c7c169016a185c42080730c4e04b441985cd031e159c748894d2686026400d801d13ae1f443e292eb034e4e24238418f906601cc0b4812d107a02d44208a9d108202d46638ccb24c20f0442080b501920f4c5b68321183104b630b934312c103264208cc9016b185c03983c1019220f40c791ef016a20cc2e684b702164bcc282853f025a0da40429631081212d409b8ce30e06335c2ef8cf2896b2814b114409a3de0214b1884b700d235bc52c8d8f1af6362cb11860f085e16e409b857511fe5cda1b4c0c9016a20cc58f4201907637da096c4b723de01a41b48d7114ba2d446be9623011e04dc0a38c111b221adc95440b5831e47bc41e80c90c2e210403980690c4e0f0425a85a50c2620cc2e6810b25e6141408b853f016a4ddc09b81a727ba338c381812d206a21d4204816e816b05a45c680b507a6080205ac3c107ae1c840cd81ad026e00fc0a6856d016a626c61a8c3918621c0c2ef4641a6b629a42ff800d1459184e03982cd031d169641e80c9106633f225ac0c9106633fa1b4c8331b29063e419818e8377) (ReplayFast.packedGroup 6 0xf5455f973b034a53842f485eb262e46ac33387bf163e06fc19485d525666144c3d4ac3955e2b0a564c3ff15fd2b0e1fe9772882f06fc20b4ac1a5062a82557c1bf07aa5182556d0e91d1e08ac8444a7f8e063a6ca7f4a7b98860fe45bd4a7180fe322a4ecd425155d268e1098e808e0f5be4ab1931c8acb432c8b7822b1d8d129699593a2887f17544ec87ed0fde53d42cf441d900a068c1dd432b8c125e2a194c3d52fd90bce1f98bce837f06fc15dc32b07aa20fc20e4187828e10fc0c341bf87aa06fc1c68397094a1594b54832917ba2f6c9558be905760bcc1f88bee8acb12940df838d072e15945ed83ef16a915965f8977516b112962b28329094a4aac67b856506521294b548399071a0de458e89a3156634443838a7e93470e642b296a90652129458e8aa902723382194c39707320f540df83292cca5364b4f861b2f4a51f44d1803f2fe2569a4d1d66506520e5c1ea81bf134525ee41a93be894b1594b5483d5037e12944bd92ab19ea4aac1c68ca325562a945388cf914ef0fec6274a71b1320bca4bdc4a50aca5aa4955838d037e340c9558ab71a5e34ac292870312f634cc1fd8c6492f720d497381cd2fca49b4a549196894b1594b54838d06f212946528a71153225ec64e4a71871a0e64586497b92c21c1eaf88ac0894b1594b5483d512f61294538885307e21c1c56c4a718c16591442983f115551296b548399255612944bd838d07aa06fc1798a5187e22c7a179c835039a537cbf2841d2ad60bcc1d2497b8c160e5c1c681bf12f60e640df8a51165e0fec5814a5187aa214e0ca88350c434efc0d84565871a06fc2b28a510c42214c53883ef171529c65d383fd1a6d2946b32832907320f541788397071a06fc31587c113465fc4a4386a32bba047a310c6210aca599409b832907aa4aac1c681bf06f2107441a8ac314a229c41f88cf894e32e941fe8d3294a304dc1bc8b288c4306fc1c68399161a2c3c1f78ae08acb0e340df8565194a18845e483ef1a6918861c68ca525560e641bc8b1b0c4233d45688b888c430e64955838d16360e5c1ea83792fca20d40e485ef0c0206bcad48137171204ec60590148acb29449558399071a0f540df837914e229dc310861d15922b6c20a85651a0a2e6c1f98c5a8acb416c82183a10ac9188631088539a0a345c1fb8b9a8c4318845e283ef1a6118860a9862110a60ff453d4a77965a2bcc1fb8b5094e34aac1cc838d07aa06fc41a81c90bde1804b0781af026e29c453b8bc5191e0fe46894a7786f22d9a538cb25165a0fb45844a51a5560e641c683d5037e29c453b8aad108a2942556c41507aa2fca53bd2ab07320e341bc92b9083a20d43f48a77241604dc5568b7515872cec6514aad955a2b0c3059645027629ca556cb91161d29de53b8b0d19462de40a88853155929de1b48b6d14ee2b0e5618cb494ef59149a58a7707fa2ae25c8cae107ee2c7a538d2ab07320e341ea81bf2c1e06ac3008137159210540e48a5194a20de43058b9102762de4a3f964514e12e465b68b7595c62c9c1fb8b2096db51fc57f4ac987aa583c30085ff0bea06ac0df861d05e20e5cbb296b515920b4a429c5bf00da214c8da4b679716591c67040898c3a151c0444187830e474a56dd2d3293e0d2a561c3ef2cd924ae06589608acb51fc2b28c6a879f17fc2f884da844f49041138e53046a3fea108c211079e6034a2341bfa55606fa108c3cf1d02084474743cf9d4e603485341a5834a007c49541bf837e0e341e792a5170e328c1fe8cf894ff32944b08ab28c43345c6be813915b50f3e56181bf872e4c0c31094b7295e066c1e78a8114fe53040df82b5157e5a24ba14b5f9ece203c7b54a7f83360f3c20a883f14fe4aec2f781b094ff5aa41cb83cf0ca629fc0d54b3f826e04ea561c38d15852cc6a90928295872b0c5988b9b18b64a941ff8d16958318245604b3196622b0c9528b3f16a72dd41fd8bca967f0de4b329641026e18144c3d643130d2cc65618b3107322c92598cac3254a2cc41cc8af296630e641fe8b5094ff5ad453f4ac386f22b0c5989665026e2cee09d8b7896632b0c95283792cca04dc594c13b171a2b961fd8b6a95a3182c1fe8a8700da2aaa561c399161a0e645708399254a0ff458f4ac18a46579a55fc3cf035529d654783ff14e92aee0118017001e007c5444227a48208a41138e64945f28bc4e14aafae760b3c169827b04fa078c336894b1ee12a26b9d9670950f16fc0a88853298529fe16482d304fa1c6a49ac5bf02a24bbca6148e18ca2196447048f98a42430ca909694831723e4b0d4011926a481c008818a94f30aa48a04a6d8f5a12da534ca5916f529765bd8b7907e22e32008c019002129665b583f51719295e5728adf07ea2bd2521c3cf148d28c69908d1680e301c49e54a2d87f2310a514cb2f07e62c2a508caab07fe2a324ecd7392ba206124e8c65d0cc61d1c6f3419d81aa0672471d88d2b9e238a477c7e7122112163eb848483bf077c4774359a09e410c1ac901493671d4c8aa49a3afe204624d0ce331e8208dc7b149859cda40ec0818efc92f72a6c65b8bdd2c8a325a3a1c7430db60cc4b4186952432444c006820d2b492586036831b16c125560348b60925709ec54048ff8a524e5a440ca9b15560fd454641bd8ace3f7a0cec5170e6a22020aec45911fe)) (q (ReplayFast.packedGroup 6 0x20d4211485394ee309404f885318324d9455f4853906a260204fca6310a6027c20183d6813f23bc4298afb0b7e29dc6128a63182e26e44db83c1183220d461184370f5a2a3c934838d199a1fb404f841f048a4122547cc1714ee309460a83ef16c64b940e681311879298e531885307a2306453b8c25151e2b12531c85307a2298c60c4845908a24a2562cc1507c2304a535c1b530ed214e535936510a52b0e519947c956320e44c04a6b96c629ac60a83f91825214e4298afa94d72ac45358c19157f298c5b14a6b871a5182531c3e71825214e53b8c2514c64a945318853033623bc60c8abf183a06c48dc861d123624fc5354abf94c6214c178969b2df21bdc30d88ec94d7308cb7c872711de306cbcb8c21187e4a0a531ca6314d6305a531ca6310a52a3e96b8b6290a73054477885318322a3c2df91b9156b246443b8aae951f214c60c837d02a623bc2df8c1d0c362ad40ca81af026e2a3c0b94ab596c6214c559c3e318312abe4229308951f21dc48c8a8e90a72ac4557885316c52abe60a8aaf07de305a558ca7718492abe53b92a518492a5e3d693e4951f5c1c6114a7f8b6e181c53f4a77a89a298c60a83fb1825298e9818b62813f2f3404f8a7714c62bf47364a77a66e39b2320c61d0a9a4374a0d807925661902477cc1f15ee29dc1f588ee94ef307c30b807329b22d8a53ac61700e65362477cc252b12307a108c8ef042129ae1f98c1294d31eb4407932c94c3145c2df97eb25ed183e03797b10a52183a52ed1e524e1231603988c6907b036c47e47cf918a2334478891d2ad1197e29a93f325b6011c41e448f88fe123c2d9465d83a6518a231cec7042a43da101c7cf0cbe19743bf879122ca00a4101846294af378c70a822f1b49291ebfa9161233e1d948cc49b393661d7c3ac915c936726cc8a94a379bd2378a518ca31055a0aac77c4a319dce0ac47fe4a299e023c841168f26942312bc26f482d905a40a24ecc2b122bd25de7768ef1053e3b9a498d2c30d0a4942495d1d71261232e2ec90b6910362bca8990b6855f400483a82af1df9162e2c5932687ab04dc49a407187aa01c20dfc5bf29cd01c603881bf31151d9e28588d90e5a24e43b347bfa7660b4a044d5f301111eee21392db02cd106608c812309e603ca15dc2bb158a2a9220bd36715350c8e0f281e32d390aee51b88ca80e34aac20b82bb260601c45c54249adae252a038c1bf07aa291c15d80712606105c5c34071946201c415d841704920c8c9818b88864724ac15d930306462dac2df860b0c6a246c49f930314ce2e02191d30317190926518841705764c0cc398a6880e3105c15d930300e22bbc1248835178e2dcc3df83f5174901c620b8a3100e2106415d930306462bc457a8aeb15be1cbc53389391286257448e93a30b1653fa191c2bb07aa06fc3df87ba80e3106415d8a2926062bc457a8adf0e5e0c2c3fc852d12ee187430583d5037e5a540ce89151232248448d8aed12ba2394437893f095a1bcc52b93a30ed62ba4bd7858b0dfe01c42708add2b960c8c4ec441985764c0c1ea8a6108321efc44042498baa5fa412448cb919635b428f8d76882f105c50883ff189d290e1fa8c4e94531f141ea8a429423105c15d83d5083233e220bc41714220ffc6294a11882e28c467f47bf837e60ac19187c2882f284451887bf082e28a41fb83ff188528a662a83f31975105e30583d5157e105c09b806d12691efe51887bf1451290eb0781ab12be470a514c2bb07aa06fc3dd8a2907ee0ffc58147bb8f8a17540ad92a102821eeca8347bf85761f141ea81bf0f7e2b242ea815b0f860dd47b897ba8f7f0aec0df8a4330e628443e28a310c16297417d83230f862be45358b4f0f7e2c2c5a396950e06245c490891b2f5223ac4a8886f127e2d04a1e86f90ba2116403486b30fe24ed42504a5d94620aecc158b1e942328c450847c38f8a17540ad97e923860dd43e195a094630aec1ea8419837e20d420c832302bd238633188e093b3201c4ec492b85764c0c53942bba5560aea3dfcb47169e2c2c4cb8b4a86532114a3642bb8652328c19483d5037e0aec5238ca5155e1efc68b8ab318b64d945928a5d07ea34123dfc32907aa06fc15d8a47194a5aa455787bf146224acbef4a6786161cbc9414a5da96e24ae4958416946328c452e936516020fd45904a5da6762c32518d365164d1efe55a8a8f15621cbc9b28a670b7e53fc48d893f310e4a0a15dc32905762abc5188b9a85770ca415d8ca28b2b04dc9cb42bb86520f540df87bf057616545238ca48b2b29d4620852d0c1616fc31a891b127e246443b891512ba0fd4185872f07fe06749c093a3171e2e5c5ca85950c3a5ebc3798137128a2e4a15dc2bb194a29d452e8ae307fe2c0252ed481226661cc620852d06161cbc1ff8b99172a2cc4a2047bf86522abc6544329865229dc5578cf906530f543df96a9152e0ca45578cff14ba0fec56d8c7e952f0ca43df9365163929761fd8a968f7f0ca45618aaf16a50ca65618aaf07aa0ca456887bf14ba5aa456c83f107f6318456dc139082d2b661f883fb15211efe56885bf155e0f543df8aaa95a32b44194901895a32b0c5578b8d26ca2c7a194c32915a22b641fd8a8c95b32abc1948aab15a316fc1ea87bfae0e246443b826f082d0ca6561832915ca4ceca844329955e) (q (ReplayFast.packedGroup 6 0x16fcb83891910ee09bc5f5839700e2027c5078cb707e2009c67e87ad25ce4cba28dc51b196e0fcc6284423802a4d945c4964919fa27f4211451b8aaa4a9428d8cc68aab592467e453d9712146e1f38c50885700540e9944e884f12ecae887f087af2d14148437b802a17549a08185258206b2167c1cd19924d945c585d514020b3c213837b268210a467b851b07ad10a600a8073136e06ac0a291d2884f073466493651716051c95083d6859f005450082cf261e5884a92861b028e5bccb7f87e1242a25e49f5822717d90b3e167837b839a33249b28b8b07260f5a167c015039a33241678cfb0baa4d042138bed063240ac6e48dc706f6329c0ad91c30f8a4c4cbd985b319aa40bc35b8a1f20663384352865f08c9109e0e68cc926ca2e2c2ea899507af0f8c65342cf859e33dc1eb8bed27d60ccc0a384272e510f5e00a81cd1402083c214930f2c42549430d8a6b2de654b4b7f88950fc225e40cd8227065a0f5a214c015059e33dc2ea8a0119e210a4653815b0726470c95087c50a364d0498981372f66109c215451b802a056c6788a01072617548e192a10f8a4d049898117026e5ecc215d2b319aa4fd49c98ce088530734664936507c62e2a1e9c3d3013d109eb138cf10a0a154c2a68541288233546708ce9122a10bc9dc88f100d25d02167c55530310a5eb7a809e839b0e646299365171607341fc8ca6839b179c9508015039a2fb447d8cd519f61adc167931918a64d945c58071013e280409b814523a626dc67b8cf119aa4fd4b98829719c10b3e03c91c2852f4fcc67441cd811e0a5c8e181cc852f023c038832f1c2e059c456864f052e470c10642979c2e01c4197808f02ce017cc4841cd811e0cbcb62989082cf099cbd0825e81e35ec40379338813301c404f809908260aba013c3c7086d008eaa69282803b20a43e68038802b00544f889cb07c20fa41f389e5140e4b5c4c84015804e00743dd86630caa01c438f8015004603c4a1c832f13960a0c0f682cf082626ec89582e921f103c6013801d0f76198c32a80710e3e008c4e1409980e2241404f402782ce14f404c8027003a272c4de8da901e20ffc4cc40f1803a1eec331865500e20cd46d6872312e5026604c802702ce00744e589bd1b521504331865514aa28d44d38071013e0cd46d68a5f07e628943dd83d114921c8c28d9656813300744e589bd1b525a644cd83ff147d009e4e583e9003a272c4de8da907ce269a00ec01d13f625c40e6401d804e27c400e83e91395007650180270b7607342af829702ce10ac2148a3f12ea28d403785292a6a2484437801d2d82032cb8d89ca803b280c01385bb12ea07342af8a3f0a5254d4490886f122e254451a829700de262c00a801d0132059c2138ebf1d8614cc5278a491396190c18384c701e116ee0e686670cd61954418873b3029157e0b38427240107360e68297931625f20e6c1cd0c2e5efc0e6861700e6059c3148a2f032a53844c941cd93fe25ac0e685bb13f614b4bc08921123621bc49f87930dfe214c14b876b0abe1c9c8ec80cb2ebe27ca3c9c0272c0e259c14bc29713ea1c0c501429792d627ec0e685bb2f02246c49f852d084e2a0c3b586b30e4e379c8ec980b019625520e6c9fb12d6009c2df9781122e254414b96070abe1bfc3c98a2b063a07323c9ca030c87182c321429793ea280c4ee896b0b7e5e0448d893f124221bc48b89510a5a0a5c01384270e06190c515831d15061dac359872723b2032c0868c370399190e0b38629084e10ac4df87ad10261fdc3fe8a33033627a22afc167084e10ac30e9474852f25ac01389f113fe17444f985c70ba20c740e6898b002a007404c842700de14ac14b98091d7610bc4fa4297ac0e1bfc4fd852b00de0c740b3842b085246e45b0891b019624fcbb78502839b059c21584291476292c037852b236a2d8448d80cb127e140c9ec87270abe1dac37f960681d30264b43402780e2282407492ab0cc6199c0e6802710160a5c3c98339145e1b7cbf7861d0abd0a5e6f3877b13a1009e0e6801d004e01c4011801514125714074809f0cc6199c32a82970e3a0ce412288ef26060d4c32148ef941226e214bc7931399073650480e900e223bc14b87c1106a25ec97381cd0fe627341cb8338852f23bc0ca865500e2005490c8a0901d2262c0b386290856198c333880b14665e943dc81ab052e103c3f648ef803a009c0388023002a2824ae280e902ce18a421386630cce19544dc880b11de48b420784132bbe5ff24dcc071013e00740138023002a571403b86630caa20d4784871d20e923be038809f002a198c32a89b903da02ec477872294130f44038866300460a0cc0740e980e2198c01180e913870a0c4b9c071013e005432a9219148907360b38629032a264c0e684f52fc903a603881670c52198c21480230caa0074391871d0c3a50fc41f897301d20654a60899293730cc4517429780e2027c00a8663004e008c32a801d107e1c7416783d108260a5a4c5c1670c52576c9b2898a936f01cc9e0498b93ca26441fc89ca859f198c011828305a10a4614882cf013d26062db830c92e7059c4e1853327b123be0b38a2f0a66262a429c9cb12ce01c404f82fd05fe25ca168c2d10176027a41ec3d1295e20f4a5b409f813e4d945b18853182a29dc61289b713722acc211d5ff1412) (ReplayFast.packedGroup 6 0x83c102859f10d20e2c21a82ad0432213c14c882d0de24e2c96c871c9197195cb92482d9ce241ec10f908e855b20b415688cb1d5e084c74648cb84560854873482d91de232c10f882d2161232e465908691df39f4465c2b1109d21a691491e0909f387c77f821f1e0920f603895b28cd70e2ca72820b0432083c038883d2a62213c4348ddb0cd521a600a820b0716045c41e884f2a6201e411081d126be583a429c22d042e3c52427c83d043201c44984841841e3d1c7868f3f0526084c5148eb71e3120f6038809f071620f426744e589ca45ea41ec20b00e2426a20ec015083919aead0822089cb139415682b11e1515962b2866b045a08bc758466ba5d242ca1c5c20b081e086416f820b00e2103c107943701310dee00a80250bfa180492193b1022a011c01480b707625f72105c399041e01c4a1b820b00e2027c2c68219041e01c4961837b097621a4103437b8e424b0c498868529921b82105c015004a083c0389025043219ac04f81bf06f612ecb96930f0c3a29148ff89b509c2109408c8079010a4c44226817904163034c18437b843206fc012820f00e24094335801500e2027cb96930f0c3a29148ff84e1084a604c0a2837a843308641c58335260a4712361c4bb08221e6a105c64f0ca20a1400b820a887f37641eb4219866a20fc1078399087e17543618218905b0ab41588f049017005430e88408f6f119c37045a58b4a5b3c5dc41bf87a201c40df92d90de21edc04f83c110160b1c465480b80e251dc3db80d90c3a46940df92d90de2027c1e081ad032a232c60387bb86da176632682bf96f6310c1fc8c96837f0afc038809f037e17643db471d8baa1fc20dfc7bb00e2036430e83d105be475cb3c8b450d220b1c28689df001a0104133871d035a58ac37586ef032a136c2828071013e1bfc2119627101606fc65c9789171506fe4168959123a06fca208b16905b0f04bce95531975202e9d594ee8f771edc41a83d100e632d45218cf8877f52b495b834f077d0afe1e882be8f6f0f443db42a19bc636e41508dfa8f6f01c43db82df0546027a3dbc2df13c201c404f83af905a40ea16fc07128ee104c1d7979f315a0b7a2c3c01516d10b7e1d7807128ee5e7c20982df0de24b643f643af80e2036430c83af0b0e277c38e91d70de20b7a1d7c0d90c32104c038809f058e0ebc2e3973328921c743788a36875f0b1c1d782df88260bec038809f1dfa400414a82de8f273d8c8658295224d1cee71a949086bb00bc10a835c8e3f2ab4427821f13451b96372829329491b9685c82991e25199e33390b91e260ac486746678cce3ddc8c24667855a199a353d001052640a2352c0b32c1d199e1558f6689cb43141558f56899f28c49cc4395a0a60ac477a420188da1db20c3c6612bbe1ee206cc4cf00e2108ca0f8667206a133c33584230d4a1044038809f05fe03640c3839529ea08021cac0712d8508060388423283e19ac2678c072f4248441ca968715fd03662118071013e133ca0f86673136108c26780d900e2507c77c418780e2027c18a8073154a0f440c3820081b3108c3b286b300e2027c18a82ff099e19ac352941f0cce01cc1e082e520ca47ec06c8aa517b22a840c58835155503667be80730232473c88080932022155c27280d88d4b01c4b95466b899e02620c3c015004a0f045548aa1153660947df8a9f0b6e2a8c30d8147030e06b20cfc3d100e2067a100c07307822f645528aa11536080453241cd80e2027c0e683d100e6500c70b866997c22fa45f1982517b9199e17d8bd28cc70914353465f80e23f8404f450d858e61fcb3c43598caa0d6432f850d0a2e35da32fcad70cab2b4c32a85150a322b3a32acad3159a179e2968d7286b3360c37285231ae9009601289ed06b2279c2f3898f0b760fac5024643b0e6027a2f3c35913ce074c0ea83bf140a0fa44e345bb8336074c0ea90928a7b058cb2e435986b20f644f182cb07be28121acc3dd131d0d5e84f978085971f340e881d502c60dda140c78d05a107ce2dc809e83d30b2c6f2809e804b19940f481f30822195c2098071039e0744012871d0f0609843db89aa804b0054332802503d207cc20880130042195c33489ad082601c404f81d3039e0754520908d06ae278a0f9c0150cca00940f48281081e004c01086570cd226b40f989e28503073c0e88281243a26aa140c397083d07ce0e881d506b107a60f48071013e19940e981cf0cae1c7405d41e980e2027c0e981cf140207a419a948883d3538c4b48071013e271c17e81d3039e004c0e8801b078e09b486a909122060cc44d581f3042608544f191111aa63a4a074c53d03564c0c0748c5307da329a0e0c0710502070489c865900c60832074c071033e108c038809f0e0a005429e94d1032a4d94038809f2fbe52b406f91b700ba039c2d085af035a1874267855b0b7629148eb81e924321a2c1cb849b01d116ee2118413277e1d2c31e453d832a4d943168071013e146ca5691b7029a168430d892b28923f82190c321193d146e8ff97dd158609fa211c42319ea146c53a8b888847108c663853d18a2108c66383e12cb5157e32794f08aab145c18bc31700da3a22211c4230aaa01c428d8b892606065441e851b17123144b2d83ed196d155667d851b1712596c2aa883519fa0fec628455596362a9c28d8b892cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2413081c088af009406fc04501bd0ec61d88a4513161d3c45643b186ce47c20c9c33500e2009441c80df007e0114c0a8193024507063cd86c3107222e206dc33300e20f4419a9303032a07041d8813523ca00940d680db0052115c1b3820d0d7e178a3c9d01918a91afe19a8071134601041cb81230f0a099a06dc0db0461115e03883d12606070419a989a8763263c1a68a0f148900560128014866706548f280250c5a153430e935b06661f0c2d580db096202dc51983b12e150cce0ca935b004a15341998123007e037a199c02510a606549ad947d09721d4419a832d0666279c512845702ee1e1cafb92b7073a1e4c01f80470d7d1e4e01280de8d7f1e4c2b28a290d7e38cc74082951d3128a688f8f53052a430222bc32d0666115a512c32d06661e2c22bc457139606549ad89e71fc128861e88071039a27b42dc466b8cd618740ad91c307264a84989807928360ca22c1c1952c1d0a26144858287af0a241eb48c78512231a28dc2890a35287e144924a941f0a24a1348cb8512232a0d4c28903510c8e1449498813f0c8c04f465d8cba027a462c28911890926124809e8f7f1efc04f492b851224aa368c6d1013d2826a49809e91c3238404f41a5834a027a503cabb013d25c64b8809e80e301c404f436785120d9a3a1c2890e8512d614484b491fb0a2447e41bb851206ea0c9c2890325281614492c294070a24a2441eb851207aa500c2892b6127fe840809e93fb0a2461949fb851251da4fac289279d26364c6809e8e731ce404f494b9296027a499c933013d05de144817693e70a2484c48ed851223b24f8ca21013d17e614485f893db0a24b5049e985124b3238ac715013d279e144974493cb0a24bde49e3851260f24efc28925a12776144984893b70a24bee482d905a027a4e8d709013d2736bf8809e93970a24a1a49c7af5e027a4e1d6e7013d26f6144950a923f0a2448f49bbac82027a4dcc289284526d61448dd8935b0a2487f49ab851247ea4d3c289283d268e1448b4493370a24b0f4999851252124cac28923f922b614488ac93270a249024991851247fa4c7c28923f11c46388809e93170a248d742c38586027a0f1c1e3013d0b16162809e857b0af404f42b5856a027a15cc2b9013d09f613e809e83db0a240f6433785120cda19cc289067109fe144827e8e1f1c3c04f432d865a027a193c327013d1c5e38b809e8e430a24390472385121c8a142c28905090b4e169809e8e331c6404f41e583ca027a0f3c1e7013d0b26164809e864b0c9404f427b84f6027a1dfd28b077d160e30e917d0a6a12b42c186ed0bf1160e30e917d0a6a160c8f495e093070c441e1840c887f0a2421f497d9dda0a9c77c497ba46e48aa1ebc1eb07ad0a0e03891c90e6e0a0a4bcc6f7041516663e2859906e91f0e01287c2802b005486b4975802a29aa4b9c01514b90c8e00a83228cbb005432e4249802a0922073c01501cd25c600a8a8889ef005427b496b802a540a4b4c0152b55259e00a95a692ab005494d494b802a2a2a49bc015280924ce00a92f492630054a05487f802a21fa47dc01525d923be00a907e8f9700543e54715802a1c52469c01529990d0600a834090d30054c3d4853802a61e2427c0152705210600a9840905b005498047c3802a47323a0c01529391b8600a92888d9f0054a9f466d802a4c42335c015261d19a600a86ce8c8300549ea45ab802a58ea2ccc0151295143600a93e2834700540d14425802a49c206fc01501bd0e2e00a93e686f700543a0434f802a4d82194c01525650bce00a930c85bf005497042cf802a24ca163c01523a50ab600a8936843300548ef420b802a19b2014c015005107ce19a840f05bd07360388025058e2d149118397037d06a60d5950b23ae61c20d3c6c10651059e1cc8166830b01c40f94167802a082c0388219030a05040a2802527ce059c0d391d32c1e584439081a9065e2f741798b54835301c41c5809e834f17549a04167830a0864038809f034e005c0b3832f066a0b7c13f97451fc1059e0d38079002e061410c8071013e046413f805f02ce5d140e68a44834f069c10c81a9039b01c4286809f123e276a0d4c015035203640d38185004a4acc0a2821900e2027c0e69891015e291415688ac839b06a40d380d9296201cc10c820b00e2027c33482ce835300540d38185004a4acc0a384b1035252c432041a9830a06a40a28147043201c404f81bf084a1384909844d17f229120d3c015030a009495981a9034e05140a3814100e20cd406c82df06f612c4212859927e2045c2d54185835600540c28079220e0094988820b039908661e881ab07a25fb4899819b2e5a082c038809f028226dc33582fb065e0cd4a1b94e1043217bc2ea88d3268210ac1dc87c328ce0d3c329865b0f4e1c7492886e1023635fc28282cf17d2108c5f78be7285a11ca335c3d108420504bf6972d00e2027c41f85d50e424d041c5c58d052250dc2159890855b0054329864f011e4fa40a083352d620ab44c1940f298e5accc488291035247d2156d3e9011e0cd4038816727de624210cc071013e0b44a4483350e41082e038809f041e0864105838b0cd617541cc91c32682167c0c2820510d210d4156882d00e2027c21a82ab0526214c42092d90de2388c1158f20905b01c404f866b073217549a081852386) (ReplayFast.packedGroup 6 0x510c66040db81b657da0afc39705ae1d0a0a4d239124503a662180b1195601c465c80db02922c3c0b38a9b05fa0344bff8caf02be32cc2db80e882bf0e642ea8167004a051c0d6940927be504c03f866c81b706ec06d8172829316fc62180b1195632e4074c1b707fe32ec15f8835004a0f041c6935702be1fdc400880314da23ba058c0b103760f041f183e707ba1b546298c4318821f04bcb96f90c160f4c211872706261c142bb8c4b01d2067c57f82a323725164626814915190a8e48b891b12a224fc40a87690f5a1acc38e419faf2e108c18996f90e4e066c2df978d0046246c624893f0512260454640e9816206ec1ee83e718860f4c1f18c410daa5e5c211831318a60f041bc8393081a2bfc42488cc816306dc0b980e901621f0441886cd004a1f2a058c5c701d21f0401294d3002a067c15b80b0833f052c2b385ab12ce01844b440b19ce603a496b84230c360654316840300e654f4bef80b114665e6c40289df06020ccc151852d033e1eb4c3484df058a40c2199ce8718850c0621180730ab619541808a9b1972310c6588997195d0c0681f83a920410a8e1ec8a98833f0a8c305819e85470f04312891712a2205c0cfc3db18a503a60cf80e92645067e0748cbb07b63152074c19f01d24adc33540e9836e1fe40b982a326ca03a2151c61b0ace182c1e9862d07825e3448b895110320edc03b419f99fe4adc32640e987d22bfa06dc5c726ca4c0c0cf80e901b60a8c2df930320322592151c83f00e200941e08a9b192e310c17e83fb03be40ec65d884127d903a630d8025032a01c4316842301b2280c3e181ad01d22a6c4288cb8835b052c222419fa6062c3c57f83ed161905ce0dd830126ca0dc40b98b11161e4c0c5868a5107da25fa0b9d365032a18b40b9819f00e2036c06c935b0a360d9c32f81f3037e1044151419f82e60dc49b28341198632ac303819f0666048465f8cc12cf614242548915122e23c44a881f119964b5c0d681c3019615f427585d1197906b665583c10b425e643d681ac83e31ffcb708c44833f32ac211819f199607c465f845319823fb406597de83e31ffca7f891511b20fc4660853d1931067e0cf8caa835b205c664419fa5ae32641f68c4482e74c0c45c856106e24d941a0887f033e2a74665837126ca0d048dc891910ee07c45ef8cab02a60f0466484370f5a33249b28341032a0f048db94ad0b425e642118fbf197e18740d68137029a05cc4a28047007e0de49bd8cbc833f4d941a08561004a01c44b28cbb106a1f04bf2819f10524b9c16695af2a720b7a4b2c0710782067c8db807702625de4439883519fd22e62b08371196633cc66188352606067ca6f88728ac31584659930307e232822b0c37126ca0d042b0930310fd1586303837107820fc46558071237232e448b89510ac25e7243fc3c11932325c0388ca72ef215860cf807686e34c0c1b88e871d150dc664b83db18810d062db85bf162d0c060dd834107a60dc42b083d1199221fc66587c125ba4e94418872708460efc1808a9c90ff0f4479145618ac220eeb1a866a8c9b0f946534561a6ca0f043e093a5106219342118b1d194e0c4c2b0466ba61632a2326d3650f824b749d288310e4e108c18984730a5a19341dfd4b71356038c1df464d87822a642b08a6486e30f0465083d126ca0f4c6618cf1162e0df41f2978d117233ca1a0d2b703750c0618a852d08e506ee0128073170e19340dd830102b620ecafb819b0f8a17541c98d0706e21eb4b108b850cd629cc4b293412626470c9508b7f010a04dc19493f5068119ae0398b8703762df418083710f5a58845c2864d107657dc5c591b9123624fc4c543718c9a0c040ad87c5037620ecafb83931a0e17545be819b00e62e1c5c5860b004a19ac5398371170218744c78b850ace5494a04894d312610b45bf887f00d24ee45c1498f80e62e1c32681bb16fa0c0441d95f70336056c3e283931a0e19ac5398b8b078216dc8dc84b712361fe449f8981171919ae1c985d502b600943a0896526824c4c8e192a1170a2dfc042832913ee0d065c0866b2a2e5e1a008c7cd0c56056c01293f70baa0e4c1a0883127da1cdc92d92bf0ad200449b9498b8daa2606bcb96f908461c9c296949486032e2c0dd8b7d00e62e1c570978d123624fc49088cf122e254432687c50c160f0418084232b062d541c8883b2bee1c14bce8815171a1eb496e927b0e4e4f4c5bf483b83762df41e9883b16f50c065c581bb16fa01cc5c38ae12f1a248446785bf0c9a0f044c083d316f610dc3d6898b171a20c49c38b6b06022d524c5c1bb16fa0f4cb12498183762df432695f72f2e1b520ddc3d116f629643268073170e0f445bd8071171606ecbf48ab102ce2e14211898114e506ee0398b8715c216fc1e88b7b00e22e2c1e097790e0a108c41c8b6b0376443245cc921119e103418998891062108a429d2dd08461c9c88b483b87b62daa326c83b07a2193241dcb7916fa0f845b5479b8b125d1c49c464d8c9a2dea3a7c2ff06263112361caab2c162a7235fcbf51f4a03dc79943b1ada257321b3c1cf0c3a065406f81ac84c317fc0d641c18ede54841a1419391f63f6a0c2c67508da20ea06dc3d1066a065498181210666059c316807101b6146c0c983b108ae47945228367041a070419a8184838301c452284110f06)) (q (ReplayFast.packedGroup 6 0x5244a2806b019a033c4264595907201c400a8c5320b60f1c62191c92cee1c9c39f8a8d0bb6312a2c6c015254a20fc62a83fd18820e3420d4561802a3114b868c492dba1f042bb880508460a5448d893f0ac21c9c41741478aee108c1f38147123624fc1ee831d18a6310cb7c872713024e043218c48828f14b48da91b92d2a2c746788147254115de41887c1105215a600a8a848ac7005482d4541a82217f4418873f0a8254dc3cb85ad12d515862909632852b1824c1442618bda09820e4c2950391156614a954e8a7b5f1c2cc4011af2e00420c3c651030d0576314815c8a2b092c41e450faff213a2276d52903d10a2607f8288830b00c40c242cb8596265201ec03d2e2d0dc60e9837089d71c3c39c44e9a9120b22268c36328d10216042807909770b1c0d844b582fe1a8a238d58108e111ceb9d894a87831cf41e042d38b1a0b4a20fc41f0591114e07a8f06888b522420fc78b05a1104607a84112afd105e14889bd29111046bc18dd6881f47545838ade87e31c5c26e43ef9d723b3c4078eca827f015421540f981f204fc76881071ee504fe080813e86ef09b47318377051238fa137c1e305a509b6137826c87a712b438986ce87a30f444bb82a51fe90f464bb902d05563fba1e0c45f0d8a4eba1dfc9ed05790ede7ab82a71e650eb612d811106790dde1bb8bf51cc50ea66ce8d9b0c050dde5fa94b486e31a844bc43678f8a1c72199c6890b350c868298ef505563fe2180c39b0e390276233809c85af42fc2368e7e858b0b7c41742c1841e12ec488817f073908961128ea2857f17540a642a382060302150c8310f950a2608080fb1c4909be07f86be84db3e940848ed8840717a42d941f3ab2e46a20c5d0a3031608bc84e41df8f4e5ac20e4c0350391073670c875b1c290726054925d10c6217c901889d2352192413a41bf89b213420dec7cd06ed062e11a90a281f340c477a80f91ef102c62928422802320c49fb87c10c56175401284ed02b60e4c99a925b00221cdc3a085692955005600a807303162e1c05896fd198906ee46885fd282106de418873f2cfd06b665183e519f1067e0748c4e831701cc00a80b1198a065462792c702e70f8465140e987d233e206cc3df196902c600a807307a232d405894fb170d02c600a807307a232d49818c4f07da328a04cd2792db5005604c80d9002a02c4074818b037605cc31685670b8e186c7f9887502c60eb4646418b81620364074907d199503a605880d919921f0405880d9188a026454e80e903760054402860b0bca3304a0884230a5a0fe4b4a8c9912365be449f8727103a0f4a074c0b101b2026454e801519920f4c9b28b110b7e5c1c48d893f13821f04429409981b200540588073078233241e9819b0132332c3fc819f037603a4211884303161c142748cbf198618742e38dd3140641d20cfc0990162036400a92b71fe503a606c80b1002a332404c8ccb0c16066c1e983c101d2330c2db91b9122e1b044a8979d0dfe1c2465f935b11ea5c72074c0d901620054664819b0132332c1fe8c990ff2182c1e980250782186ca9685c712562c449a485bf298612dc48b87ad12a2201c905979d026e050c37f8709130e0abc4828cbf06f2080c2d4893081b70fe464c40998132270400a4099802a0f4c04c81bb077e18ca04cc0d901620054664860b03360264a6191b9162254b466140998846036400a80b107a633243a78c4513be066c48d893f07f23264b7c872701324a0cae48cc3197e14540de8cc081b30f4400a4099884616dc66484730046145465f82891981005604c801501d202c48fb409981b2026403884b5107e005407483c101b616fc03b90292ef209b462940db87e625fa06cc01501d20fcc8034099802a06dc21180db035a06fc0cf80d90c3a02620d6c07107820e340ef8315082d02660388099059a333c4c884e0833f10440df841301b218740cf807081b7036430e807101b6104c20881bf033f06b404c40db80e2067c06c8167004a036c4fd81f3039a288415085b9002e003c00f80b3096251cc3368a330299036e038819f01b2059c211917d01b60cbc20780990582278c3f640db80e20054074841f071a036c58f83fd161906b66679470833f03640b3807101d2005441a926908460724300828901b60fbc58640db8b7e0fbc1908ca6802b036c0dd801502e504a62878129026e58acba58826825312a430686ff11c5036e0dd80e901620f0406d8071153a4d945888cc90b7e1ff409484230a5a3efc0b991b5096e32fc2e389190f5a53b42c0920b085a165465e412980e202c40dd8cc90ffa182c9b28b11153a00941e08c45033e32f436c81291fe61f044189085207a1eb419386691982145c06a9369122a245c478895110361bfc3cc879d0e4e1514a538cbe825302c40dd9365162216fc1e0812917be156493e4129816206ec9b28b11035a20c4b3f87270e7e04a466041ad8f8a06ec0b180b126ca2c4466588f702e6599c660419f816201c462281bb1992182c9b28b11153a248c48b892112a221bc0cf8163035a2f7c181901d2ebd06b60588cc9037601cc1e0839102fa332c94b8a9702e505f6418967f02fa493494c873f1dc9067e03880b11992182c491891910ee24544788529162232640a9826f278e2f7c1bc86db064e01c46228ff30da220c42b187270e7e) (q (ReplayFast.packedGroup 6 0x53e9b28015004a25cc1a08583197633ac6798ce32cf6245c360895119fe005401289730b060cac9b28341078a1ff4bc281ab10e23bc206cc57701b2610c67c40d98292610c06c4149802a4d9401392b70b0600944b9857702920d0419581470c6a246443b8aaf07d232a20a4d7c1256e15dc0d6414787d22c7a09cc8310f820a84c0a86512a721a543c084ec82530fe401340f187920f0c65c40cf860e009a04fc09f002a59d204fccc90b6e005401287c110621504660967b122e1b044a889c11956598419681ab025204dc65e859728f1004600880da80d70f9c013c027189e01ac9558c4480d7009c0678c4e804f009c0788c48804f04e462a806b188a009c54683df013d04e60358c45004e2a340788c49013e0f741ec8b6b25ae3102078c06b188a00542c18b6b2e1a0522013c02700e2311409c8c4301e20f6462040f18272310c0138071188a03c457f936507ba2daa078c1391886009c0388c4501e2313c07a814f08460a5c6238147189243cc62942978272310c0138071188a03c4627814f084614b42df834307ba2dac0b18195124221bc07a8e7304df5d7c06581c4829f1d440a78c4718a601bc0788c4f0a5216fc0b481391886009c0388c4513922714bc683c512325de421b88e510ee19e43d683dd16d609bc626817d0f5e4bec6248701085e30ac3078455121109be0788c4f01ea26fc216859a829f314c09c8c43004e01c462280f1189e03d40a38c492366245c4a896f10f5a0f7c8428c548273053c6208139256e2daa0a7c0f1189e053c0138071188a16fc00a8c53156a5e320afc727004504e6078830f189d03c60138071188a033e53a8b6b303a20cc2c640cd802a5382013c0f5027231240668c4f01e246cc49088cf02be2dac01380cf1885033606692ab188a0c4409c8c49017e03d400a8f2f3086515a066d2ab019a31120d4c015110104e609c8015035222020d9c417035504e607a8015139606cc30e8139189e01ac137891f13e6137c16989dd0ccd09be09c8c4f0366009c2ca8b6a827306cc00a970d027106ce00a8c490366009c0cd8b6b04de4f04627426f80d615820d9c0bf01ea0054621891f13e60b4c09c8c4f00d6148c62284e5078627747a5413984fe066400b89f3123e369c01284290c2e146c0d94027804e313c95b88c5305e310462a83e51889009e9b28aff034218b400a806b188a0c440138c55100a0b2c7608c4113960df45198c4d18a60f24ae0402780d63114188936515fe009c62497d92ffe248406588cf263a04e46204027a6ca2bfc0358c45004e1eb430e83110b7e068407a801504de108c14b8c4b0a2e0d0c49088cf10de04e4620931d01965d7c62385812e7a06aa14bc61d004a14ccb8983d3269909be0358c45062214b48da89151242246c467886f127e04e4620931d01965d7c8a18c472fb6312a093c3270e2a07a413784f6813f01ac6228c43013e315436a8c45256e584a04fc60900d63114621814f0b7e005431a891910ee027c5b592b72996049c620409f9886053c2df860900d6311431a891b127e20140cd8015004a15842bb842307c63104b7c872718a62f441dc8a07250609f41a3834905f60c645e7839111a6027c370414f80d6311400a802515fe4d945b585950ac231240788a8d12ea313414b813727ea311c04891c307c63102078c06b15fe4d94622830d16d5009e0788027188d03c607a806b188a14a4bd8806f1242233c43780f10622057c086813916d6032c62080cf263a310a078c06b188a5ec448c887711ca245c4a886c10a5216fc00a81ab026e2514c2280f128f2053c2c9815118820de41c08c4d16d61f145e784090f6a25340ca8c530c164b2c6218f7108e5009e07a8169004e0fc42ba402781ea01ac62285bf06220e246269291004e04dc6208c5307924b221c4c0151089009e2df814700d618745468c450ace17142c087ad18a60f2401384b718861fdc43a83888aeb2464bc68c52828f15d462684392812051a2bac59928aa0fc60358015035604dc57f85bf188a21dc48093091882051c2168439189a181c2ba4147828e15141f8414780d62bfc30e8a8d188a108c739852d236a245448d893f0de6312c2d4914318aa051c96b8b6a8b532a3406580d327762daa2cdca8d002a2bfc0d5813711fd05f600a8582819f2a340358c4526ca2bfc2df8311130604e41ef8379188231540be80cf084516660358c4526ca2dac0a4859580d61584321458d87d631520a3c06b028e31121c4cb6b061f01ac622830d87c631040a396dc82bf01ac622856102930f746214139988a0df420680cd8792314a035c01500e201ac5b5930326ca06546298583295a2bfc62485bf019a108ca7f891712a2554c62188fd056e2a02066c06b16d600542c18c4926ca2bfc9818c4100e220fc0af90a9179e04e4546406b82923154035858d019905262ca806a819f0c34629406b80d6310c0388015019e315441a905b078e314a067c06b019b0fdc621406b884601c49528c5500d62a340b38aff07fa16fc62083892e5a2f3c62494eb0e42269c18797a918a614840119065188e14eca16406b88464a9462a807107fa31041c68c530f8a0c5429689c9138a182c38287f92d2a245c48c891b12a221dc49f88132f3a2074bb387ad14d21cac39486b30ce60d9c2e385d115fe313462381510f5e) (ReplayFast.packedGroup 6 0xc1e8a082ab21410c0e88a954122810aee038829d80221c8213fc237134907f600a81b283d75bec5b980d5177d059e7cf8f9d0eb23e6a03bc07100ee104c440830303d601c40b3872083d701c403b8413099d059e03b841300e21e2c2674077882601dc3c582bb00e20cc40f54077882a059c13f81fd04720934127820f00ed07f620982812a4601c203bc071080601dc825829d20223404836835b00a21a741748383112e07f215dd8a100e109fe209883c82cf104c038827f02ce0cbc4da81ab060e42aa13fc3032916483c20a841300e20ce412681ab061a09fc0a089f3115a4994855427f84fe06ac4e58307215626b44cd8fd705760e5413f899b139626b415d8fd720c909fe30b827f136d0c36038836d09c630b4183c045025e5f2c4f9430388260bf403842b7a37a0adc42742fd8c3a583c13fd4e1033209fa15dc50506b2472c15d428392a6025a140c045035509be2ce85a100cd07c60d5960f007e0b1a0ddc61d097506de348804503d906be7b29183055643320cfc073099d048614084e881771bc434887228143272c4ed88c104fd026630b81b129c20664050401180224aac00880710132048400a80ba824300440388121033b26f414b415d937a06aa090c099002201c406cc0153141027e00a84ce813303640088399002201c4090833103d6026450089cb002a133caa88011066201c404f80150f1a1ddc3c384ff04420c845f28be882430044038815d013e005401382fd024205de0bb800f2f8905760088071027300541e84127a28e276479d40d9802201c404f802705fa005406c812102ee003c00f84ee824301c426781eb066240b477682b1206903664f9891f099d02ee05d98af12ee1e2ca8a40a1887e0c8a04cc011071a005441f841a8023027c06c8015308633140088b110b7e02645be81950242049c48c8877014232f40378139198250440db85ef1932054c95e8170827303640088b11013e028465e806f308633142948121024e2484437891511e23324305802701aa4ee4289857d272210b417e8cbf094e187438b84e08143009c04f80d9024206ec66080d510623e0406c809916fa04844e08cab3086331400890850f5a027c0dd8cc10a2e174441880f5002a0094c02920702ba02846618929026e061cbbf8139074902860dd87c1032a159c050830e82bb1eb40908127122e1b0406c809916fa610c6628195002a10b42b98cc30c3615fc0d7412181b202645be862d30863314013809f004a332c6648ff30c161f140b1819d1982048465e85d10db214e49579201091e0574021856d01cd048606c8027013e332cc218cc51992182c0ce8cc101322df40088ff302c60484490886f032a2c440f88cbf033e2f7c181826e83e314a430e853313a20bf4baf80cb26361dcc9a6419fb086004406c8ff30722009c04f8ccb198a3324305819d19820f041078b110a5202645be87c502422464472891512ba245c0ca862d13de27ac3a88015004a067c66185670c36251c9f287b504161eb491784b3298a180c19384eb28e60a420cfc06f0a521fe42df842f185627dc23c859108aa1ec43d787331041048606c9843198a004458885bf2ef9026606c802702420364013883107e60264655412781b2610c6628cc90c160044588809f12464da465e851703763302008c02701b24d945be801101b2009c9b28b7d02430ffc66540db8e6a298204fc121033e049c06c801503e2332c41b8cc501b6330c04f970d197d036e06c819f024e07c46658121004e0054012897316fa5e5c06d41f1804e067c06c81f107fe2df20f8c121004e067c06c92b71bd904860cf812701b20484be08cc4824303640cf8cab004e04841f98b7c8243067c09380d9002a00944b9858326ca04846618341197e330404f967b199607c448a41e58a124d520cfc127066a01c400a883f08420e5c1eb951e824f036454e812714e6009c00a93031532067c1fd8aaa833f065441c8620824f036454e801503ca2aac093802707e62a6a093c83903362014b0294bf07761f1c00f828281b3049c06c8577029305245554147845e3782093c5770daa033c0938379061a4d940cf8577004a1f140a38027060e0cac98e9345068e032c0738c29062e21b448d97b107d2335a18bc3e9062d0cae013857707b60c661f48cba860f051c18680d9002a033c09387c5060d0c5e58f975f19ad0c4667483c519610c3ec0280ed0356003c939430786f2058c0e18f71244e0dd48268405060e451c88d832704721b92183c307064e08e42224307852213a43c48c572759051e0938577004e051c1f48bee828f009c9b28381028d049e01383e9033e0c349b28127004e0c1c0b18577163e33fc2df97071242233c437944b13a2070c67180cb0a465d7cb8d831719ae01a436e8bee824f15dc013812707d233aa093c027060e4d9406c819f0aee0fa428b80d50f9e0c3c20683db283232ec18681630aee005401287c507221f247b8922719fe0f24093430f963e33ac5f785bf0aa90c362bb883a85970f840134297802a06aa0f2c3ff004d06b600a82d2833f15dcc21819e824f065423981e5024d053e00a81ae81b303642bb86d482930fa401340d98aee00542c18121029203640a781ad0ff20a5c6578cb112c60a8639a8026852f15dc090814901b20f7c0a741ad81b215dc0908149264a)))) (q (q (ReplayFast.packedGroup 6 0x69240bc015140d205600a89709007005446347ff802a3e8225ac01509691f7e00a89fe8f9f005475547cd802a51923e5c0151b7d1f2600a898c8f8f0054a2d4473802a11ca3e1c01511d9143e00a850e8f6300544f84291802a0a423cec01513a50a2e00a828a8f2f00545ab478b802a583a3bdc015315d1dce00a8ec08ed30054c074765802a61c23a7c0152f951d0e00a97548e8300544e6473f802a5dc239ec01520891ce600a973a8e6f005448743a5802a0e9239ac015224513b600a84ec8e6700549e4472b802a5372212c01508491ca600a92928e47005495d4717802a49ca167c015059d086600a82188e2b005478b4713802a3d1a387c0151c091c3600a8f428e1300547d84701802a45da379c0151d651b9600a90508dc300548ba46dd802a43aa36dc0151bfd1b6600a8fb28dab00548a246d1802a461a367c0151f6d1b3600a90588d8b005485c42d1802a0b4235fc0151c051a9e00a8e008d4b00547b646a3802a367a34ac0151b950eee00a83ba8cf300548bc466d802a4362335c015228119a600a90ec8ccf00547a2465f802a389a32ac0151de1193600a90b48c93005475a4639802a3e4a31ac015201118ce00a902c8c43005472f460f802a459a301c0151e5d17f600a8e9c8be300547d645e5802a3ee22eec0151f69176e00a8eda877b00541de43b5802a0ed22e7c015223116e600a91148b5b00547cc45a9802a440a2cdc0151c89166600a917e8b2f00548c04127802a01c4050819b0b2a06cc09342a9854a0aa42a44595802a01c415d89bd29750bc665a815d878e33da050c1b30142005403882d30e0a41d482d82bb02ba165c35340a18366005417885991ba6187465c80710142009c2ca92448b330b4c03882bb134e41d22cbc0150d4a27b22cac01502ba22022c9c2a71d4916461589196876f00541db8a791e890ede15883b68b1b454c1528f568a6717d429945839d2e4482211cd870845160625896c68afb05540144577802a414a274c01509d1148e00a9514807300541da80388a2b19dc10b926287730e8c1ad83b88a271a7490188470fbe4dba284c0152569139e00a951e836301c40d8920f0a4506c600a851503610e0e765919d044643e20d8c071070606c44d082b10a123b2a0d8c0710a260ac477e41ab9ea60a6488f4183802a06ac0d885eb030502ae01a936e80034a1c4528865014a139c07d80c1000202aa2bac75905a515ce23395ca8ac31d941694549802a415a062c0c510ad0c1e05d854913c10a7e00a9511002a0c1c14f82a51e151556012820a85270054864917f052644922a0c01520a914ce2f885fb03360282291d12b05623cb228dc015024d12de01f84b6881317d44a9418b8316102228bc46d224d0a8e05482a28a273b2c8c7919d1ece067c87c4509846e467227fc2512bc513de05281f289df13bc8cf919d0eae456a0f9c03503e504ce059813289e705341778047136113bec01915f0ea61d848b044eb808a2d32197c32f05851396955807289c706ac41581b085931bc4a8741278592049a267c24f314d12de2e3955686df0dbcabc44b3a31e1d848c5448f99560f1c6644481976e342c1fe8d6088cb0a9471742a7854e0ac471243d1a20a0a6c8a043bfa20a0a6479941b380ee01c400a81b3002a01c403b845507a20aec30e81b129c206641df445588aa415c81a82a51df1115622a82b112f9115681682a91de110fe30e84da886f4f849a1921288530a1c3a6949a884f17a42f5927688432fdc5ea83f316b5067e33a819e81b7035406d441b9eae3d543a98f58882b3dec7bf87531ef9104e2df92f088133ab4a478e7486cf0e4c1b3440388061d7c3ac90cc880743143a990c6875b1dec1d642ada6da058c1564231832a259c11881b087e3066c30e893687bf018424084f308c90f4e26893fc826704cc14343c1806e19ec263870c854700b415143b985d218e21ccc61d09c10e5e013834986120b4e008842285930b2415482a5002a4612164cf67054e089e00a8f4a83d31fe43818766833f11b434e83490d7905669d58038816b0b24a5182d280cb019403188932d5902660e781d303d101ce30b807314ea02643e294e100710266c0d861723ce00942118159033e01cc0428a9d044e01fcc2d955d303247b402c808100b629d405a80990b9e189c4a985f71b7a2af42818a3d1096109c5ef4227804a10a20acc025013205620cfc0250132185c8f38073010a26dc822833d00fe022c16340b58c2e01ccb1b96ba8133606c04c93650da902661cd8bdf044e606c30b83930b9e067c54e92f314ea02644dd80b4844f01cca72419faaba60641cd80f523da1f9c30b8073044e0a0491f96370ca25384143850e8133185c8f38073033e0e5c1cd833701310e5e01281598b9e06340ac8428833f185c8f38721004a01cc0429457033e0f5c03f8428860f0c1c79941bbafda06ea142c65105090e367c080fb1df90e2686482ab1eb90e0e8b882b11e81043e291810f10da246cbec4375a19642241118e8086b31facace87ec869311b4496892f11aa216c2ee80bf2b990d0e14c9028868300442af430d84960c3219ac015228d0cc62fd8953058d0cbe1278336865b00542b393e10bf6583a119c233248d0cae2fd83238bd60c5e00a81b0861f370c1878daf051a36aa187c299051e37aa186c24f0fe5) (ReplayFast.packedGroup 6 0x1bc407e80af002206dc41382970b0e07b42d5832900520b1c271812f0f1617bc41a871b2ad656e4287d13f10850a16287828109d107b607e805d238207b400680fd00be005c29e828486db06b48f984e8850b006400682970e9e4b4a0f6c0fd00be0db441a85d88233252c4a0895d134a3fb44bf40fd823203f20dbc9b70bf606dc0cd86170c4e18040f680b481fb03f40a441ed852e0a04b9c923f0502139430b86972bea138a0dbc19b03320a5c2f18281036e07b4142829092131a7410b94b2917f1f0442147fb926e1c0c498448f8fce470200ac49f002a057a078c0f1091d10de2a9815e88031c9421b4279896e0a0a0fac401117e211c0fb81f50c96001413c47af804a0b1a361c46d02bd13e60ca93bb2756039c2b684f882931ebc484814907c62a621eec1ad2d2613a2041c08302bd0b2e16184dc829305241658aa52b121b0a0a4c909029224243fd861b059629cc1ee80cd15351fee48482cb0ff60f7453947fb95362aa448482d3154646e448d893f00225be439387fb0c8639cc56047fb8336036418b47af859629ca1f4c7fb0f5e29fa165c90905960fa454c49d99086158a4e9c62d025e0d4471a91c72c3a48d49d543e995524adc96b890907d2274c1e28563002229d442149d394ea2ada1f4d2b725ae24244e98a9107d22ae24e9d2d712122aa431783c513a3158c4e6c0111085272e0ca89c98c360c5a22cc45902bd224e9a3815e8e0b1c1444945cb8b96057a4e3c5050a3a200a48fc91f267a25d21f6ce8706720fb449540ef985e29d496a80ee879f18ac9fd83cf0e220bcc0ce85b2875b17ec3c5407180e20eb24e2c071142500e60388038884301c4210432f80e20cba247c071091d1206038848082b301c40ac42c180e20b024e0c07116ed1b0e03886c28b4b01c42d2401d80e20072357c0710d5d228e03888a2937b01c490b49bb80e230ea4dac0711ab126b60388a92934f01c46d049a580e22ffa19ec0710679268e0388d0a934301c465f499580e22eb24c7c0711a7d26360388d46931701c4660498380e231ba4c0c071166925fe0388bfa92fb01c468e497980e22eba4bbc0711a9125d60388d1e92e701c459b497180e235424b5c0711a99259e0388d5a92cb01c46aa496380e22f7a4aec0711801252e0388bfc928f01c4601494180e2301249bc071166524c60388b3c925f01c459c492d80e22c8a495c0711955248e0388d1a923f01c4690490f80e2285a484c071153924160388cc8920301c466148ff80e22c42421c071108523f60388d6091ef01c463b48f580e2317a477c07118d923b60388c7091c701c463948e180e2316246ac0711609234e0388bb291a301c45d848cf80e22e7a466c07116e1231e0388bb6918b01c45dc48c180e22df245cc07115cd22b60388cca914b01c463c479b80e2349a39fc0711a110d0e4079074860b1cfc8cd419f86863bf20cec5d12519036630e829d033a187414b80d9013e279c9078ccf311e278c107819f134e0b4a0cfcef92022399c82f819f20d9067622a819d0271068e182873100461e6c94140b78052068c13d80b6912f02440af489387921522440c88503b121d62f4831690e3127c0af486da0e241ac2349060812b02540af4853a686057a428c4ad100750340af440d8d6a15621abc29109d20c4e348871a82bf0b4c429885110e20c4c1ab840d10da200c1be8153110233442df8875152a104c09b89c718f625040af8c7c90eb214c1f088709007225c9b28b12881b21441ab88750ea21e745bf4357912632b2189c31326ca225a189c85310e20c4c1be8b128627225c42888930626200c5954313912e214c428958919a20c4c1ab83c919a90d5e42985bf112621443a88357081a233448e970715961e74694489790ea2dfa449c85307b221c23cec8050f3a436cb0e872290e321c464d4881ab122142438c87110a3214466b487f8e061522438c87110eb214c1f38c4690db21b44294871a5ae2dfa428c85110a506460c889b690db0c7454f485b826e271a429c071197921461f48c46909b01c4a2b484b878a158a2cac6b70a565d8a2c6c0410359148e87b846d21e113ce14081ee86b301c41ac43b780e2331219bc071066d0e76563811e867301c464c42bb80e20e720d9c3b70b1a1522039c071191e01cc58441b1825613ca03bd1e305a101c60d9807100ee06c4157426b8ca2499a0d8c2bb00ee01c417e8522824f004419c40a18a92165c3a986d080ef049c03b8071311e158c4f18ccf0142066c2ca876904d606c200ac0151ad11ac600a86b090930054a104121802a04821e8c01507a1115600a845489c700542714231802a08c20dac0150369211600a974c8133005404c40b5802a02d2181c01506050c3e00a830e90830054526483f802a60fa25dc015097520f600a921a835f00540d741f1802a07c2190c015064120ee00a94e487df00541f74839802a474220bc015082d0bf600a82fc906f0054a6c4281802a0a02042c015010920d600a90aa888b0054222441f802a107a0ddc015037520ce00a8bd090630054b1b482f802a23821ebc01507ad107600a841c872b00541ca41a7802a069a415c01512e920a600a970c904f00548454821802a53a2124c01504911efe00a87be886b005421a481d802a5a6a044c0150111206e00a8a089033005473b41a5802a)) (q (ReplayFast.packedGroup 6 0x9a05dc4e70176146a05bc011016e065418b861b136e0a5c0be88432fbe038c3a580df055e046419283dd035a128434296590126044c2838a47138a462208cc0e3019606544db8843016e0c5c30d8297010a0464088815705a2074c1c581ef0e3e227c2b241efa58a0aea0abc085022205f4b48923d2e85037e22b8296816f436c0ca89b702fa037c05b80850246024c008884302ad02de06f8195136e0a5c0088843016e07bc15a8999099e0cda0f7c297032a0c5c30d81cf02fa0044b4293e1008a26dc42182cd04620c940888e47093e055a05bc011032a26dc05b89d910861d2c83b8613078a50b465d41578a0e41aa05bc17d032a26dc0088843055e0c9406f82970ad220848f292b70e6e08141c580b702220aec38f81ef209d02de8df8157016d037e06f81152fbd0abe39082ae81bf12140af8553052e0214413809301be128607e808523ca05f40d684e907ba5a448f98e43256e0832242c195136e05f423380110aad120e4228b4d0f310afe2e382be869f175432096af069d05de0bb82bc84ff174c0af4225a8be39b20c5c18b04fe428c1128e7a877b066c1de44339c520ac475e4419aa36158a19dc33b0b4a1aba204c195052e00fc38b433bac4a0cea1ebc9b102bd0f4e303890287630f145f6439d85be210a197c4ef05a50c262918e8e860f073c30e828109750ace45182d2850b1874141c82109b509e68a4846d22a1088e2e392850b5506a60e787db0a1a26fcb4687aa82f30b54013416d86120f2a07cc3b1000500c60b6803102f203e40d48279002a158c14182230e4109e601881790de203e4a8c42238de206a426c854702be0a143e183d680631954018877a830b03d442641798062027a0b6c30701f300c413c80f902da1e54157416d806203e413c81a9002a1e4415740f9835205b413c4031835209e407c803102db1e343c38014806306a413c83070062278c00a40318a0a09e417d81d701f21bfc0b682b3114e24ec31083d30e2a01440d4870d006203d408a85db073a1c4c0c2846d044601d442a92372af61daa0b6c2790c420f4c07c816d065e06a413c801508120c1c08a817888131a440af884d01ea04542a387090bba18e4aca89f5040216b417686ce82db188407c869107a606a407b814902da102400a841902be151c4fa863508660be417585ce886703dc3b68838883306a40db440981f20e76197827882db278407cc62107a606a407c82790a92005400881b702da1c3436e86e1109a03d408a876d05ea1c220b6c84d01ea04540b6843311ba21741ce85dd0c72088cae6439d8866237442e97f3041e0cda0b6c5db0e261c5417a816c81f309e407c839d04f10f4e13c920f0f8e09e411c81a9066e26e43c68014873b093c19b437f81fe04142ed435f8c920d7c36c4361802221320d4c1a9199e027a0d4c361199e06a21b7c7dd04c90d860088279109a1a3c13c80112b2a135caa8811a86bf03fc07b8666860f213413c42c18942057a13cc45504f207f2142c6a30db611b438742838a961c8213cc9e501f909ae3e881030ca908462a2815e8407208c42141b78c42150423686e4836319c402886b8830b1c340c287128307060c0d8866b020a180a0d8c1090206199a0c1c5fd0c92041c32f4181860e0af20bcc5dd08da1c2207cc7910ac50246169831b063a258a042c1b1052e060c01f81b7104e0214048832b096e0044421862b0f82254c19895d303e21c5c0bc812b090a1fc2048c0110306209c07c807903e2024404281b1036e0a5c42187c102f21c74279826b30de06b20bcd739027f06b434683dc81f302141428297030600fc0db88270292080c0a08179030204fc1088011108618ac19883170bd60dbc07c4211836e02240424203852e00fc19584b7040602263e089cc810b0a140d88297030600fc4138a7d035a1bc4adc88fb010a02246e9832b04f102260a48a7d035a56e441386f111f600fc0a081792fce556c09f97d50fa637ec6cb8db8810b06c40c1829714fa06b4adc8827050a1bc447d803f0112024403c8085028205e40c0955b08564ca41ce40898362060c14b8a7d035a56e441382850de223ec19584b70112186c2128409062d02260d88183052e29f40d695b9050a1bc4413801126a6022438d41ed823e03e40a441b1830620ec14b803f050a0aec19587c5096e12d40f6820300fa06c421580af02564d1cac24203850617d443a41b190760cac14b803f104e047c03e8483092e10940d8820309c507b61428297256e0b04bef4183830607b4108936505750846142818301fa0a5c95b82c0830707b407e8285015e0f4c314829706fe060c4a082bb0656033441a836106be1f1430d968d26a2289c20c85b30fd20844284896287a70f4c066861b03da03f414b8285015e03cc0c1935087a703f414b836d13ce1d020c1c0fd052e05040a28285085601841bf8941019a066c2f4818307a620d24a0c81b288a5dfa1ebc78910850dfe1eb89e503590b064cd874083df2f6c1bf83e112c507b607e81b7104e0a5c0088285015e0b040d682812e7207bc2c381ed0b560ca4271968d0bde20d43f6956b0a1d0b0614281b700221cf407e8297128200340a5832b05821e2c30e85f50c0253ca160c6f113c25a44b3e871b30de5e7cadc88430f821fc42d082c1203646aa160d5c312c6562c1604941850a) (q (ReplayFast.packedGroup 6 0xc64491861d02e206549ad80c908ee1e6a064c2d3063205c447a830b021e248c0ca935b026e187402c81c7196a46d448d893f123214b439780db0ed625f437f84ad269a0e64064852e82e3043c18c89230c3a243c02c82d3038e32d48da891910ee14b40b583910f8a233c418829702a204dc4a284bb02e2489c2d5431986320df60358b7a86330df40ca935b02d61874008839108ee0c640134477832a4eec4e9929886fb043c65741c794ea5624357410f9256043c26c84bb08ee05ac1c883730022136491287ad18ce0b4c02c8cb50b7e592c48d893f122e2544304884319721c0c9c088130e4e1fdc9d5416b86fa325a087c10f10ee246449284771969043e02c892b0b8211dc65a8cb900220b4c18e802300de043c05e8b61097215140b586b50e06147c10790311cc641941219531201a071c7fc4477ab1229d419d416b8a3e016403785c112560b4c18e816b08ee32d4b25810f1232131c9e1447788ee156c63483ff14ea2e9a2add5891a6d05ae18e851f00b201bc2e0876f038205aa23bc92b05a61c0c308851f00b201bc2e0831d0c621dbc0b5ccb512865624473847708f205ac216842f026e29d4aef8ba307d634b21f2c70305a50df6516892b06fa56241f28a75175105c626c89750c5e01649bf891910ee16fc48f8171125210b403487ad25460b022abc4ad09f911de43c88e708ed0f8e02184488647172c1f1408b896a1c9202ccb0f00b2139465a40798f22052202cc557161e4d94587855d0f8a0e4c03c80592d7d01e6587855d01161f140ad85d500d201e42ca97d9124221bc2ad814512be026c18b8085064617a417d82d316f616cc2eb84591961156e03c85952fb22484437891911ca022c3e2815b0baa36ec03482d316f62f7404885d7196218a42ad85b28b2b32bc294c0250375022e012806900f201fc04a808b2f6214a4163892110de16542d6892b00f22e84a1d8c608b5b01fc0dd459580f25ec4490886f123223942948595125601e4a968ba32876318a2cac5bd13ee10bc3d684790d660d9a2c9c149010916063ca81488abb2c3c8e185578c5e155c495455b88a211642de85948aaf0df464b455388da0b0203cc02508360a5c09b855300d2023c03c853f17ba06ec1698cb325fa32ba2a9c92b09ca0df48e18c9686fb0df49b28a7a86fb0df4587453988b2126a280c3910baa023ca0744df88b21402209c137052d0f8e25a863e86fb0df465a43d98a721c9431f84df09b6172c38c804708990df61be83d907c202dc1f18b6e86fb282c169831d07b20df40a98413026e06549ad835507ca31741f0962b236a246c49f8c6918c24e042a8c727227d153e2b382228a9b12ec2a5c4d908b2057a27ec45909f903d607a989c813703d404d454781ea55d22a2c0f52ba9128e07a84a2812f03d404b454381ea156a075c0f501d503b607a80ec867b03d456a414981ea0cf2093c0f5024d048e09181488237046c0a4411f823e0522291c5230291146e28d8148886f10dc0a440938126052203ec07d029114fe44b81488a7715340a445398a96052229ac5350291144e29f8148822b04540a441138226052208bc1170291021e0438148864b0c940a4407b80f60522070c0e1029101e603c814881bb03740a441118222052205bc0b702910ee630893b683eb0ba40fa421f843e226a14dc29b07710ab60e882ac87bf16bc1ef443388661bca198c5f50661119e7dd8870833f067c2b141ab83561c02188c31113150fb61f68792888b03348d2422796be089a1e9c5b707a50a8e10b8512851f0a3c151441d8c3a16020f2c60903c90ade0e982b687671ce420e401d803a0cea099c3b30265107e222841e8137119c04d44a388ce1572223c467088d1136233844c8893119c224415f8946057a24dc49b02bd127624e815e8a5f14bc0af45378a72057a244c48902bd122e245815e887310e40af443d887a057a291c54702bd146e29d815e891b12340af447f88fe057a23dc47b02bd024e049815e811b02340af450d8d96057a21dc43b02bd1106220815e8a131b5c0af45078d8e057a24cc49902bd13b6369815e892312440af4497892e057a243c48702bd125624a815e80fb01f40af40818102057a273c5c502bd117622e815e88b7116c0af44d98ba2057a124d5811215026604c8248899f009443444638bc61efa1e4c3c90061106e415814886eb106c761418986ea118c117818889771b7c0af44b7905e13b225ac15f0aa20522032c065041112862a7815e811f023c0a4449f88a25ba203bc89900ed12162a1815e877f52f428a4377877e40da08ec377023a0522235c291085603f21dfce6902063bea181c3632dc50a3618183bf054a0a3479244659cb241040828eec88af3a5c234846f1d2909e624f815f08ae119413c8ea088cb11a42378e9e88af127c0af91511d4611ac8a542a7854e00c21c4c3890b310dbe3ed836e88374654236918887a346741e1cecb08da463a115c5a7271d087e11590832192087c3f390ac845708ac10a90f50fce438a1c5c0f708350d861e1803081c7038c672433781ea0d82153c593054e1192166c011066d0abe7a68e2b1eaa09be24f86c284630f4439a421d84de57643f841efa6c60a420acc53702bd055e0ac833a82333c34769821d1dfd02de00880b725ae1e7406f40e385a6148466c40df87da) (ReplayFast.packedGroup 6 0x26140d681390f12190c1ee4007800e042407e8085000e13a405781ad1cb2188470e82a501864b8c02f83771036555495b91ad1cca067e3ad82d2800f39643108e1d054a030c07e81e3034a0af472b80a9000e39940cf8e5525c608ec1bb8d0d05b61d6c61392210465001e70e8e590c420a940d282bd1cae02a40e581e301860df4129823f1a1a395420582d503ea0ddc34f86e9201e228442381f903ee001c1aa8e5b04b2398412e879f0f4a249c33f8e6a84bb18841a6839f1169096626b934e83eb1e1407e84f50dd6487c40f83a306b607d20d2ce670522396406180fd034a1de423b8376834b399c72c83231cc9067e7328e590c42387415280c306fa0af472b82d501521a7415280fd104e0b4c3ad837709ea0e8c02c890d2ff622841aa8847034a55bc0268029023f52b40754109810a098c12f87e71309030e11b851f08ca0424091407182be21c413184e727c100b629682d2800308dc000903b005a041c77e402d800202146e982371dfa0a5c2b48821104e048c08f803f00aa024c0f882c714660f8c830886d0982097442289a0800301c400880011cda030c77e811b005a5544814819f01520c9416180c12002218c42f955910b241c4342889f202a5d0c4bd80512b3241dc110c6a10f6d030e11b807105a641d43af9071000239b42b18efd052e208401682b10986288c192800310c6480c46b8a0d20c2011c3fa868920f248fc6b29000800301c400882d30c8a374c2b1823702223bf414b88211f020294000863d20ea288c3af82b1098641c419280030d420ccc431906111ae19ec0618037237635e412c87b680033bf40888f81014a54c48008419006a0ae4060902910c6217c000920320ee3594ac79079202a0bac151887d20e2084c3f0904e80e30b4c11b82210c7a41d43af807120e10a6612d814880e33bf41c6810500e239b2110c2370a56149429686450a320a6c6b9845905320b0c15c8efd200240a414b8821071a041401a925d09f639b4431958f00e25a24901822126de41c214dc2370c3a05f477e838d1062041473680552aa90a663228563046e0044169852d05e2066c3c5872113fa41d2137d88900b109662b186850d0e0ed211bd06b0022014c8108577074607ec02c872b0216210a10ac2fb09d107ee1d18179903a01620b6d47b052d04f613b86e30e3501fe02990210aee01fc14c8ef480ff01fc09e824d00a6408416190650dce3bd40548577052e5ce4834880f0782225482e413d80fe0b0c8328053204215dc731816d208e05e4831813d046e225411c900d00a20a6a0bcc07f049e13ca0b6c16d027a13ac14b416d80fe092c44a413da0c6398c137905c80ff1714818808500a6408411e81792019014e77a82d3027a3fe4190805305720df481881ed1036558444588bb073e15dc0b6802680a70b4c09e8ff91dea41940d680531cc601fc7bc8215306a07ec44588bb1dea014c731807f1ef20b4c09e9065064215dc14b88211446096431b8703008e0f341cf956b2efe419c3288753089612ec831425983f6223446d888b1176221491b82d3027a3fe40d680531cc63bd403f8f79015e0bd480682f920c60964823835d2492419a1aec57705a604f4190874d073e49d217cc88d11b607ec17a900d10ca0b4c09e83211dea3fe401a80c7000a20845118297110a48dc0d680531cc601fc7bc8215015e41940e985772ade5f249b5905d0fea011c8348587101e0fe45de42f5852e04dc4108a2305a604f419081ad064a3bd40298e6300fe3de4057906503a6017c12295550b56418c53a8cdb2f920f4c66e41fb911a219444588bb05a604f40d68ef506421d440a481fb0005085610a822f201a227c83141fb85a604f419081ad064a3bd40298e6300fe3de48328ff90aee12e431b8703052e011c1e6839f2efe194432c844b247a0d74806407f819603dc08d405385a604f40d690651dea3fe401a83210ea2014c0a481111ef20294acb82d3027a3fe433e8ef5006a0c840f0405385a604f40d690651ff23bd4107825b048660d4831900d110a48dc17a869d1ef2014cab881fb06aa01fa17ac2d320ca04f40d6825b20c61d4c8338ff91dea083cc1a888b117615dc1908325015e0154ab59555073e4adc1e6880f20d20a5c2b49467107904f63a8813d056a0af481885c520ca021412a8594827b0e544f0906480ff3de40f6807f056a483c1ca900d20ca0be44f0877720cd01fe77a80a51ff20c8401a82b920ca285433e80f703c2398c4468865018e12e431b95270086418c03f813d04860bd4806413d867a0524acf87512a66403203fc07f013700440a4407f80fe025477a8ff9006a0c8404d80f5027a02bc0f68f790486096c806906300a60bd4484413d82d2083c1908ff91dea074c0148125027a0ca47ee413d806a04f22e2d041024516563b18c888abb00443a4455b8c2e172c31f4521adf2016228fce1d1cb255f409144778eae0b4a232c465024502764a9809c876b41d41c0c80f20f10df6107808486471d84169431985ca0b4a0e3c79702e30ed402c416f88b2146c24e416b8c2e0c8a02cc059016e0df449540c98a420b4a02cc059019205ac0368bdc82d703245ee805912560e040e38cb505a646d448c8877082605ba087c5bf26fe2464490887710de505caf889ae81b7032c4b082d28193043c008816b0722))))) (q (q (q (ReplayFast.packedGroup 6 0x57c98a84f1084a15a437e81f6853301fc024869712de073c44a93e10896077c11e824f053620c414c429b8032050c167429994ea139c014845d02be0564ac381ff049703342ec423d800e077e03f93e10d2e01242258895039e020c212407f80fe0a5a07dc74b09dd01fe18380190d2e012407d8895065a4d442bf85790e9e05f42b4807f09ae077c1928291043b1f7c0ab41df80321c5c2fa856902fa1d3c0e781df000e0ad4125824f0472087498a92852f7223ea0efc17d039e08f427f833103be1eea03fc0fb00920c1c00c871726a210e4169889527f60b0c144852b00fd0a2603d81228507096402c41edb0c623020ddc38b03f103ee07d8697009207b444a81cf107e4f8422681bb012a29c4125800681f722540248697039e106c19293e1089a03ea121c3810ac508ce23a858908f1058642d8242825700fc19840adafbe097c02c823314ea0a0c8db816102c604ac2d785a126ca065405b842b0f1615a44108409008e0114391865b041a0a24c4480110cb6194c2d785a1015a4a3c1ee84fb0292151425d42898ad20a24169850f09ea127429580528513208414481ad010a1e0c13142898efe219a12fc233236e058c2d8839f2fbe02bc21483ec8447088c2b1423384be016453a823284bf46dc0b181950e6508ce1cf8233050646dc0b185af0b4202dc01281312a7a213c0238045007e107c27482d102920a24160825f02fa1512144c0250d0a0a2437586a10ee215543ed92de85131a14364839d0a1d08ce8db8163032a1ccc0988232850746dc0b0812b26ca065405b97df01da003c38b422387423ebc79e80f71d5105c6111817084d7398c1af83a31dad099e0e788cb05a1097e438801507460e8422b910a84bb01bc12cc8ff078a2c72084c10910e10916008967c848732041e98422847f0c2c01341d583aa074c39c823390e60162111c3a30742443a058c2d3016214642f3421b804a159c3e0822282ab055400a41b1843618640d8421b8c320a0a0fec821144507e67e38fc30ea63f120f6c27f0b9211320e4c45b0a1a0b020dfd55f01f906163be84f50945059e1698525046d041e3a88148820318fc11b852b0b9503fe25d830081f714fc291812280f33b243af8ec4805f0b4c2958525005e06fc03c810101f603fc3aa8759020e3d7c14c8f36820f041c0a48eec820f083c0838f350922142412a8f3109d207247814107841e061412182b904b63c64793869f2ae503fe07d810105a63ce40a4818504860934107825b1e3a3c447b0875f0c8e3d9415c8f2a80f31414169802f037e149403c8ee3020e3eac0a48185049a083c12d8f8f1f9a1d7c33b8fd10ab20ae40b3407985a600bc0df875d0eaa1d6407f8fd31f963ea412d807881ff0b4c3ac875d0a0a14ac01781bf0a4a03fc0a481ec81ff083c07f8fa7092209542848fa309d23e140e4c2c90d0503fe10782d3030a090c12682b904b6059c7c58edf03923e5a017c2d30a0a041407f826d22e605240c287550eb2083c7708edf05720b0c1228ed71da63b54017897b110106fe16981fd0eaa1d640fc80fb051238bc7168149030a0ae41618245041e06fc70f86471c4107e616987590eaa38dc2928e3f1c3639347258149030a0ae41618245041e06fc71c8e3b03930bb40e441eb83fa1d6429584df0a5a14643a88e371906108c0fc8059256207ac71f8e4b097605220fece3101f6393a0fcc5190a56137c29683db12ee4df41f9897883eb260c1e28c8483df197c07d859a837f388c07d8e3c80e745cc03781bf078a2d243988072837f260439888d481ab009c188873101aa45cc72741b189ca0a5c39281a5808e138a0c0c5450a86136422c896882ab21c429581fb0b0504e622d815e823f1d440c241098a560dd2061c72d131502b616982c10a5615141ba400782aa030c1be8085000e042409c80ad06ee047c0c09035200a1d444c2878f20660bdc0d8418186fa021422a81e30ea2040c77c8ee904360b84241878f03623bda0aac11f03de030a08fc10905a605544f0811e82ab021400380ad06ee0b4c0fa8dc71b9204241728155130a06fc06180fd09761f5c2a29285060d055616981bf015a0ddc0848085000e030c07e8627130a09ac08f818108aa0b940fa81e309761f6c3eb86c91b8e40d481c806f07be16cc942880f0856055458e411f815a0ddc09c810906fa021400381fd023e040c18e81a51dd63ba412984bb12f6343403788af070d03ae94280ea83eb040c3ab8ef8823f07f41be811e83df1e244c241bf810a04e44c287e50fd2099a08fd017200a286c77640ad8272042404280c301fa209c0f786910eea287c0f182bd130a07e408f84d90eea1bac27a80ad2b0207d490f87450d520b0208fc7750d22135caa140ad838e0164056869507463712056c4f5046602b400f811e815b38d43ba835100521ea405681bf2a8508ce71a801900c201741a583032d7107e607e87750d221bac27a88270a8e128c313863b060e0eb40fbc8fb250907d64118825076623241dd41ef818603f427a8109010a0a4422a956b03c60adcac34139818603f44c2813909ea1df497181ee82730214084823f000e0ddc09c82d3034a03f46b58633202e0e8c3b480588397135c22541a582061d6c77b4139810a042411f83188213030c07e813909d202bc084805f1036555495b820d0c9e) (ReplayFast.packedGroup 6 0x3fe00780ed8c2e033402c80e587b6009a06fc3c510fd018e1e28039819a0162015d5870829007e3e782d0802f4adc02c400f801e018c00b8071002205240d6400f80e204cc245847b0912005c031800f0872186c2b381ad05a20c9c2a1801f04ca051c4e486290bfe18040cd89a90a05007e007861b072220dc30d824a801f04cc00f800f0a5e05b2007c133002e018c01c800f003e00ac03881ad029210b42a184d501ca18ac2f9958102ae037c0b08e1881cb007c01580170a86135409980630072003c03881ad029203b416883170c02066c4d48156803f0044099843b0ca61944038806305a2005c2a180e50c52007cb158dbb1386528200fc65301ca01c4031865105a2007c066977e803f194c07280cd0ca604cc21d80170a8601c403181ad0292003cb58801e81cb04cc21d80170a8601c403181ad02921104168800f0072122423d848b090e17ac2f685ef052e03fc2818a3d01ca20d4097881503fe46aa07fc1330876005c2a186290ca200e4244848b090e01c4bbf80af2aaa017c942826509a220f2076c48b0bd6087429780df2b0e077a007c0ff001e15ac076400f80e2018c34982d1005600e4076865b0f460484143800f0332113c238815682431e943d1883c81ff1984076c6930f7103962ec9225072200940a484b681bf210c3e080ff0349007e02c852f08f6122c16886fb0a061d34007801f089e28f4111882501fe053414b40398022037a015c1330a6e08443a880630072005c244848b00e2113c0d6800d001e00ac3c083270f2a03b40de80e526de223c4618b43024219dc35d869b2345048633886bb10121a6410490fa81bf005c06f817d0a85037e099852f01be05b2072cf911d0203dc78940df832a04cc32b844101be169c2b680e70389037e06f813308821a4c337848b00c600e400b848908f6121c03880e52002076c44688651cda3e044488efc81cb195c2b182d309ea039c072832f12d20524090817104ca0dac09a417186c604d605681348243195c4b48e830f82009c1a181ba81bf04cc297847b090e05b432b8441024205c406f88bf12d1037ea9e827b01bd05c632b856d01ce08aa090c62d0f8a058c2d993a10bd613e442140638266135c090806302f6065429b862909ae1a3c2b3861b2461018e0b884d70d1e08740318133024214dc31480170912122c2438071052e59642bd8147106208e4aaa8149250a1f6413241718266048429b84d70d1e11ec0b8418b804a10940ff85d880c7018c26b817bacb20a5a0b8c71b02631bacc03406382620484099847b09ae27242ff80630a0504c60988133024214dc00b81490572159c24585630c52122423d848700e2051c13289cb139206640cd81972aaa05c494287a706060d4a0a3c05f03a21092098c133024214dc26b868f00e20f72090c1330916005c26b85430f1a1e24244807129fa048405780ed00be08e2031c68f1acd00e600b81330912122c038820f0072018a033d62b0a1d00e600b8133091211ec245848700e200e40388133091612246cc818b041e005c23d848705a60c6c0338df31baa08bc6cd4063922216040c44039841e05243ca856514ae019c70881471b45005e099851b0a4610dc244847b0916121c03880b7052e011c3fa8039002e0c940df84e8802f04c49128297040a081c00b801900c61ab4267814d0e2e17d49294131884e0c5c2fd85f500cf0d94b56403982660a5c244847b091601c411c8325022a019c2b1818900720b4409881d32c5a0ca413d805902870ec44b1413182661224038848b00ce148c14b87f504720c94243835880cf01c4099848b091208e429182970fea011c21b847b090e00e41688843134e1f043f880670bd6186c0bd85b280cf20c40668428807301c4099848b091208e408a8297008e02dc291847b0d1e0ae4b2c896f028620c406680250052019c0b28131007108e61318084843b159ca3d8dba8397011c26a857b089104ce0388297008e072c168821b1062033414386510265086e26a861b089104ce0388133052e011c0e582d10ad202dc10e844a83971a3c0e541b583362722099c0110266128c2a284d709aa190c0be81b483bf36dc6d180f71b8106d619d807105a2074c3148297008e06d42268831084a1f7c10d9792836b19444188286826704cc34784d7089606d422341bd9ec63f3c07b8ec6826704cc2b982968267185c2728133034b069414b413380e204cc1688a750c2e190c2b487cf02ad04ce2e1920b008e159c30b807108960b440668132837733fc1fd8ca68267562432886170c4e5acca5040fb80e206b2058ca4705a5022e27a854280e3022c038807f2916012434b896f27c2112c00884e71e921bb4aa1967d019a111402c850f10e5022e03f93e10d2e0124225808b14ea01c41618895039e1094200808302b2561c07e40718d2e012403f844b27c202c4045889501620c9414881df039e012434b896f00fe4f8414d844b037610ac070845d00ba017c9d48291016e01c421b80fb019a0c5c2ec8133037906ee44a81df01620c9407e40fb85a6210c07d40b183be073c024869712de01fc9f0829b0896139c44a832d047a571c15a824f04720a6415180b12c52116401481ff2bb225a412540b185a6073c2a180b102be04e4731845d058e09240dd42a3854620dcac342a38536139c314845901ce)) (q (ReplayFast.packedGroup 6 0x1d44acd42678ea2099a183c7510a8504f63a8813c81ab0e7c06a402f8ea200ba181c3bd00b104fe3a8813e86030e7c1b642fd87e2016217cc75107b90bde3a8835685eb1d4418942f18ea2198a164c751059103c61cf80f085d70e7c39d40b5873e02d2172c7510abd0b861cf831085bf20d402c42db873e270216ac83300b10b3e3a8889885971d4439042c58b76016215fc751143d0ade32e80588133026402c42b1873e118a152c70700b10a8e40b8058853f1d44238429b8ea2281214cc75121c10a363a889fa85131d444dd42878ea226d2141c75113590a06239805884fb1d44929427b8ea24f72132c7512ca5092e3a887b084930e7cbbf423d873e55aa115c7512461088e4038058843b1d444f442198ee60162108c75130dd082e321805884131d3c02c4205af9a01620ffc82d00b107e63a1805883ef0e7c4cd41f58ea25af20f6c7512d21077e39b805883af1d44b2841d58ea2134a0e8c39f0df507263948058838f4c7402c41c5a5ba01620dfc39f132106f63a893628377086402c41b9873e1d320d8c80500b106860d0805883530e7c14341a58ea21d1a0cdc19b00b105261a3805882571d4442140f58fce123c538857c819b18acb0b4041ad16165a009c01b11f6254a008c021001e007c008848509ca033400980f500821c44257839881eb008400787190ec9004e00d801301e9010600f8011090a1394066833d041e0b4c0958041049a096c0d484b903490106066804102920044272861d0b86138a0a4c01102565802020c021007e01040a4412b819a004431d88fb0f1604ac14b4185814a617a075d587003d033600884e514ea14c424286270c3a0084007801f004a061431d8765019a0a5c418832b0e321c4402c813711f603ac3e58121050606e403794f703e90616414801109ca29d42988485003e561c3e596b7050505263e484e880230084007801f002200940a48765058602140c28006829300840d482d10e221c6414b802500221e2c0a48495007e23ec1984149803e0044297814902fa561c7298f6f01ee3b9a0c2c08303e1052630e8021001e1d9406688312d1e075c274861d003e033402c8021001e1d9438887190ad21e2c14b8025002214bc10884b90292083c341818511f6143c26c8077025607220d4c61d0042003c3b280cd10625a3a0c2c7010746447a046c01f02fa561a025c08d0095020604085288023007c00881a9004a06142d685928353007c0c280210c3a003c00884a3095a138438887190c520a5c01f80f50036118402b88fb1fb6138a0d2d071200240a42068efc830b061400ec61d019a15a40be801c830b15a400f8011034a061428741a58c3a007c066805902fa1f2c0c9c12103170fcc0134021803e0cdc010417ba23e145c74c4031802228f2010c29705fa105a00fc0210a7618743c580cd003e14cc1338031022e07c403d80848063016405b803106c20f1c0abc8f707e6231a00fc021001e1d9438887190f16065c2fa85fb0ad20a5c30e80cd003e02d4042882705020b1c03d8156803f187406680b7004a0cec010800f0eca1c4438c853502f6294c00f417b8042003c3b2878b03321874066968f0cb611140e341718a8218cc3ad86cc82db0ce445683fd1181058634581cf11f606a20abc0fd057e07da0a3c071059504d613e805880c3157c94586a106e2226403084dc82670a7c4f0828c824717ac2fb84da81e703ec26e409d8c165ea4210406180e20b42010c61d019a0082015c96707a62592010c021016e15a40ab402180221874010878b10424fec26d86eb0d1e10f40ce802b0236155c03e926f03e100ae2fd80112b0200ac3d74021813a004430e8061095a4d3426d86eb0d1e17e4192878b00420a5a030c09d00221874937855f251603cc03086a114a61bd410540f3802218743c5829710424fec50f83d880c30a14091801124de157c3a588250266560405b878b052e046c0cc93fb008e03cc030805d0dd6064c226413380861e2c14b844d0af20cc2091c2850022157c93781230f160a5c0f893fb00f61bac0104123850a00442af82d30972158c0918ec3232a3d7435a86b70266287c2c8413380e2000ca4b90c882470a1404e801105a614442938d8512ee0f2407f832500e21d2460486ab031104861cf81ec81df09ec02c409d904e0214091828903e101ce3b886a11046075416f402b803607da010c5f50bf6011c2b9844d2c4215e401282c703ee046c47d809c8033187400c829710420f6200cc85314ea1394169800f0a560084065977b081e01bc731885309ca010c07a8019001e03fc038802b0d1e110c168814d0f9100ae00d804300561132010c2d310a614ac53a84e5001e01c4077807300360744010801303a6555407a8f9b1dba3e247e38f9514323922077c68f0d1203bc0fc407394ea189c00780ff00e65dec9ba85a300c2117caaa820b083a202c400833a81ff18743888a1080e729d4ac3800f05a6214c29586d909ca18bc07f8043008e39243d9807300b103fe0d8844c81a7254c07a402b91f6275a00fc2f30589003e0078a75024203fc099800f0c2e12d40ac8485091201c400f82d30056104409a80d101a6260a090c00f0c2e20c403880cd2d1e04842744135919a26544cb8978824304cc00784850942185c0ac80cd096a11ec245814914ea0a5cac3818b2cb1) (q (ReplayFast.packedGroup 6 0xc6c16942e5801a112a16dc00d06260b4a167c2d3001a0c42165c2d3001a0c1a09ec00d027a0b4a164c00d089101e603c82d282130424169413f85a6003409f42bf87d20b4a15ec9c705a50ac6169800d05f10abe00687fb05a50a9e00682f705a5038e00680e28347068c16940a181420b4a14fc2d3001a0bd214ec2f105a50a6e20182d2853312cc16941e983d20b4a14ac29505a507360e682d2838307041694293859e0b4a146c00d0539008e01182d285171d9c169428993660b4a143ca6905a50a1653382d285072a0c169427d91f20b4a13dd28305a509b6bd482d284d71be4169426791b20b4a132c00d06d1096e14c82d2849f00344de82d28497003414482d284930a1c169424585a60034141423385a6003413e40c381860b4a118c2d3001a09ea115d09505a50876b1c82d284272d841694211a1e60b4a105c2d3001a0992104c24b05a507f66fa82d283ef3efc16941f593120b4a0f8c2d3001a08aa0f7c94905a507b6006821105a507aec1982d283af50f416941d58bc20b4a0e8d69705a5073e169800d03e906fe169800d03d906f6a0382d2836b0b4c00681d68367075416941a5801a09120cec99d05a506164cb82d282fb4e04169415dac2a0b4a0aad35905a5051e169800d2aed04e691982d282675164169412b801a1fd2093c1bd05a5048eab282d2823f0bfc169410b8e5e0b4a083c00d24aa0b4a082c00d132904060068b1481ff00344c740f38a160b4a075c51d05a503563af82d281a7149416940c78ed60b4a05dc6b705a502d60068be2811b003449b4081801a2e0203fc00d19b901de18582d280e71dbc1694061801a23ba02ec00d1939016e034806f0a99015e00682d305961c12017c00d134100860d282d2803f0b4c00685050a5a14ac292855b19b900762d18da31c12154c708401b8ad20a5c181812f0411004600680bb075d00361698011003e003400d852b005e2144046400d8042004400f956700ba003400e812b104a015c0a381072b1e095c0108011003e187402d8297007e02b43ef88210f1620c416884db0bf614f438c819d01a6521c23f80cc80b700942d64057804200440798719104e017400e812b001a0a5c01f81f10f16015c02d85fb079d00360068061052d003602e8021001a004400f8071023e04240aa812a80c30034008806109b2152c09c807680c301cc00f801100c201fc0be843f095a561a03fc01100fd018600f852b0022018403fc047089a1a3c7f882e480e7007c29580210022159c30c894d0b8e009403987b50ae607f426d80610e2224cc25884ad2b0e114c47d86a912d101ce00f852b004a171c4a6856700ba559c010800d0022007c07f88fb0fd606d420e80590a9e06e41354061801a004400f8467055e03dc731405d8c2a0044085401b802208da00cc4d90935003600687e70039004e8b18335101e457a006c2d30022007c00c8073016601fc07f800d04b6006c02e84910102048c26e86b10d0a00fc009809680bb096c30e801f067a1f6cb10953b03661e2a00dc01f0932175419e400d8022007c00d805d02fa0034ac3405d86be0dfc0f7401b85a6006400f810700fe006430e82d3020a004400f84bb0a5601849a682b904d6003630e801100fe4d3434284ad09b60b4c00f80ff00e602cc0be878b0bf60664aaa800d0036017423088fb08f90186046801100fe0414169806101aa007a03fc019064e0b4a039c2d3020a007cb01807f0a5a01cc0ae856280e70b4c00f807f0a3214b4b0181050ac601cc4bb83c51b0901ce00c8127002203fc08280b505a6007c03f852b0642092416882db0a12143430e84ad10a2136c03981a5087a12340128a5b05e60a7c94282c6816b0b4c00f807f0a5614642969603020a00442ab89771096361203fc019024e0b4c0828011003e45b4864807f1f92031c05a820f020d031e0938011071102d600884b91eba00d40c2956080ff004409390c90972227c87a821300fe03fc7ae80352ac22234432925d018e449405181a880ff07dc1494019803a0b4c00c801f0c3a00440804019837e0b4c00c801102660b4c03f8019020a004400f852d02ba1ffa03fc2d3016606fc00c82c9061e01fa059c6270c5604aa03fc1bf05a61a1400c82bf0c3a004400f821d032a03ac428852b02650066008801909d201fc1424019904e06fc342861d020a004415e81cf09b602cc313801914b601cc05a40b383a2073c0df82d3020a007c00882bd0c3a0ac46c080b304da08fc1d48ea1036a07aa0e8c0110c3a073c26d842d037e1bfc16986b3003e01a4248852b0466239449e823f0edd073e0e88104837f0044079810500220a440df8a22824f004400f824f024e051a082c2d3020a082a0d9c0110bfe136a08fc01100e20af426e41058366073c164801f0a56004426e84392a76047c00f831500220a9c08e810513563cdc3aa8f38839f007c13381cf0d0a0a3414d8327061e210417e41cf85a20a4412781268367004400f820b062a0c9c6f88def03660a2c11881cf0d160a3414d82fc8367082c193801103660b2634282c8864f047c00f4321820e007a18ec45d058108863a893cc80ef1d4403b40618ea20182099c751026502761cf809c84071d4411041b58ea2080a033c75100cd01660da805881171d4404541818ea2060218dc7510f6d0c4e3a885448623) (ReplayFast.packedGroup 6 0x1f418e4049815256ea019c51b1005007679d91091fd2453c05489cf241200ca00cc2970fc21f743f1812b1ba600642b6856705de007200cc7e30fba1f54024801902561f8420c805f0fba1f8402487e30faa006420c80530d1a1944095981d044200040279077022e089402a404f809e010c0844053825601243f087dd00a6017e19282570212607402140538fba04ac01287d50fc6014c0d281070dda1bbcbcf8a6f146654940a582c7057600040b2823280a7017c3ee87e30faa012400c87e10142026c93b80b700a606244b18b5502860fac1028bee80bf1f743f187d50092006409587e1028e0b4437b825b0136014c0c4805517da02d41f283d080ab05bc160845b0ab9014e08b8000809f00fc4a9817f012d0136198831680931f543f087dd0fc60124146868d028e02c4007804d0d1a041c0d2979f2faa00940c3861b029607c40cc83310a9e03f2026c1cd1bf501263ee87e1008f41d481d832320e1010e16d82f480330c34b9c401184620694bcf400980220a440d68071031e12fc0048299231e11dc8c88779267e03f2004c011035a01c442484bf031e0a440048f67064611dc1f28f631ed21a2c1b882030a3610bc06f825322d2220c20589648013131c83a4005846e01a405b81170226209c0428297041e024c047808700f604dc16389b7062e181410d861b000a0024830800b085e041449a808c801725cc49a88d0801301a44b880ff255210bc306856f0006453c7e081ab09560b6488f4005855e093c49a824b12cd000e1468003001e002a001c003051a0ae40bb800900320014023813f0cee08a427b80431eb5002e14682b902ee04fc02380190cee0024114800509ee002c0218f50801708a400581dc808f0a3400c8677001208a400284f70ca9010e92c800b910e22ac20382e3063d0016004819f0086011c0898f7f008e0a3415c8043001200641148085010e01ec089800f0cee05dc0e9804901de00a4092804d0bb61c244fc81f3027e221400285e510f6002c352812f2b7a17c2026c2290cee0a34444828d080e0f2a024c0470086002400c82290cee044c1468ed103e6028c0dc4047851a0ae407e828d05721acc042828d02ee0ae41318d8100be09a405781bf041a07fc16f40438006014a00cc00300a600240cf81771ffe1bc417e81771fee010c004828d02ee00647f580491dcd00660bb801902263dba021c019051a0ae4042808700f6023c08986f105fa01a40048177024e091c28982ad1fee3dbc146817705721cf4171806111c623544668ee7052e13141ea40198012067c146817705721acc00c8043001e0b5c07e92e30471010e00c81770de2000c731846d05fa42ea00cc6f10d66006417e887080330024146817705721acc007851b0032010c0938e85008e38e473c8e1f1cde012601b88b324ad011e35989d5008e3b4c7c182dd04023e1a023c04f10aa215c91b886124ae0462021c19f217e39fc7c78f11006e08d4aa34019851a05dc15c804680130a3415c800902ee3fba004c28d05723bb414686f105721acc0048043051a0064051828d0572002400780a5009a0124817404d82ee1bc414682b90d66083c11780bb122238fc28d958b2abe06a400b4049814a0014359828d05720024024846d1cb1012614681770572146c6ef8e3f008f021413180b72abd00260bb828d057204fc00440198cee56ea004c677051a56d4001828d05721bc417e80190cee3dcc01a828d02ee0ae40e98113015e455c6b295bb110a0014004887b00aa002c7f3803f005204bc89887a106020d1200cd14902263e8a001c5610032000c14682b90de20bf4817404385fa09e2001c56100320354001914d009203ea001c01f0032012415a807901aa000c7a790bd0cee010c088958f1f7a43bc052821703e5010e06a85050d66047475e400380920c9415a807901aa000c78780431c5e404c02680512b1a3c6a021c049056a01e4282804302221f3c410861b12de0b2427e83408007012400180470cee56d2023c049056a03547fe400380920ad403c80d50a0a1acc0018f8d022208f473e846f052e00e4023896f0a960d02001c0350cee012419282b500f203540f095bb111a223c00288651186404c00180eb1efa035408895630a2a3a3203cc57501aa14143598f650536007c33b95b52b763f440028111202601e2024c01f01aa15d400c8049135606bc667918c8093012406a85490032141435982cd013e3d3c15590bd049a10cc08ec46f10e1027e282811b2a8a027a024c0190ac203542828289229a26ac0d686970092264c08e801f05ca024a00cc56101aa141400c829305fe0a244d58fa929ae3cda17fc01f0d6610b4282846910e20a4c04982cc85270064359842d0a0a11a443886750aea035414982ff056a3d94787958f1e36085c1df81dc85ff006406a85610cea11a41498f36803311a433a85610aea0a3415c829300323ce2149c01f098200dca1540198d6610b42828469037e0a4c22c801885fb1a3c08342f98c2e00e20d9c68f0366051c40142f7a26e101433542f58596003c22c83d684bf1164165414f832a097c0a742f388b20b02169c2cb046d02ce05982d2844325b4169417182e20b4a101c22105a5027604e82d281bf080c169408b81be0b4a033c06705a50036006808b05a508fe11f82d283030b4c006818085e3)))) (q (q (ReplayFast.packedGroup 6 0x204c14287ad00c223b4056812c80bf1cfc1fd88e280bb24fc0be405b805e034c40f82cb0186048c8cc4029805201364d183fb11ed00a600e801707ea23da00ec04d003a016c02e802900be25e2014c02f02d6185c0f582fb1062209c14b89b7000e02140cb803f010600a202dc01d009a016c02ec8c707fe23da02dc02f00b625e40fa88d280b7207c4e6805b0a0a0b2c02f800500b9017e1ff898280bb00bc3fc861107ca136425481e904ce1acc474894f0992204c21687ad1b620b0202dc81f139a000200ec02f009a03ac00e82cf046d0076026805b003a231a02dc02f0b8218443fc805b02a2262c0178623095204e40ea88f30b1e064446f405b805e25e40fa82a111a607bc11588d0809b01344604053805e136428d816f03660552026c81f02a2013401b89cd0002141428d84d900a601a424b805b0ff20174006881f139a1fcc3e283fd0e7d0176017861107ca16fca8091b1122e0de44a891db0049016e01789cd12ce120430491b10f8a4b3a029c02f139a39b403680010a0a014402186b30976251c4d283e50b7e070417d8006809b18a400e802f01d6207c4e6804d000a05a411b856910420a5c77e8051001e418411284c720ea0fdc0df81a50d0a066c0fc82b703760bc4519968d064a0ac2028c28d048a41d2026c02f008303ac01dc2db046d00de0ac855a806706b415881bf0d0a5a0a017c02d005e01ac040402d815a0a5a012c7f101121fb200cc1312b72041a009c12103ed003600c801300661f6401b803b139a1f9c020802704ca00b41ed804d001a0e440b9400d830a33941ed80d300ae2fa404d802507c20f9c6518b8702c6148411181c903860a941bd8149001a039c0f388a8809b033c099891b127e05f4024c727038900b603f802d004e0f841f3805d01020e441c980b5021e0402020c013006600dc01d89cd004e02dc0204047857205e2020c3db00820d241f38b87170a0f842db8b7900461c9c290404187ce0202001c0030a8100ee0768032806f004c3f480330c36018c00c80130066015ca76800f0c3616140a587d90166009401d804d006d00ee00c94ed001e159c3ec80b3004a10944a987cc806f159c2129285023500d61f293708067004c00c801f139a1f9c3f4803306f200bc1db861101a600dc48082bf0b6e510448a8917123223c443b80411182011c47f803b006a2a1a023c39302520ce2020c02f0c220edc1bc936511fe00ec01a817502a60ce41c893bb01b6258a01ac02f01a601a4037806d006a258c05f80f70086016c0af849f131500ee01783791e52267c03683390722258a01bc02f2c422d9447f8137133e261c19c92d7118100ce009801f00320de405b83b7118200cc480962116ca2cfc47f4033805e0edc0649441122e069c01783b70192510448b88eb0c220f9405b88c10fd21f9c1bc803311fe04ec5438069006e07944c5851b0a9500de01783b70192510409b891511e210b40b783d7131611449eb872700cd00d647583e5077200ec26540338736258c01785b7010a208417d80230e4e00cc4c581a3004d007e00f8a751181007eac488ad003b0fdc17c401380be004c146907480270064009801d0d8a00d4869401d8032014c02f8013003a0bec83a81bf0572010401b8677003e003c0248047041e09040ed8885246e22742b18035225e464c87e89132a56469c7ea86eb09ea157200fc0190082007c8cd80350b31012600c804904ae0904084830905b605ecac48209223a0bb4013404980920b6c000404989ca17341ac4035802600d4800404780f2011c272827f05e60b2a023c07906b216741eb40359dfa00d400e805f20ea0ae48144035806a359444788c3111a2194442889d10220064029805f0026007417d9075037e0ae402080370152497402383c505f6026c013820f048201240be897b2029012600f8943123a0fcc31288c114ea0eda023c67304ee04f4138864b0d1e026c107825704821af41748308806f007c8d085972196383c7098f63224e00dc039880d102200d4054800f127235948c58885111a2274432925d097a241c1d382770dc61ba48cf81fb0041010600c801300a6017c00e9075057201048d090cb1ec6449c34080488083007402f801320ea0ae477e9001205219dc024401d80a6011c009805309d200740019070806f007c8ca401d847e40ea009c05f00a6006403d80130082456c3488177028e13fc7b19127233e3b1c0548f75051d004e00c805300be01ec03880130d2205dc14f814709fe1b8c01b805122c64584753800722123cec00e900b2d6a08ec86f4051833e3da4368912d1d9a02a4147885f113a0e8c13b4037a14a067c88e401380f601c40098561060a00dc1e18251010900de1138071231e00dc03d801300a2083c128823b07de43e4081800901f101461138291065e004c12d8079070643e41f78051020601d400480c480f70b0c83a4079907612541ac4061a9da57d416d84e680a7014c02fc0190485014e83a856303da1bbc37586f10d0a06fc359802500a6203402f83c5005e01841db80c904fa0a5448d893f00e6085412982f10122255401982b280c300bc02f81ed0dde1bb437586f10d66189c272861704b20bac14b813700c20b8414595891159018601782bd074a144c0ac8a6f00de4aa4480405f83da1bc402ac6ed05a9014e00c9078809f) (ReplayFast.packedGroup 6 0x400882cb000a001c1f284f1038e568c0068019163245c2009c02f0002034c06783e5018e24ec4a8815d04de004c8af9161037e1bac0104013805e00041f280cf01a6031c49d895102ba09bc0088057001e001c009919123460ae4161912d1ed2434405c803d110a22740748270802700bc13783e50062051c83a4011805e000406980cf00ae0f948ac8599232e0f140df82c304de004410491988023000401780d300ae033c8ac83e5232e3d7405e80b90586432415c91250b320f1437482771142480c0ec820f0135001e000802f00ae18441f2862f0192001c4e680b7019e04cc48d8211127e0a0c063801122b2465c15c82c3224a3d7486486e9017202f450e924e802300bc00083e5016e033c06486110266246c49f80c70e4e0a0c359892110de18bc02b80050596010c034810d0196140c0568260800f001c05b400b836614e2003c001005e1f04064861107ca033c099891b042224fc0054001803e004c482802f0022000404d82db09760cdc024825709b200943d683b70c12001c1f287fd003a204a009c02f02ce00060038001016e004cac48032802700440098017064a258a009c02f016e004417d8007041e0edc01b87c100561ff40068045002500de2d28006806722941f988c48057055c003401d803a256200bc02b000d004e01f82948023005cac483b7005e56243158085000e004c0ca890507ca00349b280330b6a16f42db85bf097625cc12c80250c3600442a44033805e004c05b8905001a001c3fe80c90f825404019823f09b200fa019c02f000e032400980b7120a0f940fb958905b600dc0df936504ba23fc013823f1d4200bc03480b700ee03248d982131236032c49f93bb018e59341734013800e004c015c28d048a03c42a44013805e004c0649589010a00ac04a803b011d00ae00982970282051404287c107361754ac480470a0200cc538802b08d5011e0428049008e060a024c2db0976010a023c193000d004e003818b005e001c46388b90b7e004a022c02f07ca001c04e84d8807f00bc1f280c90c12245c48d8951127e204c143978480130024039402b8d2206d2014c7c10369008e01780d70339001e00088ad000e56241db4007800e0a3400b81b10f820a5c10580230a4207240bc81b50546011c09781770d0a1a3c1b389bf26a2053401f80292b1a24444b1402983fe09a2011c007002e0a5c0d291ab0391002e02480c6801300744a140078c5e011414b80ad005e18bc0058023052e04dc01c861b0012116426c80c9052a248448d886f127e001c463896511ee00ac0eb80d10b6e01dc0e880690756131c01486b304d5001e017800b00460a5c14a891b127e00e42f5800909b21164066856907ca3be405f804d000e163404c9486809b00bc17d855104f50116022802e804700bc005862f01920b4a005c02f0046002c0648297026e4cf42189441122e1b042db8493122a23c405b80090c3e08dc28d804d07ca152477c83cb101a12f445e833f10ca029c060404d805e231c47b81bd12d5008e06c8038801700bc05b800901920a5411b89150a3623c401780390c3623444c681bd11d9002601780c90c1200240348023016e01640268237022e0a5c0428137011e002a026c02f08264fd2004c02f0c5e032401d802f019208dc004802f0c5e011600089cd11fa01061f29074801300bc31782cf0c52182451c891b127e245c36080c900120bec08a803910420a5c2f5861b026e072ca36896507ca09ec039826d0e4e1acc1e1894b0a42140c192800d0b3a16bc230802529b626641b74009805e06c431782cf0c52182451c891b127e245c47580c9033601040048245034e01cc154811f099a23b42538a32801300bc3e082c503620b3c314800f00720a5c0048291035a021407e85eb008a03bc09a84f5069e058418c40418c5e0b3c35980fd09ea0c6201bc23f22a5008e017862f0081005e00088ac800b0b6c12f4001800223fc00b83f707ea1394002804d00464f144664005800a02dc0284005805e139400280c9076d001640f84e5139a02dc00291c302d9007648e8294802f00bc40f803701d6005c05b82f9139a0014028801d107e17542cf818d0fde3944bdb82de80a3000446a83ff1171005e000805109ca24c446a810b00ee01943de892d07fe005c45c4051805e00dc0758001103e2734030802305b60d54031859900a2083c1c7916d070a22c445b83ca806f207c01b8123056601340b589cd20ed01360178001009a139449888d5030a2602026c81f139a016a01bc81f006e2734029851b00c2008c0ad933524b61f1427697d51125008e030805f009a008c47083fd26ca2332032c02f094a05f2011c023005d01860178001126223544978023821601dc14280230b1624e2029c02f103e00dc4e6845909b20004029854b093606cc03080d3019214fc4974061800a465c0318095055d014e01784bb0a0e18a426c881f139a01840648e0b00ca018c002816f1d86014c44a821f128d018e04d809122b10186000892f11c60ffc9b288d280a30a3412289cd232d00a60af800f0581007600689048003007453a802f003a02dc069881f139a00040b180170f8a0fd402d89cb11c623b42df9501122e37440d38892800300bc01487f90c220f9440f89cd003a02dc069805f0b7e540448b891b000201444a8893f001e)) (q (ReplayFast.packedGroup 5 0x6fc02b8009000e19ac15c800b002a5dac2dc82e90cd1002e01780110006001c1f285490b3227343478028800f00bc000800900060f940088549000e03ac06480f3001a06cc005400d805e000407584d901e603240048003000e14e4005c3e7177d0026017800307ca00442a4800901d6032407984d90016320a004c001005e0034002800307ca00442a480570c1e19ac33c82b9058616e4333864d015208b40558677110a07cc44e827104ea0574374805d12ad00161cb80008007000401783e50022152400181070dde051c00480050596140c06582db09b2033c2828057001e010c034800d004a1eb4086895b0439003e00482db0976026c0424009800200bc1f280110a92000c0a38505037e001c02b80170d66002400782fb064a0b0c08b81fd05e227442b185210a361f9c103843516ba2f5c0118c08801f0024008800f049218ca007c001005e005c00883e50a9206fc00181070de200642b187db13a21acc37781470a0a015c10784bb059e004c00781fd0bfa1b542d48521041a19b450d8602801f0004017800900ae003c282801107ca0d244df8297190e04dc2ef4009805e005c35983e50a0a006c17d800880370214017800107ca00442a48003020e1bc40df8017003203f427485630fca199402b81e309760b3c2de80dd03ee03d400d4019892e13a412a82f0802f000401783e500221524001814700ae003c00b81b7022e05c200bc001005e0f9400885490006041c02b800d0cca003c26c8025009e1094385401381c259aa001c02f00020f9400885490d1a1a14006802509b2004c3288057002e0c9400182a6802f000402b800f010a045c0db4013805e0f9400885490d0a1a3416d84d9001a0092008c001078a00444e681b1005e00041e283e5080a0b54009800d2095004e00081cf001a1cf2008c001078a015c0088013037e069408382b700a900460088013808200ba008c00d2b71001e53a802f000200444e683e5016e033c069800702ba255c49f80c70e4e44fc2f7814e800f00bc00080b701a6033c0ca8013034a06fc00889cd0f82001c02b8219050220dc10580ad039e1a3c342861b002e0de401282f705b6136200bc001019e003489e8fe5226a15c46764013805e000400889cd0f82015c1f28549011606840d8821903be0a8c05b80ad080a0034000802f01a6033c02b83e51bfa45ac89d8181056a026c16d800f0095004605b8195136e0004425800100261c9c00882cb000a033c003826f002e140c0658019013640ea00cc02f00020b6c26c80d3019e015c30883e5001a12ec02483730fda01a43d6810d10d6254440987f919220f8468a4017805e) (q (ReplayFast.packedGroup 2 0x15c1f280110a92000c00280070d661a140f681470dc61bc43778009001619ac0fe80730b720b0c139893b0c9a2284ab68034801700bc06480f3057a320a004c02f07ca00442a4800703da1bbc3788685028e0014001800901e60af407140098d4e1afc335829d1031001e000802f000a000c1f280110a92) (ReplayFast.packedGroup 0 0x13802d00060f9c00040039716000c30b803901ca0002001c001005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32577 : (runProg 6 (evenMask 217) (s32577,get4 s32577 0) p32577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  intro h16 h26 h31 h64 h70 h78 h80 h87 h90 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3143 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z971,(R (R (R Z4462 u26 26) u90 90) u126 126),Z971,Z971⟩,⟨(R u31 Z1594 31),Z5378,(R u31 Z1594 31),(R u31 Z1594 31)⟩,⟨(R u109 Z2327 109),Z6578,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z176,Z3464,Z7402,Z176⟩,⟨(R Z1090 u87 87),Z4791,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1869,(R Z5566 u87 87),Z1869,Z1869⟩,⟨(R u49 Z2531 49),(R Z6792 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z363,Z3710,Z7568,Z363⟩,⟨Z1206,(R Z4967 u87 87),Z1206,Z1206⟩,⟨Z2047,Z5653,Z2047,Z2047⟩,⟨Z2742,(R Z6933 u70 70),Z2742,Z2742⟩⟩,⟨⟨Z606,Z4088,(R Z7790 u64 64),Z606⟩,⟨Z1430,(R (R Z5239 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2202,Z5842,Z2202,Z2202⟩,⟨Z2876,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3232 u64 64),(R (R Z7326 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z998,Z4540,Z998,Z998⟩,⟨(R Z1677 u80 80),(R (R Z5439 u26 26) u90 90),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6717 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z193,Z3521,Z7428,Z193⟩,⟨Z1107,(R (R Z4830 u26 26) u90 90),Z1107,Z1107⟩,⟨Z1887,(R (R Z5592 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3764,Z7618,(R Z404 u80 80)⟩,⟨Z1223,Z4991,Z1223,Z1223⟩,⟨Z2063,Z5712,Z2063,Z2063⟩,⟨(R Z2784 u126 126),(R Z6961 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4240,(R Z7848 u64 64),(R u109 Z660 109)⟩,⟨(R u31 Z1467 31),Z5260,(R u31 Z1467 31),(R u31 Z1467 31)⟩,⟨(R u107 Z2230 107),Z6012,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),Z7109,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3309 124),(R (R Z7349 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1020,Z4624,Z1020,Z1020⟩,⟨Z1773,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1773,Z1773⟩,⟨(R Z2484 u80 80),Z6737,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z268 u14 14),Z3610,(R Z7473 u64 64),(R Z268 u14 14)⟩,⟨Z1132,(R Z4866 u126 126),Z1132,Z1132⟩,⟨Z1956,(R (R Z5610 u26 26) u90 90),Z1956,Z1956⟩,⟨(R Z2654 u60 60),Z6869,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u78 Z486 78),Z3830,Z7654,(R u78 Z486 78)⟩,⟨Z1270,Z5028,Z1270,Z1270⟩,⟨Z2085,Z5764,Z2085,Z2085⟩,⟨Z2827,(R (R Z7000 u64 64) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z4364 u126 126),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1519,(R Z5296 u126 126),Z1519,Z1519⟩,⟨(R u43 Z2251 43),(R Z6166 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7157 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z1037,Z4734,Z1037,Z1037⟩,⟨(R u107 Z1828 107),(R Z5534 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z333,Z3652,Z7522,Z333⟩,⟨Z1155,(R (R Z4924 u26 26) u90 90),Z1155,Z1155⟩,⟨(R Z1994 u70 70),(R (R (R Z5630 u26 26) u90 90) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2677,(R Z6897 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z556 107),Z3884,(R Z7686 u64 64),(R u107 Z556 107)⟩,⟨Z1389,Z5207,Z1389,Z1389⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5788 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R Z7028 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R Z908 u26 26),(R Z4420 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u31 Z1577 31),(R (R Z5343 u26 26) u90 90),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u45 Z2307 45),(R Z6346 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3093 124),(R (R Z7185 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3151 109),(R (R Z7311 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z985 u87 87),Z4472,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u31 Z1630 31),Z5398,(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R u45 Z2331 45),(R Z6650 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z180,Z3491,(R Z7410 u64 64),Z180⟩,⟨Z1095,Z4805,Z1095,Z1095⟩,⟨Z1875,(R Z5573 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2551 113),Z6797,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z372,Z3721,(R Z7577 u64 64),Z372⟩,⟨Z1210,(R (R Z4977 u87 87) u126 126),Z1210,Z1210⟩,⟨Z2051,Z5667,Z2051,Z2051⟩,⟨Z2754,(R Z6939 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R Z614 u80 80),Z4192,(R Z7822 u64 64),(R Z614 u80 80)⟩,⟨Z1444,(R (R Z5243 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2212 43),(R Z5848 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2880,Z7076,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3260 u95 95),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z1002,Z4560,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5473,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6724 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3545,Z7440,(R u1 Z200 1)⟩,⟨Z1111,(R (R (R Z4836 u26 26) u90 90) u126 126),Z1111,Z1111⟩,⟨(R u45 Z1892 45),(R (R Z5597 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R Z6838 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z429,Z3773,Z7627,Z429⟩,⟨Z1241,Z5002,Z1241,Z1241⟩,⟨Z2067,(R Z5723 u126 126),Z2067,Z2067⟩,⟨Z2789,(R Z6967 u70 70),Z2789,Z2789⟩⟩,⟨⟨(R u78 Z716 78),(R Z4260 u87 87),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u31 Z1477 31),Z5267,(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R u107 Z2236 107),(R Z6052 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),Z7114,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,(R (R Z7357 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1025,Z4648,Z1025,Z1025⟩,⟨Z1779,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2491 49),Z6742,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3616,(R Z7478 u64 64),(R Z273 u14 14)⟩,⟨(R Z1142 u70 70),Z4872,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1964,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1964,Z1964⟩,⟨(R u124 Z2663 124),Z6878,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z500,Z3861,Z7667,Z500⟩,⟨Z1293,(R Z5040 u126 126),Z1293,Z1293⟩,⟨Z2089,Z5769,Z2089,Z2089⟩,⟨(R Z2836 u87 87),(R Z7005 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4371 u26 26) u87 87) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1534,(R Z5308 u126 126),Z1534,Z1534⟩,⟨(R u107 Z2272 107),(R (R Z6248 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3041 107),(R Z7162 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z141,Z3392,(R (R Z7386 u16 16) u80 80),Z141⟩,⟨Z1041,Z4741,Z1041,Z1041⟩,⟨Z1849,(R (R Z5540 u87 87) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2519 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3671,(R Z7530 u64 64),(R Z347 u87 87)⟩,⟨(R u31 Z1159 31),Z4928,(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨Z2017,(R (R (R Z5636 u26 26) u90 90) u126 126),Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,(R (R Z3998 u26 26) u90 90),(R Z7753 u64 64),Z565⟩,⟨Z1400,Z5215,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5797,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2862 u64 64),(R (R Z7035 u64 64) u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4428 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u31 Z1581 31),(R (R Z5347 u26 26) u90 90),(R u31 Z1581 31),(R u31 Z1581 31)⟩,⟨(R u109 Z2313 109),(R Z6448 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3097 124),(R Z7237 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3177,(R (R Z7316 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z990,Z4496,Z990,Z990⟩,⟨Z1664,(R Z5417 u126 126),Z1664,Z1664⟩,⟨(R u45 Z2337 45),(R Z6686 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z185,Z3498,Z7414,Z185⟩,⟨Z1099,(R Z4815 u87 87),Z1099,Z1099⟩,⟨Z1879,(R Z5580 u87 87),Z1879,Z1879⟩,⟨(R u113 Z2555 113),Z6806,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z385,Z3739,Z7588,Z385⟩,⟨Z1215,(R (R Z4981 u26 26) u90 90),Z1215,Z1215⟩,⟨Z2055,(R Z5685 u126 126),Z2055,Z2055⟩,⟨Z2770,(R Z6943 u70 70),Z2770,Z2770⟩⟩,⟨⟨Z618,(R (R Z4204 u26 26) u90 90),(R Z7831 u64 64),Z618⟩,⟨(R u124 Z1448 124),Z5248,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2222 43),(R Z5862 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2884,(R Z7081 u64 64),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3295 124),(R (R Z7337 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1006,(R Z4582 u126 126),Z1006,Z1006⟩,⟨Z1749,Z5480,Z1749,Z1749⟩,⟨(R Z2456 u64 64),(R Z6728 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,Z7449,(R u65 Z233 65)⟩,⟨Z1115,Z4841,Z1115,Z1115⟩,⟨(R u109 Z1925 109),(R (R Z5601 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,(R Z6847 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z3800,Z7637,(R u65 Z446 65)⟩,⟨Z1245,Z5012,Z1245,Z1245⟩,⟨Z2077,(R Z5745 u126 126),Z2077,Z2077⟩,⟨Z2797,(R Z6975 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4280,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1501,Z5271,Z1501,Z1501⟩,⟨(R u107 Z2240 107),(R Z6068 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2963,Z7138,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,(R (R Z7363 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1029,Z4696,Z1029,Z1029⟩,⟨Z1784,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2507 113),Z6746,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3620,(R Z7487 u64 64),Z308⟩,⟨(R Z1146 u70 70),Z4879,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1972,(R (R Z5620 u26 26) u90 90),Z1972,Z1972⟩,⟨Z2667,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u43 Z519 43),Z3874,Z7673,(R u43 Z519 43)⟩,⟨(R Z1305 u90 90),(R Z5056 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2093,Z5774,Z2093,Z2093⟩,⟨Z2840,(R Z7020 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4382 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u78 Z1548 78),(R Z5328 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3079 124),Z7167,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z160,Z3401,(R (R (R Z7391 u16 16) u64 64) u80 80),Z160⟩,⟨Z1063,(R Z4770 u87 87),Z1063,Z1063⟩,⟨Z1858,(R Z5545 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2523 49),Z6780,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3680,(R Z7551 u64 64),(R Z351 u87 87)⟩,⟨(R u31 Z1163 31),Z4933,(R u31 Z1163 31),(R u31 Z1163 31)⟩,⟨Z2026,(R (R (R Z5641 u26 26) u90 90) u126 126),Z2026,Z2026⟩,⟨(R u113 Z2714 113),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4012,(R Z7765 u64 64),(R Z587 u16 16)⟩,⟨(R Z1409 u95 95),(R Z5225 u87 87),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2175,(R Z5816 u126 126),Z2175,Z2175⟩,⟨Z2867,(R (R Z7054 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4432 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u31 Z1585 31),Z5352,(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u109 Z2317 109),Z6472,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3102 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3182 u64 64),(R (R Z7321 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z994,Z4516,Z994,Z994⟩,⟨(R Z1673 u95 95),(R (R Z5433 u26 26) u90 90),(R Z1673 u95 95),(R Z1673 u95 95)⟩,⟨(R u109 Z2360 109),(R Z6708 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z189,Z3505,(R Z7422 u64 64),Z189⟩,⟨Z1103,(R (R Z4826 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1883,(R (R Z5588 u26 26) u90 90),Z1883,Z1883⟩,⟨Z2575,(R Z6817 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3760,Z7602,(R (R Z400 u70 70) u80 80)⟩,⟨Z1219,(R (R Z4986 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2059,Z5708,Z2059,Z2059⟩,⟨Z2779,(R Z6954 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4216,(R Z7841 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u124 Z1458 124),Z5252,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2226 107),Z5972,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2888,Z7098,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3299,(R (R Z7341 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1016,Z4596,Z1016,Z1016⟩,⟨Z1768,Z5498,Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),Z6733,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z251,Z3601,(R Z7460 u64 64),Z251⟩,⟨Z1125,Z4858,Z1125,Z1125⟩,⟨Z1943,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1943,Z1943⟩,⟨(R Z2650 u60 60),(R Z6855 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z463,Z3826,Z7647,Z463⟩,⟨(R Z1250 u87 87),Z5016,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2081,Z5757,Z2081,Z2081⟩,⟨Z2816,(R Z6979 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u31 Z736 31),(R (R Z4320 u26 26) u90 90),(R u31 Z736 31),(R u31 Z736 31)⟩,⟨(R Z1515 u95 95),Z5276,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u43 Z2244 43),(R (R Z6100 u64 64) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7143,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,(R (R Z7367 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1033,Z4718,Z1033,Z1033⟩,⟨(R u107 Z1815 107),(R Z5522 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z3637,Z7503,Z323⟩,⟨Z1151,Z4900,Z1151,Z1151⟩,⟨Z1983,(R (R Z5625 u26 26) u90 90),Z1983,Z1983⟩,⟨(R u124 Z2671 124),(R Z6889 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u107 Z547 107),Z3878,(R Z7677 u64 64),(R u107 Z547 107)⟩,⟨Z1362,Z5197,Z1362,Z1362⟩,⟨Z2098,Z5779,Z2098,Z2098⟩,⟨Z2846,(R Z7024 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R Z904 u26 26),(R Z4404 u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u31 Z1573 31),(R Z5339 u87 87),(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u45 Z2300 45),Z6316,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3085 124),(R (R Z7175 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨Z172,Z3437,(R (R (R Z7397 u16 16) u64 64) u80 80),Z172⟩,⟨Z1068,Z4774,Z1068,Z1068⟩,⟨Z1863,(R Z5550 u87 87),Z1863,Z1863⟩,⟨(R u49 Z2527 49),Z6786,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z356,Z3686,(R Z7563 u64 64),Z356⟩,⟨Z1167,Z4951,Z1167,Z1167⟩,⟨Z2038,(R (R Z5646 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u113 Z2725 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z593,Z4060,Z7782,Z593⟩,⟨Z1413,(R (R Z5235 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2196,(R Z5830 u126 126),Z2196,Z2196⟩,⟨Z2872,(R (R Z7062 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z959,(R (R Z4448 u26 26) u90 90),Z959,Z959⟩,⟨(R u31 Z1589 31),Z5372,(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨(R u109 Z2323 109),Z6478,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3108 45),(R (R Z7301 u16 16) u80 80),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3145 109),(R (R Z7307 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z982,(R (R (R Z4464 u26 26) u90 90) u126 126),Z982,Z982⟩,⟨Z1625,(R Z5380 u126 126),Z1625,Z1625⟩,⟨(R u109 Z2328 109),Z6580,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z177,Z3467,Z7405,Z177⟩,⟨(R Z1091 u87 87),Z4795,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1870,(R Z5567 u87 87),Z1870,Z1870⟩,⟨(R u49 Z2532 49),Z6793,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z365,Z3712,Z7569,Z365⟩,⟨Z1207,(R Z4968 u87 87),Z1207,Z1207⟩,⟨Z2048,Z5658,Z2048,Z2048⟩,⟨Z2748,(R Z6934 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z607,Z4104,Z7791,Z607⟩,⟨(R (R Z1435 u26 26) u60 60),(R (R Z5240 u26 26) u90 90),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2203,Z5843,Z2203,Z2203⟩,⟨Z2877,Z7068,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3239,(R (R Z7327 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z999,(R Z4548 u126 126),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6718 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z194,Z3522,Z7429,Z194⟩,⟨Z1108,(R (R Z4832 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1888,(R (R Z5593 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2603 113),Z6824,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3765,Z7619,(R (R Z405 u70 70) u80 80)⟩,⟨Z1238,Z4992,Z1238,Z1238⟩,⟨Z2064,Z5713,Z2064,Z2064⟩,⟨(R Z2785 u126 126),(R Z6962 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4246 u126 126),(R Z7850 u64 64),(R u109 Z663 109)⟩,⟨(R u31 Z1468 31),Z5262,(R u31 Z1468 31),(R u31 Z1468 31)⟩,⟨(R u107 Z2232 107),(R Z6026 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),Z7111,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3314 u126 126),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z1021,Z4632,Z1021,Z1021⟩,⟨Z1774,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1774,Z1774⟩,⟨(R Z2485 u80 80),Z6738,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z269 u14 14),Z3613,Z7474,(R Z269 u14 14)⟩,⟨Z1134,Z4867,Z1134,Z1134⟩,⟨Z1959,(R (R Z5611 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u124 Z2659 124),(R Z6873 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u78 Z492 78),Z3831,Z7656,(R u78 Z492 78)⟩,⟨(R Z1278 u26 26),Z5031,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2086,(R Z5766 u126 126),Z2086,Z2086⟩,⟨Z2830,(R Z7002 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z4368,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1521,(R Z5301 u126 126),Z1521,Z1521⟩,⟨(R u107 Z2269 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7158,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R (R Z7383 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1038,Z4736,Z1038,Z1038⟩,⟨(R u107 Z1830 107),(R Z5536 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2516 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3653,Z7525,Z335⟩,⟨(R u31 Z1156 31),Z4925,(R u31 Z1156 31),(R u31 Z1156 31)⟩,⟨(R Z1995 u70 70),(R (R Z5631 u26 26) u90 90),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2681,(R Z6898 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),Z3885,(R Z7687 u64 64),(R u107 Z557 107)⟩,⟨Z1390,(R (R Z5209 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5789,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2856,(R (R Z7030 u64 64) u70 70),Z2856,Z2856⟩⟩,⟨⟨Z921,(R (R Z4422 u26 26) u90 90),Z921,Z921⟩,⟨(R u31 Z1578 31),(R (R Z5344 u26 26) u90 90),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u45 Z2309 45),(R Z6348 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3094 124),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3153 u126 126),(R (R Z7313 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z986,Z4476,Z986,Z986⟩,⟨Z1636,Z5408,Z1636,Z1636⟩,⟨(R u45 Z2332 45),(R Z6670 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z181,Z3493,Z7411,Z181⟩,⟨Z1096,(R Z4811 u126 126),Z1096,Z1096⟩,⟨Z1876,(R Z5576 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2552 113),Z6801,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3722,Z7583,(R Z377 u16 16)⟩,⟨Z1211,(R Z4978 u87 87),Z1211,Z1211⟩,⟨Z2052,(R Z5670 u126 126),Z2052,Z2052⟩,⟨Z2757,(R Z6940 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z615,Z4196,(R Z7826 u64 64),Z615⟩,⟨Z1445,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2213 43),Z5849,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2881,Z7077,Z2881,Z2881⟩⟩⟩,⟨⟨⟨Z35,(R Z3261 u95 95),(R (R Z7333 u16 16) u80 80),Z35⟩,⟨Z1003,Z4568,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5474,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6725 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3546,Z7444,(R u1 Z206 1)⟩,⟨Z1112,(R (R Z4837 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u45 Z1898 45),(R (R Z5598 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2614 113),Z6839,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R Z7629 u64 64),(R u65 Z434 65)⟩,⟨Z1242,Z5003,Z1242,Z1242⟩,⟨Z2068,Z5727,Z2068,Z2068⟩,⟨Z2792,(R Z6968 u70 70),Z2792,Z2792⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4262 u26 26) u90 90),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1497,Z5268,Z1497,Z1497⟩,⟨(R u107 Z2237 107),(R Z6054 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,Z7115,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3324,(R (R Z7358 u16 16) u80 80),(R Z87 u70 70)⟩,⟨Z1026,Z4676,Z1026,Z1026⟩,⟨Z1780,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2495 49),Z6743,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3617,(R Z7482 u64 64),Z300⟩,⟨Z1143,(R Z4874 u126 126),Z1143,Z1143⟩,⟨Z1966,(R (R Z5616 u26 26) u90 90),Z1966,Z1966⟩,⟨Z2664,(R Z6880 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z503 78),Z3866,Z7668,(R u78 Z503 78)⟩,⟨(R Z1301 u90 90),Z5041,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2090,Z5770,Z2090,Z2090⟩,⟨(R Z2837 u87 87),(R (R Z7008 u64 64) u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5312 u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),(R (R Z6260 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),Z7163,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z156,Z3393,(R (R (R Z7387 u16 16) u64 64) u80 80),Z156⟩,⟨Z1042,Z4743,Z1042,Z1042⟩,⟨Z1850,(R Z5541 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2520 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z348,Z3672,Z7532,Z348⟩,⟨Z1160,Z4929,Z1160,Z1160⟩,⟨Z2018,(R (R Z5637 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z573,(R (R Z4000 u26 26) u90 90),Z7755,Z573⟩,⟨Z1401,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5798,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R (R Z7036 u64 64) u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4429 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u31 Z1582 31),(R (R Z5348 u26 26) u90 90),(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u109 Z2314 109),Z6458,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3099 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3179 u64 64),(R (R Z7317 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z991,(R Z4508 u126 126),Z991,Z991⟩,⟨Z1666,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1666,Z1666⟩,⟨(R u109 Z2356 109),(R Z6687 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z186,Z3500,Z7417,Z186⟩,⟨Z1100,(R Z4816 u87 87),Z1100,Z1100⟩,⟨Z1880,(R (R Z5582 u87 87) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2556 113),Z6809,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3756,Z7593,Z386⟩,⟨Z1216,(R (R Z4982 u26 26) u90 90),Z1216,Z1216⟩,⟨Z2056,(R Z5700 u126 126),Z2056,Z2056⟩,⟨Z2772,(R (R Z6945 u64 64) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u45 Z634 45),Z4206,(R Z7832 u64 64),(R u45 Z634 45)⟩,⟨(R u124 Z1449 124),Z5249,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2223 43),(R Z5864 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,Z7086,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3296 124),(R (R Z7338 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1007,(R Z4584 u126 126),Z1007,Z1007⟩,⟨Z1754,Z5483,Z1754,Z1754⟩,⟨(R Z2457 u16 16),(R (R Z6730 u64 64) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z237 65),Z3585,(R Z7452 u64 64),(R u65 Z237 65)⟩,⟨Z1121,(R Z4847 u126 126),Z1121,Z1121⟩,⟨(R u109 Z1930 109),(R (R Z5602 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z6849,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z449 65),Z3816,Z7639,(R u65 Z449 65)⟩,⟨Z1246,Z5013,Z1246,Z1246⟩,⟨Z2078,Z5746,Z2078,Z2078⟩,⟨Z2802,(R Z6976 u70 70),Z2802,Z2802⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4296,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1509,Z5272,Z1509,Z1509⟩,⟨(R u107 Z2241 107),(R Z6086 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2970 u26 26) u60 60),Z7139,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,(R (R Z7364 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1030,(R Z4704 u126 126),Z1030,Z1030⟩,⟨(R u43 Z1789 43),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3632,(R Z7488 u64 64),Z309⟩,⟨(R Z1147 u70 70),Z4884,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1975,(R (R Z5621 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u124 Z2668 124),(R Z6886 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u43 Z522 43),Z3875,Z7674,(R u43 Z522 43)⟩,⟨Z1306,(R Z5194 u87 87),Z1306,Z1306⟩,⟨Z2094,Z5775,Z2094,Z2094⟩,⟨Z2841,(R (R Z7021 u64 64) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4384 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1553 78),(R Z5329 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2277 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3080 124),(R Z7169 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z161,Z3417,(R (R Z7392 u16 16) u80 80),Z161⟩,⟨Z1064,(R (R Z4771 u26 26) u90 90),Z1064,Z1064⟩,⟨Z1859,(R Z5546 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2524 49),Z6781,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3682,Z7552,(R Z352 u87 87)⟩,⟨Z1164,(R Z4935 u126 126),Z1164,Z1164⟩,⟨Z2029,(R (R Z5642 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u113 Z2718 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4036,Z7776,(R Z588 u16 16)⟩,⟨Z1410,(R Z5230 u87 87),Z1410,Z1410⟩,⟨Z2176,Z5818,Z2176,Z2176⟩,⟨Z2868,(R (R Z7056 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z941,(R (R Z4436 u26 26) u90 90),Z941,Z941⟩,⟨(R u31 Z1586 31),Z5358,(R u31 Z1586 31),(R u31 Z1586 31)⟩,⟨(R u109 Z2320 109),Z6474,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3103 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3183,(R (R Z7322 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z995,Z4520,Z995,Z995⟩,⟨(R (R Z1674 u80 80) u95 95),(R (R Z5435 u26 26) u90 90),(R (R Z1674 u80 80) u95 95),(R (R Z1674 u80 80) u95 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6713 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z190,Z3506,Z7423,Z190⟩,⟨Z1104,(R (R Z4827 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1884,(R (R Z5589 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u49 Z2576 49),Z6819,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3761,(R Z7604 u64 64),(R (R Z401 u70 70) u80 80)⟩,⟨Z1220,(R (R Z4987 u26 26) u90 90),Z1220,Z1220⟩,⟨Z2060,Z5709,Z2060,Z2060⟩,⟨(R Z2781 u126 126),(R Z6955 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4220,(R Z7842 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u124 Z1459 124),(R Z5256 u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2227 107),Z5982,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2891,Z7101,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3300,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z1017,Z4600,Z1017,Z1017⟩,⟨Z1769,Z5499,Z1769,Z1769⟩,⟨Z2478,Z6734,Z2478,Z2478⟩⟩,⟨⟨Z257,Z3602,Z7468,Z257⟩,⟨Z1126,Z4859,Z1126,Z1126⟩,⟨Z1949,(R (R Z5607 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2651,Z6863,Z2651,Z2651⟩⟩,⟨⟨Z474,Z3827,Z7648,Z474⟩,⟨(R Z1251 u87 87),Z5017,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2082,(R Z5759 u126 126),Z2082,Z2082⟩,⟨Z2818,(R (R Z6981 u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨(R Z746 u16 16),Z4340,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1516 u95 95),(R Z5283 u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u43 Z2246 43),(R (R Z6108 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3015 43),Z7152,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1034,Z4720,Z1034,Z1034⟩,⟨(R u107 Z1818 107),(R (R Z5530 u87 87) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3639,Z7506,Z328⟩,⟨Z1152,(R Z4903 u126 126),Z1152,Z1152⟩,⟨(R Z1991 u70 70),(R (R Z5626 u26 26) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u124 Z2672 124),(R Z6892 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u107 Z548 107),Z3879,(R Z7681 u64 64),(R u107 Z548 107)⟩,⟨(R u31 Z1365 31),Z5198,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨Z2099,(R Z5781 u126 126),Z2099,Z2099⟩,⟨Z2847,(R Z7025 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R Z905 u26 26),(R Z4408 u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u31 Z1574 31),(R (R Z5340 u26 26) u90 90),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u45 Z2301 45),Z6332,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3089 124),(R (R Z7176 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z173,Z3439,Z7398,Z173⟩,⟨Z1076,(R Z4782 u126 126),Z1076,Z1076⟩,⟨Z1864,(R Z5551 u87 87),Z1864,Z1864⟩,⟨(R u49 Z2528 49),Z6788,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z3688,(R Z7565 u64 64),Z357⟩,⟨Z1201,(R (R Z4953 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2043,(R (R (R Z5648 u26 26) u90 90) u126 126),Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z594,(R Z4068 u87 87),Z7783,Z594⟩,⟨Z1418,(R (R Z5236 u26 26) u90 90),Z1418,Z1418⟩,⟨Z2199,Z5834,Z2199,Z2199⟩,⟨Z2873,(R (R Z7063 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z960,(R (R Z4452 u26 26) u90 90),Z960,Z960⟩,⟨(R u31 Z1590 31),Z5375,(R u31 Z1590 31),(R u31 Z1590 31)⟩,⟨(R u109 Z2324 109),(R Z6492 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3111 45),(R (R Z7302 u16 16) u80 80),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3147 109),(R (R Z7308 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z983 u87 87),(R (R Z4466 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u31 Z1626 31),Z5381,(R u31 Z1626 31),(R u31 Z1626 31)⟩,⟨Z2329,Z6582,Z2329,Z2329⟩⟩,⟨⟨Z178,Z3488,Z7406,Z178⟩,⟨Z1093,Z4798,Z1093,Z1093⟩,⟨Z1873,(R (R Z5570 u87 87) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2549 113),Z6794,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z366,Z3716,Z7572,Z366⟩,⟨Z1208,(R Z4969 u87 87),Z1208,Z1208⟩,⟨Z2049,(R Z5661 u126 126),Z2049,Z2049⟩,⟨Z2749,(R Z6936 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R Z612 u80 80),(R Z4116 u126 126),(R Z7793 u64 64),(R Z612 u80 80)⟩,⟨(R Z1438 u60 60),(R (R Z5241 u26 26) u90 90),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2204,(R Z5845 u126 126),Z2204,Z2204⟩,⟨Z2878,Z7070,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3242,(R (R Z7328 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1000,Z4552,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5442 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6719 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3524,Z7430,(R u1 Z195 1)⟩,⟨Z1109,(R (R Z4833 u26 26) u90 90),Z1109,Z1109⟩,⟨Z1889,(R (R Z5594 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2604 113),Z6825,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z3767,(R Z7622 u64 64),Z406⟩,⟨Z1239,(R Z5000 u126 126),Z1239,Z1239⟩,⟨Z2065,(R Z5715 u126 126),Z2065,Z2065⟩,⟨(R Z2786 u126 126),(R Z6965 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4248 u126 126),(R Z7851 u64 64),(R u109 Z664 109)⟩,⟨Z1471,Z5263,Z1471,Z1471⟩,⟨(R u107 Z2233 107),(R Z6028 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),Z7112,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3317,(R (R Z7353 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1022,Z4636,Z1022,Z1022⟩,⟨Z1775,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1775,Z1775⟩,⟨(R Z2486 u80 80),Z6739,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z271 u14 14),Z3614,Z7475,(R Z271 u14 14)⟩,⟨Z1136,Z4868,Z1136,Z1136⟩,⟨Z1961,(R (R Z5612 u26 26) u90 90),Z1961,Z1961⟩,⟨Z2661,Z6875,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z496 78),Z3847,Z7657,(R u78 Z496 78)⟩,⟨(R Z1279 u26 26),Z5032,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2087,Z5767,Z2087,Z2087⟩,⟨Z2834,(R Z7003 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R Z776 u95 95),(R (R (R Z4369 u26 26) u87 87) u90 90),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1523,(R Z5305 u126 126),Z1523,Z1523⟩,⟨(R u107 Z2270 107),(R (R Z6244 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7159,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R (R Z7384 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1039,(R (R Z4738 u26 26) u90 90),Z1039,Z1039⟩,⟨Z1833,(R Z5537 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2517 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z341,Z3654,Z7526,Z341⟩,⟨(R u31 Z1157 31),Z4926,(R u31 Z1157 31),(R u31 Z1157 31)⟩,⟨Z1996,(R (R Z5633 u26 26) u90 90),Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3886,(R Z7722 u64 64),(R u107 Z558 107)⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5791,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2859,(R Z7031 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z922,(R (R Z4424 u26 26) u90 90),Z922,Z922⟩,⟨(R u31 Z1579 31),(R (R Z5345 u26 26) u90 90),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u45 Z2310 45),Z6404,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3095 124),Z7228,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3165,(R (R Z7314 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z988 u87 87),Z4480,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5411,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z183,Z3495,Z7412,Z183⟩,⟨Z1097,(R (R (R Z4813 u26 26) u87 87) u90 90),Z1097,Z1097⟩,⟨Z1877,(R Z5577 u87 87),Z1877,Z1877⟩,⟨(R u113 Z2553 113),Z6802,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3733,Z7584,(R Z378 u16 16)⟩,⟨Z1213,(R (R Z4979 u26 26) u90 90),Z1213,Z1213⟩,⟨Z2053,Z5671,Z2053,Z2053⟩,⟨Z2759,(R Z6941 u70 70),Z2759,Z2759⟩⟩,⟨⟨(R Z616 u80 80),(R Z4200 u87 87),Z7827,(R Z616 u80 80)⟩,⟨(R u124 Z1446 124),(R (R Z5246 u26 26) u90 90),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2214 43),(R Z5852 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2882,Z7078,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3262 u95 95),(R (R Z7334 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1004,Z4572,Z1004,Z1004⟩,⟨Z1731,Z5477,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6726 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3553,Z7447,(R u65 Z231 65)⟩,⟨Z1113,Z4838,Z1113,Z1113⟩,⟨(R u109 Z1918 109),(R (R Z5599 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3794,(R Z7631 u64 64),(R u65 Z437 65)⟩,⟨Z1243,(R Z5010 u126 126),Z1243,Z1243⟩,⟨Z2069,Z5742,Z2069,Z2069⟩,⟨Z2795,(R (R Z6970 u64 64) u70 70),Z2795,Z2795⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4264 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1499,Z5269,Z1499,Z1499⟩,⟨(R u107 Z2238 107),(R Z6056 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,Z7119,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,Z3325,(R (R Z7359 u16 16) u80 80),Z88⟩,⟨Z1027,Z4680,Z1027,Z1027⟩,⟨Z1781,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z6744,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z302,Z3618,Z7483,Z302⟩,⟨(R Z1144 u70 70),Z4876,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1967,(R (R Z5617 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u124 Z2665 124),(R Z6882 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z509 u90 90),Z3868,Z7669,(R Z509 u90 90)⟩,⟨(R Z1302 u90 90),Z5047,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2091,(R Z5772 u126 126),Z2091,Z2091⟩,⟨(R Z2838 u87 87),(R Z7016 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4376 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5314 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6278 u16 16) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u107 Z3044 107),Z7164,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z158,Z3395,(R (R Z7388 u16 16) u80 80),Z158⟩,⟨Z1044,Z4746,Z1044,Z1044⟩,⟨Z1853,(R Z5543 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2521 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3675,Z7533,(R Z349 u87 87)⟩,⟨Z1161,Z4930,Z1161,Z1161⟩,⟨Z2020,(R (R Z5638 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z579,Z4004,(R Z7758 u64 64),Z579⟩,⟨(R Z1407 u95 95),(R Z5223 u87 87),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5807,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),Z7044,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z932,(R (R Z4430 u26 26) u90 90),Z932,Z932⟩,⟨(R u31 Z1583 31),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u31 Z1583 31),(R u31 Z1583 31)⟩,⟨(R u109 Z2315 109),Z6460,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3100 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3180 u64 64),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z992,Z4512,Z992,Z992⟩,⟨Z1669,(R (R Z5431 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u109 Z2357 109),(R Z6688 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z187,Z3501,Z7419,Z187⟩,⟨Z1101,(R Z4817 u87 87),Z1101,Z1101⟩,⟨Z1881,(R (R Z5586 u87 87) u126 126),Z1881,Z1881⟩,⟨(R u113 Z2557 113),Z6811,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,Z3758,Z7599,Z389⟩,⟨Z1217,(R (R Z4983 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2057,Z5701,Z2057,Z2057⟩,⟨Z2773,(R Z6949 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4208,(R Z7836 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1456,Z5250,Z1456,Z1456⟩,⟨(R u43 Z2224 43),(R Z5871 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2886,Z7089,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3297 124),(R (R Z7339 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1008,Z4588,Z1008,Z1008⟩,⟨Z1755,Z5487,Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),Z6731,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3598,Z7455,(R u65 Z239 65)⟩,⟨Z1122,Z4848,Z1122,Z1122⟩,⟨(R u109 Z1931 109),(R (R Z5603 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2640,Z6850,Z2640,Z2640⟩⟩,⟨⟨Z455,Z3817,Z7645,Z455⟩,⟨Z1247,Z5014,Z1247,Z1247⟩,⟨Z2079,(R Z5748 u126 126),Z2079,Z2079⟩,⟨Z2807,(R Z6977 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4312,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R Z1513 u95 95),Z5273,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨Z2242,(R Z6088 u70 70),Z2242,Z2242⟩,⟨(R u124 Z2975 124),Z7140,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R (R Z7365 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1031,Z4708,Z1031,Z1031⟩,⟨(R u43 Z1792 43),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2509 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3633,Z7492,Z310⟩,⟨Z1149,Z4885,Z1149,Z1149⟩,⟨Z1980,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1980,Z1980⟩,⟨(R u124 Z2669 124),(R Z6887 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u107 Z542 107),Z3876,Z7675,(R u107 Z542 107)⟩,⟨Z1360,(R (R Z5195 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2095,(R Z5777 u126 126),Z2095,Z2095⟩,⟨Z2843,(R Z7022 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4388 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1559 78),(R Z5330 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6302,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3082 124),(R Z7172 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z164,Z3433,(R (R (R Z7394 u16 16) u64 64) u80 80),Z164⟩,⟨Z1065,Z4772,Z1065,Z1065⟩,⟨Z1860,(R Z5547 u87 87),Z1860,Z1860⟩,⟨(R u49 Z2525 49),Z6783,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z353,Z3683,(R Z7556 u64 64),Z353⟩,⟨(R u31 Z1165 31),Z4936,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2032,(R (R Z5643 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2719 113),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4048,Z7777,(R Z590 u16 16)⟩,⟨(R Z1411 u95 95),(R (R Z5233 u87 87) u126 126),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2177,Z5819,Z2177,Z2177⟩,⟨Z2869,(R (R Z7058 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z957,(R (R Z4440 u26 26) u90 90),Z957,Z957⟩,⟨(R u31 Z1587 31),Z5362,(R u31 Z1587 31),(R u31 Z1587 31)⟩,⟨(R u109 Z2321 109),Z6476,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3104 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3184 u64 64),(R (R Z7323 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z996,Z4524,Z996,Z996⟩,⟨(R (R Z1675 u80 80) u95 95),(R (R Z5437 u26 26) u90 90),(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z191,Z3517,Z7424,Z191⟩,⟨Z1105,(R (R Z4828 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1885,(R (R Z5590 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u49 Z2579 49),Z6820,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3762,Z7612,(R Z402 u70 70)⟩,⟨Z1221,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1221,Z1221⟩,⟨Z2061,Z5710,Z2061,Z2061⟩,⟨(R Z2782 u126 126),(R Z6956 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4224,(R Z7845 u64 64),(R u109 Z657 109)⟩,⟨(R Z1460 u90 90),Z5257,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2228 107),Z5984,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2892,Z7102,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3307 124),(R (R Z7344 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1018,Z4604,Z1018,Z1018⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,⟨Z2482,Z6735,Z2482,Z2482⟩⟩,⟨⟨Z260,Z3603,Z7470,Z260⟩,⟨Z1128,Z4861,Z1128,Z1128⟩,⟨Z1950,(R (R Z5608 u26 26) u90 90),Z1950,Z1950⟩,⟨(R Z2652 u60 60),Z6865,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3828,Z7650,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1252 u87 87),(R Z5019 u126 126),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2083,Z5760,Z2083,Z2083⟩,⟨Z2819,(R (R Z6991 u64 64) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R Z772 u80 80),Z4344,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1517,(R Z5290 u126 126),Z1517,Z1517⟩,⟨(R u43 Z2247 43),Z6122,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),Z7154,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,(R (R Z7377 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1035,(R Z4730 u126 126),Z1035,Z1035⟩,⟨(R u107 Z1819 107),(R Z5531 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z330,Z3641,Z7507,Z330⟩,⟨(R u31 Z1153 31),Z4921,(R u31 Z1153 31),(R u31 Z1153 31)⟩,⟨(R Z1992 u70 70),(R (R Z5627 u26 26) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2673,(R Z6895 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z551 107),Z3880,Z7682,(R u107 Z551 107)⟩,⟨(R u31 Z1371 31),Z5203,(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨Z2100,(R Z5784 u126 126),Z2100,Z2100⟩,⟨Z2850,(R (R Z7026 u64 64) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z906,(R (R Z4414 u87 87) u126 126),Z906,Z906⟩,⟨(R u31 Z1575 31),(R (R Z5341 u26 26) u90 90),(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u45 Z2305 45),Z6334,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3091 124),(R (R Z7182 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z174,Z3460,Z7399,Z174⟩,⟨Z1077,Z4787,Z1077,Z1077⟩,⟨Z1866,(R (R Z5557 u87 87) u126 126),Z1866,Z1866⟩,⟨(R u49 Z2529 49),Z6789,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z359,Z3707,(R Z7566 u64 64),Z359⟩,⟨Z1204,Z4957,Z1204,Z1204⟩,⟨Z2044,(R (R Z5649 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2731,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z599,(R (R Z4072 u26 26) u90 90),Z7784,Z599⟩,⟨Z1419,(R (R Z5237 u26 26) u90 90),Z1419,Z1419⟩,⟨Z2200,(R Z5837 u126 126),Z2200,Z2200⟩,⟨Z2874,(R (R Z7064 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z962,(R (R Z4454 u26 26) u90 90),Z962,Z962⟩,⟨(R u31 Z1591 31),Z5376,(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u109 Z2325 109),Z6554,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3115 45),(R (R Z7303 u16 16) u80 80),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3150 109),(R (R Z7310 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z984 u87 87),(R (R Z4468 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u31 Z1627 31),Z5393,(R u31 Z1627 31),(R u31 Z1627 31)⟩,⟨(R u45 Z2330 45),Z6588,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z179,Z3489,Z7407,Z179⟩,⟨(R Z1094 u87 87),Z4804,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1874,(R Z5572 u87 87),Z1874,Z1874⟩,⟨(R u113 Z2550 113),Z6796,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z369,Z3719,Z7574,Z369⟩,⟨Z1209,(R Z4972 u87 87),Z1209,Z1209⟩,⟨Z2050,Z5662,Z2050,Z2050⟩,⟨Z2750,(R Z6937 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z613 u80 80),Z4120,(R Z7795 u64 64),(R Z613 u80 80)⟩,⟨(R (R Z1439 u26 26) u60 60),(R (R Z5242 u26 26) u90 90),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨Z2206,Z5846,Z2206,Z2206⟩,⟨Z2879,Z7075,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3258,(R (R Z7330 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1001,Z4556,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5455,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6722 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3528,(R Z7433 u64 64),(R u1 Z199 1)⟩,⟨Z1110,(R (R Z4834 u26 26) u90 90),Z1110,Z1110⟩,⟨Z1890,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z6828 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,(R Z7626 u64 64),(R u1 Z414 1)⟩,⟨Z1240,Z5001,Z1240,Z1240⟩,⟨Z2066,Z5716,Z2066,Z2066⟩,⟨Z2787,(R Z6966 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z703 78),Z4252,(R Z7852 u64 64),(R u78 Z703 78)⟩,⟨Z1474,(R Z5266 u126 126),Z1474,Z1474⟩,⟨(R u107 Z2234 107),(R Z6044 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),Z7113,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,(R (R Z7356 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1023,(R Z4644 u126 126),Z1023,Z1023⟩,⟨Z1778,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1778,Z1778⟩,⟨(R u49 Z2490 49),Z6741,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3615,Z7476,(R Z272 u14 14)⟩,⟨Z1139,Z4871,Z1139,Z1139⟩,⟨Z1962,(R (R Z5613 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u124 Z2662 124),(R Z6877 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u78 Z498 78),Z3854,(R Z7659 u64 64),(R u78 Z498 78)⟩,⟨Z1292,Z5035,Z1292,Z1292⟩,⟨Z2088,Z5768,Z2088,Z2088⟩,⟨(R Z2835 u87 87),(R Z7004 u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1528,Z5306,Z1528,Z1528⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6246 u16 16) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3037 107),Z7160,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z139,Z3388,(R (R Z7385 u16 16) u80 80),Z139⟩,⟨Z1040,Z4739,Z1040,Z1040⟩,⟨Z1837,(R Z5538 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2518 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z344,Z3658,Z7527,Z344⟩,⟨Z1158,Z4927,Z1158,Z1158⟩,⟨Z2006,(R (R Z5634 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u49 Z2688 49),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,(R Z3996 u87 87),Z7735,Z559⟩,⟨Z1395,Z5214,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5792,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7033 u64 64) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z928,(R (R Z4426 u26 26) u90 90),Z928,Z928⟩,⟨(R u31 Z1580 31),(R (R Z5346 u26 26) u90 90),(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u45 Z2312 45),Z6416,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3096 124),Z7232,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3176,(R (R Z7315 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z989,Z4484,Z989,Z989⟩,⟨Z1662,Z5414,Z1662,Z1662⟩,⟨(R u45 Z2335 45),(R Z6685 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z184,Z3496,Z7413,Z184⟩,⟨Z1098,(R Z4814 u87 87),Z1098,Z1098⟩,⟨Z1878,(R (R Z5579 u87 87) u126 126),Z1878,Z1878⟩,⟨(R u113 Z2554 113),(R Z6805 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3735,(R Z7587 u64 64),(R Z379 u16 16)⟩,⟨Z1214,(R (R Z4980 u26 26) u90 90),Z1214,Z1214⟩,⟨Z2054,(R Z5678 u126 126),Z2054,Z2054⟩,⟨Z2764,(R Z6942 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4202 u26 26) u90 90),(R Z7829 u64 64),(R Z617 u80 80)⟩,⟨Z1447,Z5247,Z1447,Z1447⟩,⟨(R u43 Z2217 43),Z5859,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2883,Z7079,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3263 u95 95),(R (R Z7336 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1005,Z4576,Z1005,Z1005⟩,⟨Z1742,(R Z5479 u126 126),Z1742,Z1742⟩,⟨Z2435,(R Z6727 u70 70),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3581,Z7448,(R u65 Z232 65)⟩,⟨Z1114,Z4839,Z1114,Z1114⟩,⟨(R u109 Z1924 109),(R (R Z5600 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z6844,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3799,(R Z7632 u64 64),(R u65 Z440 65)⟩,⟨Z1244,Z5011,Z1244,Z1244⟩,⟨Z2076,Z5743,Z2076,Z2076⟩,⟨Z2796,(R Z6973 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4268,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1500,Z5270,Z1500,Z1500⟩,⟨(R u107 Z2239 107),(R Z6066 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,(R Z7127 u64 64),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z1028,Z4692,Z1028,Z1028⟩,⟨Z1782,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6745,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z305,Z3619,(R Z7485 u64 64),Z305⟩,⟨(R Z1145 u70 70),Z4878,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1969,(R (R Z5619 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2666,(R Z6883 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z512,Z3873,(R Z7672 u64 64),Z512⟩,⟨(R Z1304 u90 90),Z5053,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2092,Z5773,Z2092,Z2092⟩,⟨(R Z2839 u87 87),(R Z7018 u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4380 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1547,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1547,Z1547⟩,⟨(R u107 Z2275 107),(R (R Z6282 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3045 107),(R Z7166 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z159,Z3399,(R (R Z7389 u16 16) u80 80),Z159⟩,⟨Z1045,Z4747,Z1045,Z1045⟩,⟨Z1856,(R Z5544 u87 87),Z1856,Z1856⟩,⟨Z2522,Z6779,Z2522,Z2522⟩⟩,⟨⟨(R Z350 u87 87),Z3677,Z7548,(R Z350 u87 87)⟩,⟨(R u31 Z1162 31),Z4932,(R u31 Z1162 31),(R u31 Z1162 31)⟩,⟨Z2021,(R (R Z5639 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4008,(R Z7762 u64 64),(R Z586 u16 16)⟩,⟨(R Z1408 u95 95),(R Z5224 u87 87),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2155,Z5813,Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R (R Z7053 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4431 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u31 Z1584 31),(R (R Z5351 u26 26) u90 90),(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u109 Z2316 109),Z6470,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3101 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3181 u64 64),(R (R Z7320 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z993,Z4514,Z993,Z993⟩,⟨(R (R Z1672 u80 80) u95 95),(R (R Z5432 u26 26) u90 90),(R (R Z1672 u80 80) u95 95),(R (R Z1672 u80 80) u95 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6690,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z188,Z3503,Z7420,Z188⟩,⟨Z1102,(R (R Z4824 u87 87) u126 126),Z1102,Z1102⟩,⟨Z1882,(R (R Z5587 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2558 113),Z6812,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z398,Z3759,Z7601,Z398⟩,⟨Z1218,(R (R Z4985 u26 26) u90 90),Z1218,Z1218⟩,⟨Z2058,(R Z5707 u126 126),Z2058,Z2058⟩,⟨Z2776,(R Z6950 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4212,(R Z7839 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u124 Z1457 124),Z5251,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2225 43),Z5960,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2887,Z7090,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3298,(R (R Z7340 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1009,Z4592,Z1009,Z1009⟩,⟨Z1756,Z5490,Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6732 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z244 u70 70),Z3599,Z7457,(R Z244 u70 70)⟩,⟨Z1123,Z4854,Z1123,Z1123⟩,⟨Z1939,(R (R Z5604 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2647,Z6851,Z2647,Z2647⟩⟩,⟨⟨Z459,Z3823,Z7646,Z459⟩,⟨(R Z1249 u87 87),Z5015,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2080,(R Z5752 u126 126),Z2080,Z2080⟩,⟨Z2815,(R Z6978 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z724,(R (R Z4318 u26 26) u90 90),Z724,Z724⟩,⟨(R Z1514 u95 95),(R Z5275 u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u43 Z2243 43),(R (R Z6098 u64 64) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),Z7142,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R (R Z7366 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1032,(R Z4716 u126 126),Z1032,Z1032⟩,⟨Z1807,(R Z5521 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2510 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z320,Z3635,Z7502,Z320⟩,⟨(R u31 Z1150 31),Z4894,(R u31 Z1150 31),(R u31 Z1150 31)⟩,⟨Z1981,(R (R Z5624 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2670,(R Z6888 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z545 107),Z3877,Z7676,(R u107 Z545 107)⟩,⟨(R u31 Z1361 31),Z5196,(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨Z2096,Z5778,Z2096,Z2096⟩,⟨Z2844,(R Z7023 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z883,(R Z4392 u87 87),Z883,Z883⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5335 u87 87),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2299 45),Z6304,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3083 124),(R (R Z7174 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z165,Z3434,(R (R (R Z7396 u16 16) u64 64) u80 80),Z165⟩,⟨Z1067,Z4773,Z1067,Z1067⟩,⟨Z1862,(R (R Z5549 u87 87) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2526 49),Z6784,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z354,Z3684,(R Z7560 u64 64),Z354⟩,⟨(R u31 Z1166 31),(R (R Z4939 u26 26) u90 90),(R u31 Z1166 31),(R u31 Z1166 31)⟩,⟨Z2035,(R (R (R Z5645 u26 26) u90 90) u126 126),Z2035,Z2035⟩,⟨(R u113 Z2720 113),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4056,(R Z7781 u64 64),(R Z591 u16 16)⟩,⟨(R Z1412 u95 95),(R Z5234 u87 87),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2178,Z5828,Z2178,Z2178⟩,⟨Z2870,(R (R Z7059 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z958,(R (R Z4444 u26 26) u90 90),Z958,Z958⟩,⟨(R u31 Z1588 31),Z5363,(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u109 Z2322 109),Z6477,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R (R Z7300 u16 16) u80 80),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3211,(R (R Z7325 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z997,Z4536,Z997,Z997⟩,⟨(R (R Z1676 u80 80) u95 95),(R (R Z5438 u26 26) u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6716 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z192,Z3519,Z7425,Z192⟩,⟨Z1106,(R (R Z4829 u26 26) u90 90),Z1106,Z1106⟩,⟨Z1886,(R (R Z5591 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u49 Z2588 49),Z6822,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3763,(R Z7617 u64 64),(R (R Z403 u70 70) u80 80)⟩,⟨Z1222,(R (R Z4990 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2062,Z5711,Z2062,Z2062⟩,⟨Z2783,(R Z6959 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u109 Z659 109),Z4236,(R Z7847 u64 64),(R u109 Z659 109)⟩,⟨Z1466,Z5258,Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z5994,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,Z7104,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3308 124),(R (R Z7347 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1019,Z4620,Z1019,Z1019⟩,⟨Z1772,(R Z5508 u126 126),Z1772,Z1772⟩,⟨(R Z2483 u80 80),Z6736,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z263,Z3609,Z7471,Z263⟩,⟨Z1130,Z4864,Z1130,Z1130⟩,⟨Z1955,(R (R Z5609 u26 26) u90 90),Z1955,Z1955⟩,⟨(R Z2653 u60 60),(R Z6868 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3829,(R Z7651 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1253,Z5020,Z1253,Z1253⟩,⟨Z2084,Z5763,Z2084,Z2084⟩,⟨Z2821,(R Z6996 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z4356,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1518 u95 95),Z5293,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u43 Z2249 43),Z6148,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7155,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R (R Z7379 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1036,(R Z4732 u126 126),Z1036,Z1036⟩,⟨(R u107 Z1827 107),(R Z5532 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),(R (R Z6770 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z331,Z3649,(R Z7511 u64 64),Z331⟩,⟨Z1154,(R Z4923 u87 87),Z1154,Z1154⟩,⟨(R Z1993 u70 70),(R (R Z5628 u26 26) u90 90),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u124 Z2674 124),(R Z6896 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u107 Z554 107),Z3881,(R Z7684 u64 64),(R u107 Z554 107)⟩,⟨Z1388,(R Z5206 u126 126),Z1388,Z1388⟩,⟨Z2101,Z5785,Z2101,Z2101⟩,⟨Z2852,(R Z7027 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4416 u87 87) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u31 Z1576 31),(R (R Z5342 u26 26) u90 90),(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u45 Z2306 45),Z6336,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3092 124),(R (R Z7184 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z175,Z3463,Z7401,Z175⟩,⟨(R Z1089 u87 87),Z4789,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1867,(R (R Z5564 u87 87) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2530 49),Z6790,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,Z3708,Z7567,Z360⟩,⟨Z1205,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1205,Z1205⟩,⟨Z2046,(R (R (R Z5652 u26 26) u90 90) u126 126),Z2046,Z2046⟩,⟨Z2734,(R Z6932 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z605,Z4076,(R Z7786 u64 64),Z605⟩,⟨Z1421,(R (R Z5238 u26 26) u90 90),Z1421,Z1421⟩,⟨Z2201,Z5839,Z2201,Z2201⟩,⟨Z2875,(R (R Z7065 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z970,(R (R Z4456 u26 26) u90 90),Z970,Z970⟩,⟨(R u31 Z1592 31),Z5377,(R u31 Z1592 31),(R u31 Z1592 31)⟩,⟨(R u109 Z2326 109),Z6574,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3121 45),(R (R Z7304 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32577 ok32577)
