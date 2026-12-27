import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s10661 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 6510288921) (lf 109961363914776) (lf 77978150488493595035746308)) (node (lf 10134659219) (lf 16443547813) (lf 14227767340) (lf 10134659219)) (node (lf 1892519) (lf 1139548161054703836) (lf 91268860657676) (lf 1892519)) (node (lf 8560262138234951729288) (lf 3441021) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 9463472261) (lf 2056413) (lf 112155286732828) (lf 9463472261)) (node (lf 2080579607) (lf 1941613) (lf 12483166266) (lf 2080579607)) (node (lf 12550824083) (lf 3424537) (lf 97866467393556) (lf 12550824083)) (node (lf 12322920481182758551566) (lf 1597492) (lf 12322920481182758551566) (lf 12322920481182758551566))) (node (node (lf 40134926016521) (lf 16980386013) (lf 86864908615710) (lf 40134926016521)) (node (lf 2080612379) (lf 1657386792662171728) (lf 9372081008709192351820) (lf 2080612379)) (node (lf 11585104749883086422042) (lf 3178821) (lf 1900648) (lf 11585104749883086422042)) (node (lf 62127843385361) (lf 229392) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 42334217805837) (lf 1892581) (lf 10604118046) (lf 42334217805837)) (node (lf 1288046537603203086) (lf 8523849851) (lf 5460866824533992112136) (lf 1288046537603203086)) (node (lf 125908377215173) (lf 3375457) (lf 125908377215173) (lf 125908377215173)) (node (lf 729159) (lf 711652306021744664) (lf 729159) (lf 729159)))) (node (node (node (lf 1335429) (lf 14564368537) (lf 10201464856) (lf 1335429)) (node (lf 801725406134829203) (lf 16577798375) (lf 17046683692) (lf 801725406134829203)) (node (lf 2751766537) (lf 17114775790) (lf 130851279847436) (lf 2751766537)) (node (lf 1679437) (lf 3359103) (lf 1679437) (lf 1679437))) (node (node (lf 10000375941) (lf 6510321749) (lf 12482723868) (lf 10000375941)) (node (lf 1253527) (lf 68726792233005) (lf 113263120072776) (lf 1253527)) (node (lf 3557187605) (lf 3473693) (lf 93469494558756) (lf 3557187605)) (node (lf 1712209) (lf 13826023502) (lf 1712209) (lf 1712209))) (node (node (lf 83572078723204) (lf 1843297) (lf 86868935213086) (lf 83572078723204)) (node (lf 10671579283) (lf 2007157) (lf 138552290541646) (lf 10671579283)) (node (lf 2072763) (lf 3457357) (lf 127554355527716) (lf 2072763)) (node (lf 123709085573321) (lf 360464) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 112159649513604) (lf 1990887) (lf 9372080983420424912926) (lf 112159649513604)) (node (lf 319523) (lf 16980598971) (lf 8559955857719852957704) (lf 319523)) (node (lf 13893181639) (lf 3514795) (lf 13893181639) (lf 13893181639)) (node (lf 581655) (lf 10200776728) (lf 581655) (lf 581655)))) (node (node (node (lf 1204363) (lf 761931) (lf 86864908501020) (lf 1204363)) (node (lf 46732801155093) (lf 62129453998121) (lf 14227767348) (lf 46732801155093)) (node (lf 12550758539) (lf 3178765) (lf 129751768203276) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 3506559) (lf 100344827939107644646129676) (lf 100344827939107644646129676))) (node (node (lf 13221798021) (lf 6241820749) (lf 13825064988) (lf 13221798021)) (node (lf 1253401) (lf 69826572574799) (lf 138551887888456) (lf 1253401)) (node (lf 7852171285) (lf 3440927) (lf 1359910) (lf 7852171285)) (node (lf 62128917192783) (lf 1597552) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 109961364447364) (lf 193520556802128) (lf 9371783745845017919518) (lf 109961364447364)) (node (lf 837756402512576650) (lf 138554908754148) (lf 138552693194836) (lf 837756402512576650)) (node (lf 565315) (lf 3457359) (lf 565315) (lf 565315)) (node (lf 12544200349672429617172) (lf 13422362640) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 9961593097067773902854) (lf 8929278100447367282850) (lf 15033172008) (lf 9961593097067773902854)) (node (lf 1466531) (lf 16846250171) (lf 130851011411976) (lf 1466531)) (node (lf 1646665) (lf 3457393) (lf 1646665) (lf 1646665)) (node (lf 1777815) (lf 83566373699608) (lf 1777815) (lf 1777815)))) (node (node (node (lf 7158066364012550996100) (lf 614427) (lf 327708) (lf 7158066364012550996100)) (node (lf 83572884127876) (lf 15638249672) (lf 17046683700) (lf 83572884127876)) (node (lf 1400999) (lf 3457297) (lf 93468420816916) (lf 1400999)) (node (lf 130306155323533) (lf 13087473688) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 11208302727) (lf 6241755165) (lf 139646433361948) (lf 11208302727)) (node (lf 118757524684948) (lf 17114718439) (lf 123158993305676) (lf 118757524684948)) (node (lf 16510140566) (lf 3162411) (lf 1392682) (lf 16510140566)) (node (lf 53331750395921) (lf 83564762955792) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 1155085) (lf 15101296856) (lf 113260301500446) (lf 1155085)) (node (lf 1279072873654468620) (lf 17114783987) (lf 16912449648) (lf 1279072873654468620)) (node (lf 1613893) (lf 3490133) (lf 1613893) (lf 1613893)) (node (lf 990910679573102740) (lf 917520) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 10035389073414974177288) (lf 15638241445) (lf 139646432870444) (lf 10035389073414974177288)) (node (lf 125355399856260) (lf 1711436586065756252) (lf 81373255860236) (lf 125355399856260)) (node (lf 114912455598217) (lf 3219847) (lf 114912455598217) (lf 114912455598217)) (node (lf 6510288981) (lf 10200907800) (lf 6510288981) (lf 6510288981))))) (node (node (node (node (lf 1106053) (lf 5973286937) (lf 113259898847256) (lf 1106053)) (node (lf 10403094675) (lf 15369543845) (lf 15033172012) (lf 10403094675)) (node (lf 2751782949) (lf 1720444884832141422) (lf 107761535320076) (lf 2751782949)) (node (lf 8560262142083443753096) (lf 3473789) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 10000343173) (lf 1810587) (lf 7516618780) (lf 10000343173)) (node (lf 10268893331) (lf 68727060930637) (lf 1135009369001164858) (lf 10268893331)) (node (lf 16308986035) (lf 3375389) (lf 9003074038853966594068) (lf 16308986035)) (node (lf 12322920481182758518798) (lf 13087752250) (lf 12322920481182758518798) (lf 12322920481182758518798))) (node (node (lf 40134926082057) (lf 14832804045) (lf 1008893184392396830) (lf 40134926082057)) (node (lf 1946378259) (lf 1657386792527921232) (lf 116562057658446) (lf 1946378259)) (node (lf 12550824107) (lf 3293509) (lf 1933420) (lf 12550824107)) (node (lf 62128917192721) (lf 10603446288) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 81000834017446539126980612) (lf 1925349) (lf 1134993975838375966) (lf 81000834017446539126980612)) (node (lf 10671571094) (lf 8389615675) (lf 76974940848136) (lf 10671571094)) (node (lf 125908377247941) (lf 3408225) (lf 125908377247941) (lf 125908377247941)) (node (lf 974937) (lf 837753097467166744) (lf 974937) (lf 974937)))) (node (node (node (lf 1597573) (lf 15101272265) (lf 138548666662936) (lf 1597573)) (node (lf 1220629) (lf 15638257863) (lf 12482723892) (lf 1220629)) (node (lf 7046766629) (lf 140204511772910) (lf 134149814779916) (lf 7046766629)) (node (lf 42336231399437) (lf 3383707) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 11074117765) (lf 6510321741) (lf 109958679560220) (lf 11074117765)) (node (lf 10671546515) (lf 138554371817676) (lf 116561655005256) (lf 10671546515)) (node (lf 64324987412501) (lf 3490077) (lf 127554355527716) (lf 64324987412501)) (node (lf 53331750412365) (lf 14228676692) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 900803497552822404) (lf 1585320401323098192) (lf 10603626526) (lf 900803497552822404)) (node (lf 10671579275) (lf 68727329415221) (lf 9372081009808703979598) (lf 10671579275)) (node (lf 2064570) (lf 3490125) (lf 127554489745446) (lf 2064570)) (node (lf 123709085556937) (lf 426000) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 13691363460) (lf 1892547) (lf 360488) (lf 13691363460)) (node (lf 352291) (lf 17114816755) (lf 90169080578056) (lf 352291)) (node (lf 15503794375) (lf 3539297) (lf 15503794375) (lf 15503794375)) (node (lf 974871) (lf 1143997876691763224) (lf 974871) (lf 974871)))) (node (node (node (lf 1597579) (lf 1007709) (lf 10603446300) (lf 1597579)) (node (lf 46732801187861) (lf 13282160193960349040712) (lf 15033172020) (lf 46732801187861)) (node (lf 59926403964965) (lf 3211535) (lf 134149814779916) (lf 59926403964965)) (node (lf 114912724082829) (lf 1597456) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 1006706695) (lf 8389369941) (lf 14227767324) (lf 1006706695)) (node (lf 1677893641) (lf 69826438324303) (lf 139651399532616) (lf 1677893641)) (node (lf 11946737814) (lf 3473695) (lf 107763548586026) (lf 11946737814)) (node (lf 53331750412305) (lf 16912769148) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 2885787659) (lf 193520556769360) (lf 109961766567966) (lf 2885787659)) (node (lf 1279038238836817932) (lf 138554908754132) (lf 15033303136) (lf 1279038238836817932)) (node (lf 1614019) (lf 3539279) (lf 1614019) (lf 1614019)) (node (lf 12544308438262711230484) (lf 13690830864) (lf 12544308438262711230484) (lf 12544308438262711230484))) (node (node (lf 13892837519) (lf 7315693637) (lf 138546787516456) (lf 13892837519)) (node (lf 29140078370853) (lf 2072701) (lf 134149546344456) (lf 29140078370853)) (node (lf 57729796874309) (lf 3482023) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630359) (lf 10200875032) (lf 1630359) (lf 1630359)))) (node (node (node (lf 4630585349) (lf 1007643) (lf 139646432772124) (lf 4630585349)) (node (lf 116558434312338) (lf 15638233288) (lf 112162668904506) (lf 116558434312338)) (node (lf 1368207) (lf 3522833) (lf 134150351650836) (lf 1368207)) (node (lf 8707854107422429315212) (lf 1597468) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 1122313) (lf 8389369885) (lf 16912449564) (lf 1122313)) (node (lf 118757524684936) (lf 17114718415) (lf 1144026463994773580) (lf 118757524684936)) (node (lf 135251876954262) (lf 3359035) (lf 130855037943876) (lf 135251876954262)) (node (lf 62127843418129) (lf 918817891967762448) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 24740957921293) (lf 15101296848) (lf 116558836432926) (lf 24740957921293)) (node (lf 10478164980977407000588) (lf 2023667) (lf 17046683760) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 3359067) (lf 46734412161093) (lf 46734412161093)) (node (lf 1098999269854716052) (lf 138546787516432) (lf 1098999269854716052) (lf 1098999269854716052))) (node (node (lf 1225023080250851340) (lf 16443613413) (lf 12482723884) (lf 1225023080250851340)) (node (lf 125355399856260) (lf 1711436586065690716) (lf 7231790286609372577804) (lf 125355399856260)) (node (lf 8560262142083443769540) (lf 3375485) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 5973385289) (lf 900803493190074392) (lf 5973385289) (lf 5973385289))))) (node (node (node (node (lf 1138821) (lf 15101272277) (lf 116558433779736) (lf 1138821)) (node (lf 12013707411) (lf 7449944167) (lf 917548) (lf 12013707411)) (node (lf 7046766631) (lf 17114808566) (lf 127552744914956) (lf 7046766631)) (node (lf 5302231115) (lf 3506557) (lf 5302231115) (lf 5302231115))) (node (node (lf 11074084997) (lf 2056347) (lf 426012) (lf 11074084997)) (node (lf 10671562903) (lf 68727060930605) (lf 138550948364346) (lf 10671562903)) (node (lf 1089973376418857106) (lf 3391773) (lf 134150351650836) (lf 1089973376418857106)) (node (lf 936862535504150670) (lf 13423370312) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 110511187370119) (lf 16980353237) (lf 10603560990) (lf 110511187370119)) (node (lf 1946378251) (lf 16443662515) (lf 13825343566) (lf 1946378251)) (node (lf 12550824091) (lf 3424585) (lf 1998964) (lf 12550824091)) (node (lf 114912858317001) (lf 327696) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 9463480452) (lf 1990885) (lf 138549069316126) (lf 9463480452)) (node (lf 10671538318) (lf 8523833403) (lf 78074452492296) (lf 10671538318)) (node (lf 7822338331541218279556) (lf 3473761) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 729111) (lf 918817891967795224) (lf 729111) (lf 729111)))) (node (node (node (lf 1138823) (lf 15101272217) (lf 139648178307096) (lf 1138823)) (node (lf 29139004497941) (lf 16577781927) (lf 13422362676) (lf 29139004497941)) (node (lf 7046766601) (lf 3195139) (lf 1146892) (lf 7046766601)) (node (lf 100344237589254090412032012) (lf 3408255) (lf 100344237589254090412032012) (lf 100344237589254090412032012))) (node (node (lf 11074183301) (lf 8389402717) (lf 13422362652) (lf 11074183301)) (node (lf 1237139) (lf 138554371768524) (lf 123158724870216) (lf 1237139)) (node (lf 3557072917) (lf 3522845) (lf 1343524) (lf 3557072917)) (node (lf 44535523155985) (lf 15033720928) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 109960357789828) (lf 1585320401323098192) (lf 1134993975837884446) (lf 109960357789828)) (node (lf 12550660251) (lf 68727329300533) (lf 123159530176596) (lf 12550660251)) (node (lf 8523309087) (lf 3359055) (lf 8523309087) (lf 8523309087)) (node (lf 123159329751240) (lf 138546787024912) (lf 123159329751240) (lf 123159329751240))) (node (node (lf 1171471) (lf 1925315) (lf 426024) (lf 1171471)) (node (lf 1351843) (lf 17114816699) (lf 93467615510536) (lf 1351843)) (node (lf 13490512007) (lf 3342691) (lf 13490512007) (lf 13490512007)) (node (lf 1777863) (lf 86871619387416) (lf 1777863) (lf 1777863)))) (node (node (node (lf 1335443) (lf 761883) (lf 102258474024988) (lf 1335443)) (node (lf 117108257235091) (lf 128108541542600) (lf 917556) (lf 117108257235091)) (node (lf 59926403964941) (lf 3375377) (lf 130851414065166) (lf 59926403964941)) (node (lf 130306155323589) (lf 10200834072) (lf 130306155323589) (lf 130306155323589))) (node (node (lf 2617319431) (lf 6241820701) (lf 15033171996) (lf 2617319431)) (node (lf 10330573011789929414664) (lf 69826438291535) (lf 113263388508236) (lf 10330573011789929414664)) (node (lf 16510238886) (lf 3522847) (lf 127554758180906) (lf 16510238886)) (node (lf 62127843434513) (lf 16913031292) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 11476770955) (lf 123709823844560) (lf 112160789856286) (lf 11476770955)) (node (lf 10478164980977407000588) (lf 138554908639444) (lf 138553498501216) (lf 10478164980977407000588)) (node (lf 1630403) (lf 3391829) (lf 1630403) (lf 1630403)) (node (lf 12544308438262509764628) (lf 14227767312) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 927828394254614662) (lf 16443580645) (lf 102258474123308) (lf 927828394254614662)) (node (lf 11074289796) (lf 14020088513050675347548) (lf 1114120) (lf 11074289796)) (node (lf 57729259970569) (lf 3449251) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023575) (lf 1134990677302902808) (lf 2023575) (lf 2023575)))) (node (node (node (lf 1409392645) (lf 1558312547454107674) (lf 3490021404) (lf 1409392645)) (node (lf 116558232961156) (lf 7315742763) (lf 116560715481146) (lf 116558232961156)) (node (lf 1958055) (lf 3375385) (lf 1212436) (lf 1958055)) (node (lf 12322920481182758551622) (lf 10603487262) (lf 12322920481182758551622) (lf 12322920481182758551622))) (node (node (lf 22541666230281) (lf 15101305045) (lf 17046683676) (lf 22541666230281)) (node (lf 118757524668552) (lf 1144045712696983758) (lf 138552156323916) (lf 118757524668552)) (node (lf 3557105689) (lf 3326271) (lf 130855843250256) (lf 3557105689)) (node (lf 62128917192777) (lf 10200743952) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 42333143965709) (lf 15101264080) (lf 9298113863140357341214) (lf 42333143965709)) (node (lf 1279072873654419468) (lf 2089207) (lf 1144052852273938544) (lf 1279072873654419468)) (node (lf 97926681115941660810297348) (lf 3490139) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1098997070629994644) (lf 16912449552) (lf 1098997070629994644) (lf 1098997070629994644))) (node (node (lf 1225023080250851336) (lf 15906676901) (lf 13422362668) (lf 1225023080250851336)) (node (lf 10847144904496058220550) (lf 1711436585663037532) (lf 81373255860236) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 3391869) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 5973385241) (lf 10200973336) (lf 5973385241) (lf 5973385241))))) (node (node (node (node (lf 1204357) (lf 14564368585) (lf 123155503644696) (lf 1204357)) (node (lf 12013756563) (lf 7047274535) (lf 16912449580) (lf 12013756563)) (node (lf 57727112241161) (lf 17114808558) (lf 129751768203276) (lf 57727112241161)) (node (lf 13893214411) (lf 3539325) (lf 13893214411) (lf 13893214411))) (node (node (lf 13221568645) (lf 137453719077018) (lf 139646432870428) (lf 13221568645)) (node (lf 10268893319) (lf 62129722466349) (lf 139650460008506) (lf 10268893319)) (node (lf 3557187621) (lf 3440925) (lf 91270471270436) (lf 3557187621)) (node (lf 1071970524325265550) (lf 13691805772) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 110511187370117) (lf 16980353229) (lf 1008893184392462366) (lf 110511187370117)) (node (lf 3959660571) (lf 1126035163149394098) (lf 1135020364117442638) (lf 3959660571)) (node (lf 1126002723126591642) (lf 3391821) (lf 97867541135396) (lf 1126002723126591642)) (node (lf 123709085573325) (lf 138546786926608) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 13691363466) (lf 1876163) (lf 139648580960286) (lf 13691363466)) (node (lf 87421510402190) (lf 17114833147) (lf 81372987424776) (lf 87421510402190)) (node (lf 5302198343) (lf 3490145) (lf 5302198343) (lf 5302198343)) (node (lf 974919) (lf 83570400133144) (lf 974919) (lf 974919)))) (node (node (node (lf 1597575) (lf 14564270233) (lf 86864103194652) (lf 1597575)) (node (lf 46731190542357) (lf 15503777959) (lf 13825065012) (lf 46731190542357)) (node (lf 10994736873683535806474) (lf 3350935) (lf 9003074034455920082956) (lf 10994736873683535806474)) (node (lf 100344827939109294114947084) (lf 3473791) (lf 100344827939109294114947084) (lf 100344827939109294114947084))) (node (node (lf 13221666949) (lf 6510321693) (lf 13690830876) (lf 13221666949)) (node (lf 1302679) (lf 1957999) (lf 13422690376) (lf 1302679)) (node (lf 7852171301) (lf 3359007) (lf 127554489745446) (lf 7852171301)) (node (lf 44535523123217) (lf 15033983072) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 109961364447366) (lf 193520556802136) (lf 102265185058846) (lf 109961364447366)) (node (lf 12550627475) (lf 68727329169461) (lf 14227996756) (lf 12550627475)) (node (lf 21341093918) (lf 3440975) (lf 21341093918) (lf 21341093918)) (node (lf 64327135043605) (lf 12482723856) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 43432789811215) (lf 1990851) (lf 138546787024936) (lf 43432789811215)) (node (lf 1368227) (lf 16846315707) (lf 114358336749576) (lf 1368227)) (node (lf 8486430125394151096454) (lf 3309929) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023641) (lf 9371657641756916432920) (lf 2023641) (lf 2023641)))) (node (node (node (lf 1597587) (lf 1007691) (lf 7516520476) (lf 1597587)) (node (lf 117108257235077) (lf 15638249700) (lf 16912449588) (lf 117108257235077)) (node (lf 59926403915789) (lf 3408145) (lf 90169885884436) (lf 59926403915789)) (node (lf 121510062301325) (lf 10201096216) (lf 121510062301325) (lf 121510062301325))) (node (node (lf 9597689991) (lf 8389369933) (lf 917532) (lf 9597689991)) (node (lf 84122707067016) (lf 17114718443) (lf 116561923440716) (lf 84122707067016)) (node (lf 16510238870) (lf 3162407) (lf 134151828045866) (lf 16510238870)) (node (lf 62128917192781) (lf 17047249022) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 7453250302387237781643) (lf 123709823844560) (lf 9298077834343338311710) (lf 7453250302387237781643)) (node (lf 1279072873654468628) (lf 2023543) (lf 139653010145376) (lf 1279072873654468628)) (node (lf 1663171) (lf 3424597) (lf 1663171) (lf 1663171)) (node (lf 1098999269854716100) (lf 15033171984) (lf 1098999269854716100) (lf 1098999269854716100))) (node (node (lf 10035389073414974177288) (lf 15638241477) (lf 426028) (lf 10035389073414974177288)) (node (lf 15302172834) (lf 1711436586065756268) (lf 127552476479496) (lf 15302172834)) (node (lf 99135164195684672269221896) (lf 3187075) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 135254427353238) (lf 1008889885857513496) (lf 135254427353238) (lf 135254427353238)))) (node (node (node (lf 4630683653) (lf 1810635) (lf 360476) (lf 4630683653)) (node (lf 116558434312324) (lf 15772246187) (lf 123157785346106) (lf 116558434312324)) (node (lf 1466419) (lf 3408153) (lf 90169885884436) (lf 1466419)) (node (lf 12322785372643846045710) (lf 13087522846) (lf 12322785372643846045710) (lf 12322785372643846045710))) (node (node (lf 40133852274697) (lf 15101305037) (lf 10603528222) (lf 40133852274697)) (node (lf 1269787) (lf 62129856946281) (lf 139651667968076) (lf 1269787)) (node (lf 1531963) (lf 3547567) (lf 130857453863016) (lf 1531963)) (node (lf 53331750363153) (lf 3489890320) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 42334217707533) (lf 106994141370981130044981282) (lf 123155906297886) (lf 42334217707533)) (node (lf 1302559) (lf 2023655) (lf 139654889193596) (lf 1302559)) (node (lf 117111747322053) (lf 3318163) (lf 117111747322053) (lf 117111747322053)) (node (lf 1098999269653250196) (lf 17046683664) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 1225023080250834952) (lf 16443547845) (lf 13690830892) (lf 1225023080250834952)) (node (lf 1368199) (lf 16980549869) (lf 90169349013516) (lf 1368199)) (node (lf 8560226109437932765320) (lf 3416479) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6510288969) (lf 102264782405656) (lf 6510288969) (lf 6510288969))))))
set_option maxRecDepth 524288 in
private def p10661 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa56133826b0529172609c813305b604922cfc00309e902b60998139015a0492184c2dd0611084e0d2856883ef0bec109859e814705540fb4089814602220fac1ef03e916d605780e4846308c42da438b846e0e2a12ac23f04a9170e01282828583081416045a9841a15da1b2c0a90b850b0e04985a8837b092c0de836506e20b0a1a2c34504360dd2123c0cd05d2091c1134281859e0a022e3c205047a075a2c8c15304de099c10482d103ad0bf60fd83aa819303242ab42f785ba164209ac369038a04d2160c23d03b10a7617b821305f903a615282c0806b03a401a40eb853a03aa2e2c02300990c96192825084b3083412c45c3841a02e22ccc07301cd12160ff84ae87231474096852c871f07fc12941e383620ac41c7830303c6079c126859903390e3e1c7839106a20ae40ce81e104990a1e14384848b830c6c1b54255838e09522dfc05b078516f62ad80d28b5716ac09a427d84fa03b22ddc0290139037611e820504b1034e069821501b916e60d085b7842209322b6c22b04990d1e033850c831b0d8c1a3855b045e0632147c02d03bd09ee13d82d0805f075c01781da83e7076c0eb8085005f00bc04c4181840e0a3a064c1f103e60602055c0c90156038a182c185034108862db84908337066c12c81ef03e215b20cdc2230442066c18245b7811a14721c5c2a30715158e02e823901b10e2e17182fa843b08741c2428b82ce0a2a140c56303a503ee016828101f50a2e01f838a85130a2c14481f68b6b056c0e845958b2a13122d9c20b04b116c6063823b01b115860e18250813f08bc2b0409b813e001c04d45af8ab601422d4c2350b52153a015c02b00c916b617083748b5707142b745a986c6156c2b045a782ae089a03ec36b063601f22bac06f0aea06822a9c15b0126154a2d2c56b00da03920b7c16f03ed168e19182f1069a16362c680e08b430bb418540bb815202ea169c3630ab60df4169459f842e063a2cec385057209422cdc18506b507d60fa80b8858f048c163459986a20d922c6c1e9033d15fe15881a3034207a42bac21901c115ae1c4834d05c20ac418181e7034515560ce857f06050e2e050806f016a0c84024419b83ea038a02cc05903350dfe16e830a869f00a40324331842e0c0a0b2c01101310126198834f0091009e013816485eb0b8417a42d586c20bc407042d38b1a0be2132c2d504ca0b4a1bcc23b0ad10dce2ad810686d308bc156435d81160d9a114c02d03b900de0578036821f08a42aa4107847615d201ac107006903ae075810e843b0da410e432b86d20caa000c37900010d261b9834886330dcc18c434786fe0d1a1adc38b06b50cee1c5833a843b0d7410e435b86b60872156c2010499057e103824302bd03de07882ac81db03b407b416582a605920b7c15502dd0496078812485b30b642b541cb8416072a0b5c16b03ed01260708219033d008601080488b2f05a40fb4375859e0dd2028c23b00a10d16167834486970e141b4834a86eb08ec1ba459586b20e122b0c0c101ad0e06170823b05f10dd617c8093070105fe0bf817d04ea0a2c14b43458476158219fc37506890cb619f832c865f0cbc2c54589846a16222c9c34d062915860498560864b0d8c1bf832501b1164605481f68b1f156c18b435986d20d6218dc33f06350d361c5834c8b1b086c10980d68b1701740d6807a86e30dcc1b84301848e0c022c4c08f01ad039e05780cd01cd04d60638574826704cc0fa81348b0f0cac1b4838485cf0b7417345858152082405c45838116035a2c0c2230acd15fe1c7835186e60d420c6c18d04320362173c2e7060915f6033857b80ba14322bcc05d0a0d15de1208258849707fc0de824a8aeb023406b4573807e02d22b8c0b90176008c01bc571006e03922b8c5670196032400c456f845e159219ac33f06690c861ba83208adb038c11283048ad70bac16343678486076a0afc15f03ad0ae61b4836680a3031c06b404f8ab60c7a001c04f0006014215bc2b7057209c22b4c2e305f1159e05780e287130e2c1c44551815e1542080c10102751596100824e86fb0dfc1be438187020d5c0e9456386b20da41c282f886af0dd41ab455583f2074c2aa854e8ac3074c1ab8375064e035a2afc2f9049e06960d2837c8abb0b2417c455b86fe0c922acc0a905ba04da262c2e105f10dde05285508197032c071428f8486057c0ec428d851e0a340fb436d85da01ae16e830480cf019c002806a868703c41a1435f84fe0b421a1c08505590cde11e81da861b0d7c1a1416d82da00620aec151039e057207dc0ed01f50006186800081eb03b401580f4861f0ddc19b425f84be0c3c1b6433981da0a0407b431186720c4221fc0ed04f203da19cc37706710ab61628124850703b407a40f981da00c414180f8855708f4102825684c70aac13182ac865f0c54178c38b065d0a6e13b8294853311841ec806f098903f61e583d5059e0f7201ac03501f90a1e235829108f90986229843f052211820f6c29b04c20a620c1c2f105de09c207ec28701f905fe0c181ed02fd155e10780ba8aab0d8c1aac37f06a9154e11a81d101aa0a7e1ab8375064d071619281a586fe0d8a0c3c169030e07140d241cb839608fc12a40bd853e089a05bc0bd03e202da2a8c0cd01c5153e0fc8229049d063611581b9031915360e1820104a5) (ReplayFast.packedGroup 6 0xda402e83ab06c6023c2de40d987260e641d781b3045a03641568361066e0edc2b583b081b3055c157839b06d20d841b1834d0ab60c140d083a70432091c1da81070741028e1c9809907320ebc1d481b300de02841cd80c105aa0da204cc05907460ea405180d9073e0ebc1cd822f072606cc03785b9072606cc037839b01320abc11781e503d209342db8361066e0d341db857f0761026611780c1036601bc0f08333013103661d4839301460e7c037800f002601d4136815504d6083407580d90a2903ae1d8820d02aa0ac417b83b681b30bdc15e40a380b20ddc1d14059875209b41358059076203641cf82e7076e0af417282b1021a0ebc0d8839301d60e641cd853d045e0734128820f06c2028c1c482d7060503ae0d882e7076e0ac4172854d06c20d341c4830303ce06741cd821101d504361d483b100b20b9c1db82b104da09ac15e85a90aee082c14a83a502a6002c007853b0a7e05d402584f081b301640a682e7076d018e03784e480b30ec41da839b0476031c1d4813500b2014c03183a680b304d41cd83b507520e6402c80d9075d016606382e3040204341d3824300b103660a980d8826b0ea41da839b018e08ec1d58063074e06141d782e303960e9417e8134830b0ed41d582e303f204d61ba83a080b315bc02c836281b30b042e3805181160b2402840598476054c0ab855b06fa036402c82fa821b031c17181aa80a308ec028832d070e15a2075c1350741018e17181850219014e1218590803b0b8c11d85b100a20bec00e805300c60c4407540cd85d203320cfc1fd0501033606685a6832f08f42c840a3815e028a0b9c56f011a0b4a0aec1c3051d051e2438131826216a412080fb0b66167c1e441318b520fe2091c2db024604da02cc2a100b1032606481b8824b01740dc81c501a5045603680e6822701bc19781e9033d043610e838a81f711f420f83c90396019c2bd847e81eb026c28e40ed840615ca068c23f04b103260e28562817b02f40a3409d8466027205ac52f0216149a027c04f016902b613482df024a04da04ec1fb03a50266070836103ca093201ac013002e03442d34031867200c41414029847206b2012c30905ba0474056401f822614b400f802501f2045407a8502803f044c296801f004a045421f80f50a09007e0ac8025022a044c00f817102ea05cc01a809909fe13ac006c029001a019204cc0fb005a170c27184ef00ce01940cb8011013a0264059c20903ad00d600f8175022600d428b85c309cd00d6059801f02ea05640128115067200d40e780350b86138c098849103be090c03340358b8613ca00fc0b301ea00940598273022a0ce414185c30a1600b427184f9003e0d04186830f06de00d4280811d0a120afc14282928167044c296402586960c940898529067214dc14180ed005a009413c851909da032429a8131021a02cc1f8401f803e05721a5c11301f214a2192c1130a520c9421f8534864b044c29485d3064a13b4089852901f214cc0ba83390a6e146427680b7016604c41fd43258226170c2944113822614e218ac31500be01841dc43158776016c1f2422b8456016c02f842e84570f4c03083c080f701bc060805b00f60c5418b822b0ab6173a0b7c0ff02dd077607c81dc851f08bc063805b064900c6018828e86930b7409c421786960bea0c8c329065a0d241c382fb053a085c0c84015846a00522abc08b01a50d4e2c380da860f164c12841ad818201740d685a084a70aec18340f186c6156c1a940ef81e203bc099419f830a094c0cf44d988960cc623282cf08b5097626c8495059e133a053c23b0ba9011605380450aad06ae0d5856d06620d82026c20d04b9003600680050099167e01f859e8a43022c1b24127825a049c29045b981820b54128459b8ab60d8c12845938b8201ea2aec55d02f916360e2805084df09bc0058125013a07d409b458b870e0be20d1c34d0712068a146c13d07f105be146816e84570d34178858c837308ac0dc8250866308ac2cd42538b26162a0d1c1a30342079c198421583660ccc1b0821504a50cbe03780c1065e03822bcc0a90aae011c01b4351845e093a19ac0670af10cce1a682f10bad078619985b906a207840d1425384a2094c10883348aeb08b412840cf845a1762044c0cf01110b1e16d82c6846307ec118455383f6154a109c22d04260d7a19ac1e50669085610a8250866b01bc19a81a0871f01bc0d9825106c20c2c178834d055e15d20dfc1bf071d06f614881bc8bb70b3c2d144c386c209420c3c1870985048611684c48113048404445d985c6175615282fa8aeb17540d985748baf01bc2ba85d583d2068a2dbc33305e20d441b085b7033d1636037858c8b730ccc178835106c216e200ac08f03a5002600480150131174e0168282827703c4077813a830f01b40c343538116027a19ac353066a03822e6c23b055217342c382fa8ba30b240ee428184660a022e7c21101b1173611c806101b1172e02d80d88b470a9414e41f7854608ec02e81bb01b20ca41968349070e07da15bc2b706fd0e0e07f85c486bf08b412741d983b20d7c0ed437186e20e0a2d0c06f030a168c06c416b85be05aa19bc2dd0b4105a601d81688323172c0c8417d840a0cda0b4c20b02d207240be416d82aa05b22e5c1590592171a140c0910501099e133826f05a1)) (q (ReplayFast.packedGroup 6 0x34c2c7807680470f64170820d047e095c0d4825501be016c0ab831701760a64025400b87fa0374070809b04ca020a003c0070356001c2d4802301ba038404d80930015008e2d482410046038404d80930aee015c0f883bd00b613f40cc819307da038c065822500560c0403a80ce804708142bb400b862a019c27e400780e2001c09b844a800f002c06e80230132098c070809304ca04dc26c845700c20a9c29180070a1d026613180e101260b3c15282650a46052c00383770376143a011c13708c1002e06e820d047e095412b81a90132002c24b80d70139002e04c820d04aa002c01184488133083411f8257035209540e580e1013202d4232820d04aa035e0058022816b16b40eb81fb06f6114c25480a50b49026610682550016072c04c80b38b5a07ec257409d85c203a415884588133008c231408381261494167840a80e30fb42a8814a805f002401784d700e21032040c2a90a2101ee02d834680e312642d4807104ca038404981d907be019602d851b0a1601942dd40718b5205e41ef82ab035201c426e807b0996071c2608263054e0622038c0a300e20204033826309760a9428340818556136c15281b70a860b240c1407185520642017c499005e135a01cc0a50ae100be017803901c210342d4807103a611a2038c5a903b2024c0e9809c8073103423385a9032e008a017c02f06ee119a017c55107dd00260388039091211dc241808d014202c4060814703b6041c0a680e1064e0cb411e820506420e1c1c082c902fa171c01781f300120204041847b02a60f2404c80ed02c211f201cc483026212241fc803901c208d424380fb01d607ec29081c48073121c11e820d00e203ec0b88365011602ec054823b0182035c196838707020b2405980f900720a2414d403988d6171401c80b480e3075403840638236018a038c18b09060674225819d08ca02340ce823b00e2038426c81fd038a119a038c23b033a119c1e1815508c201c40e5845482ab0f0c102823b08a611840aa807108b2095422a419d88ee121c2a8819d05c20b8c253419d833e038411e823b0162159c05580bf005e06d4083415582ce070404682b103ba07ac076831d063e0d342ad8155033907761708555060608641b9838c83b707f41a2418b8316075609884828317062c1fb844303430ddc0a5418b87f2111409bc37703a5040610480a90202076c16d82c5026d027611a81a106f60e141ac809d03aa113c0b2845305c603dc1ad81cb031611520ecc2cf09bd075e167838083a702a40118197002d073e08a8296830b0ac40c241b9846a08e425b41b7854a06dc05140878ba6021a00bc01704dd06260c48334832308dc0c840a38476028a0d0c23b098a0de4228419585b20ada0c1c1950b8d022604a808882af08ec2ad837d0aae15720aac219020d03360aa8157034102f60ff8452813302640668183017a09c20c6c2c906b904960dc8125019206341b1808b043605641be85d105f1063602e818d037101c602e807103ed060607c822880a30604028815e839b0b840cf41658182031c2274143828604da062c05d02ca034a061c2b3056a097a000c2190436031406181e3000107162ca81d2813f027c2df80d28377018422a4141811616ba00ec0c7003a0b8c0a041b78b0e0a72070c43301c212dc2be83d4836b0cb4164858a8363016c28640e181c208fc12c8433080a026c110406b804a01aa074c0a706e203a20d6c3650176022c01d81a781a6163c03f402381de008a0d1c23b014e161c2e540e1831213340708432830f08bc2b040e181c20f54267815d090105ce06385ca81c310cc24e8173096e03841bb845a81c30f540a480c1045e134424080a30646156c178836306a215d40df81e5036612ac0c380e08343069c005417382e610ca0c2c1b1034505ce24e8551080a0614248856f045e05cc1b1855b0182041c268417388ba0cc40b9418f831e035a0c2c149093901a62e5821b014d00de2c085b28047083405d803700460d9202bc24104b5001e00385ba8023087c1118056800f00440038068827311e423a814d0881041608281850342053420840858b9204e404281f48357068422582e7030a053424c41a181560524031811b0b6901ce039800a831f02fc2b34127848a077a067c127019e147a0c2c14909150196008800700c905e602d83de820b0b9c24c407580ea089a05ac0b5020a040c295407d838601f42a64175859e151209ac22d071606dc2ce407183760a8c09a400180e200041894165853e08c20a2c22f0b36034a09ac2190436085c0c74129827a11c2012c2eb05da0092017c205005d033e0948546803b033c00e4005800a0592089c1130611045613b827503ad044e08e80d8821b08bc2d541018412076207bc23b018e0d4c1bc402782f2009a075c477059e120202cc20300b103660548348802b07f400a40cd85be0402051c0c10b95026617782c6810f0ce40ee4075828a021c07b4063815e172200ec38b003901660d7828a809700ec03b40138346130a007c37306c5002e02c83a307520e4c1cd83b1036a002c1d381130aa20e7a005c3a900b20e8c04c80a307260e640058013001e072c1d2804b007e15441cf807500c5028e02c83a301460e7c08a80a3073e0e4c04c8399075e0ea40d980590746055c06c83b5048e03341cd83a7048a) (ReplayFast.packedGroup 6 0xbc09083850656027a016c00b00ae017c13d854480130bcc00e811301de02240548123008e0bcc1048009005a057c131806700bf14b42a181170a1900b6016805783da002c2a0852d025e00ca023c2c9005a00bc17982d104fe09d413d82c9041204841c282b90aea06a40bf817b008e05b4088801e805b00b4170802e805b00b40ff848500520f42026c22d0099012e1168057034a012c1df405d8b460166090843880af108c213841d054a0bd2026c04d0aca0ee2029c0a9010a04ca003c007086901461f183e1029a0faa027c1bf0aea070c215404d8aea0d7c0e1820107cd012e0e185748093152408484f6808710a4209814d0879010629881030a5900f61f4803d086d00e62388013083100de2388001083100d61e08413042a10c2019c46d092a0a44246402f805e136a00ec035018e00cc00e84bd01920f7201ac4a5006700d4019801d0026115409a8460806b012c019c033003a05340608035004a0b741858037026a03241ec4037829a00d411783d3071e0aec25a403589b604d425f4033806600740008209093601041e740338182013200ec035094a00dc01980c1003a003c01a8001048612841ff818701e2040201bc48b006b00d401c80010412009412180a905ba156406c837f02020d0c0af82bb02dd00d601a8037006500d6000801d00a200e41048053006a1214164818706ce05041b1403980660534035804e8067004c227801308ca00cc00082090026014405e8052806f053426f403580a60de424283850572061a00ec01d079e0f74000820900a2014c0ff83d0803b007425283ff00260594021401d809200e400e840b021a125a00ec0130002090c0128035000201441e882dd004a090c11781ff049600dc109836106c6022c164833b0ab60df40ef8367003a058c0f8811f0276065201cc01302ca102401c84948067004c01940538426063401b404f881a043424c4049800208bc02484df09b6129c02884b303fe092c01b821306c20d8c19d855b06fa00740958498809301240a683ce809b0ffc021c00f091500ce1f6810d0895003e007856e80030384000801b05ce05241618499029a122a000c0e10026112c2308093009a038411781f9049e0d8c1aa81d106d60c6c2ad801b05ce004c1ce8467088a070c0a8822f00b6010c03f80d50066000200dc0e10026006c04982c309b2043a00dc01b009a004c22680c101c207e4117824f06c6156c2e58486803703840fc822f009a093c1b1855b0036028c23b404d81c2012416183ca8037004c225400180360002025c013089d012600983c28087070c1834041845e0492009c013007f029407283770156018a009c06b007e004c046822f0ade0d8c2ad818e807f004c02080e700da16642b78361007e1262020c3cb045e004c2b783630ab6122c0b98476807f12540c2848e807b00f403e4013807e0db401f8149081a102c01f80e700da0ff409f80df045e0e541cb83bd0b32100c0d980130aea0d8c1be838105960b34061833d029d00fe1ff83bd081205741fc40398ade0d8c2ad810d020e128a000c22f000100de2c6835e805f10f4244802907bd00b6116855e805308ec014401f803e150a014c18706c6156c1be8068802b01ac00a402780be020200ac249000e0f0406e8249000e005417980e1084a09940ba4015805a009c07080150b5208341d984bd076a013424b802900721192014c05d005203042a984c9039212c200ac02701c200b404d801500ce051c0d5822b012613e200ac0e10372102c25e808f03fa017406980c5064e12c41ab801503a20564017803709b100be04780c5096200a401781690991009e01385a90875009e016842f0876090402b810500ce107c07083e9013616cc1158091085a00fc0ad84e1004e13ea016c0d1047e00b40e3825a805b01ac016402f81820284020402d805e0fa40e5842d078210c4101803f035e059c016819b0826028403780590092022c19f817702b20b040708091084900b61e081cb085a00fc016810501ba038404d8091086e10b400181ed08320a44274402d805a0374070404183fa1624047804e805b00b421d402f8492001a016c42507d2073421e402b805600f4020840080570f4402183bc8047090c08a4007800e008c070808f016203d2011c02301ba124a011c0070162023407a80dd0252001a00bc1ab0295002e2e18283005a02da004c1810505001e0048023000e00bc0a4814d093d002600383d70016008c003800908be02a41bb856701ca03bc05f806d0056038400b8579035608d402d809301b60ca418c84d3095a070403c804108e100ae07780a901ca082403980388047001c01780090056008c003800b0342117a015c00707ae001c26a80090016001c01782e1005603040d184d28057001c01581a1088d00ae004805b000e00ac07082cf012603dc22f8377093d00ae104805308be0eb401c402389aa030417085cd0971002e2038007805e002400381ab0b520374070809b01261472003c0070016008c24a849705c2029c1c2832b01460f2a011c02301ba019c132807b01fa08ac2894023839600ac01180e104ca097404980b300ca0f6a011c023005700ac1ee820d047e095c0d4805b035900ae060823b05c2029c1c2832b0b060d92011c20d047e095c0d4825500460f6c263805b00de0d9405d808b0076))) (q (q (ReplayFast.packedGroup 4 0xc0a480090002121c006800f010e09f40f781f10286007a007c52d0082042407980ff09ea0f3401081b0801b0f1c239846f07ea016c0e1808d028900260a48001041202ec2e1803b0b0a022c00184870152048c0068011078e11cc02d81c3034d000e17980030036107c00180e105e6006c2a7836306fa01ac21282cf0bb60162001c2f3029615440358009000611ac146847680070024001804d06c60df40128207004e021c02585a30a5a03cc20b40038012000c10380870a5a003c24a80290795003e097812d005d000e0f680030a8213d40198261018200ac00783f28013002420f8209010e0bcc00e8009005a11ac008c0ef0112082405480b9008a14b4020809702d6042c08d811d0232150406681cf052e008c00c8067002100b6004820903da021c23582870a920124081854b07061612012c22d083210b421b82a5037900260048209015200b402182dd004a165c1bf82af0069010e00480470085009e17982c90782057c1318067004e10ba023c0a9001200b4091808901de011a025c04b0845011e10480b9008a002c04b82f30a5a011c2a2815f078204bc1318067004e1082023c26704f6006400f805500bd00b610480a9005a0b7406c802504a605ba016c00900ae0f04027836306fa0172006c0a9017202ec006802c805f) (ReplayFast.packedGroup 2 0xc1738009001e00041228031000a003409c4005802e0e44296800501e60d3c0d883c4801f000c00082090b0a025405482450012014c05681cf00020914018800f08d61504085852c801f00041228031002e14b408c812f003e0bfc2a2400380120074001400d851a11aa004c1490012000e001843a8013)) (q (ReplayFast.packedGroup 1 0x600182e70012000400581050492001407c83390ba6049c01b813d00a1002e001800905ce00040058005883e041429680f3082a106c0a6840e8003) (ReplayFast.packedGroup 0 0xa800100d6001a000c001015e004c12480e500720f04036803f0079))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10661 : (runProg 5 (evenMask 217) (s10661,get4 s10661 0) p10661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h87 h88 h90 h91 h94 h96 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1235 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u27 := (R u91 Z1360 91)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have u32 := (R u96 Z1625 96)
  have u92 := (R u96 (R u94 (R u88 Z1662 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1665 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1666 88) 94) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u28 := (R (R (R (R (R Z7361 u16 16) u64 64) u80 80) u92 92) u128 128)
  have u31 := (R (R (R (R (R Z7376 u16 16) u64 64) u80 80) u95 95) u128 128)
  have good : Claims4 f s10661 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u43 Z2249 43),(R (R Z5026 u60 60) u124 124),(R u1 Z18 1)⟩,⟨(R u65 Z434 65),(R u113 Z2557 113),(R (R (R Z5496 u60 60) u86 86) u124 124),(R u65 Z434 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z3205 u128 128),(R (R Z6918 u16 16) u80 80),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1887,Z3876,Z1887,Z1887⟩⟩,⟨⟨(R u65 Z62 65),(R u109 Z2316 109),(R (R Z5119 u78 78) u90 90),(R u65 Z62 65)⟩,⟨(R u43 Z519 43),Z2734,(R (R (R Z5747 u60 60) u120 120) u124 124),(R u43 Z519 43)⟩,⟨(R u91 Z1292 91),Z3434,(R (R Z7247 u64 64) u128 128),(R u91 Z1292 91)⟩,⟨(R Z2020 u47 47),(R (R (R Z4460 u60 60) u90 90) u124 124),(R Z2020 u47 47),(R Z2020 u47 47)⟩⟩,⟨⟨Z160,(R u109 Z2358 109),(R (R Z5209 u86 86) u90 90),Z160⟩,⟨(R u45 Z622 45),(R (R Z2864 u24 24) u64 64),Z5837,(R u45 Z622 45)⟩,⟨(R Z1491 u30 30),Z3632,(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),(R Z1491 u30 30)⟩,⟨Z2068,(R (R (R (R Z4765 u60 60) u72 72) u78 78) u124 124),Z2068,Z2068⟩⟩,⟨⟨Z267,(R u113 Z2506 113),(R (R (R Z5307 u60 60) u120 120) u124 124),Z267⟩,⟨(R (R Z746 u16 16) u47 47),(R u45 Z3108 45),Z6714,(R (R Z746 u16 16) u47 47)⟩,⟨Z1771,Z3758,Z1771,Z1771⟩,⟨(R u43 Z2212 43),(R Z4904 u78 78),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u107 Z2272 107),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u65 Z22 65)⟩,⟨(R Z455 u105 105),(R u113 Z2603 113),(R (R (R Z5507 u60 60) u86 86) u124 124),(R Z455 u105 105)⟩,⟨(R u28 Z1003 28),(R (R (R Z3262 u95 95) u111 111) u128 128),(R (R Z6929 u16 16) u80 80),(R u28 Z1003 28)⟩,⟨Z1943,Z3880,Z1943,Z1943⟩⟩,⟨⟨(R u65 Z66 65),(R u45 Z2330 45),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u65 Z66 65)⟩,⟨(R u107 (R u91 Z548 91) 107),Z2754,(R (R Z5799 u60 60) u124 124),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u28 Z1310 28),Z3455,(R (R Z7294 u16 16) u80 80),(R u28 Z1310 28)⟩,⟨Z2049,(R (R Z4664 u60 60) u124 124),Z2049,Z2049⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z2435,(R (R Z5243 u90 90) u120 120),(R (R Z188 u72 72) u84 84)⟩,⟨(R u109 Z657 109),Z2946,(R (R Z5850 u60 60) u124 124),(R u109 Z657 109)⟩,⟨(R u96 (R u94 Z1549 94) 96),Z3675,(R (R Z7482 u64 64) u128 128),(R u96 (R u94 Z1549 94) 96)⟩,⟨Z2080,(R (R (R (R Z4810 u60 60) u72 72) u86 86) u124 124),Z2080,Z2080⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R u113 Z2512 113),Z5312,(R (R Z298 u78 78) u86 86)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z3141 109),Z6759,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z3763,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u43 Z2223 43),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z2299 45),(R (R Z5060 u78 78) u90 90),(R u65 Z28 65)⟩,⟨Z475,Z2647,(R (R (R Z5640 u60 60) u90 90) u124 124),Z475⟩,⟨(R u87 Z1082 87),Z3372,(R (R Z7033 u64 64) u128 128),(R u87 Z1082 87)⟩,⟨Z1968,Z3885,Z1968,Z1968⟩⟩,⟨⟨(R u65 Z71 65),(R u45 Z2334 45),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u65 Z71 65)⟩,⟨Z565,Z2795,(R (R Z5814 u60 60) u124 124),Z565⟩,⟨(R u28 Z1323 28),Z3463,(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R u28 Z1323 28)⟩,⟨Z2057,(R (R (R Z4712 u60 60) u120 120) u124 124),Z2057,Z2057⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R (R Z2459 u16 16) u47 47) u64 64),Z5267,(R (R Z193 u72 72) u84 84)⟩,⟨(R Z665 u78 78),(R (R Z2994 u90 90) u124 124),(R (R Z5860 u60 60) u124 124),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3684,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2177 u41 41),(R (R (R Z4873 u60 60) u72 72) u124 124),(R Z2177 u41 41),(R Z2177 u41 41)⟩⟩,⟨⟨(R Z326 u23 23),(R u113 Z2521 113),(R (R (R Z5409 u60 60) u84 84) u124 124),(R Z326 u23 23)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z3151 109),(R (R Z6776 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z3829,Z1837,Z1837⟩,⟨(R u107 Z2230 107),(R (R Z4939 u84 84) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z2310 45),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),(R u65 Z34 65)⟩,⟨(R (R Z506 u78 78) u90 90),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z5651 u60 60) u90 90) u124 124),(R (R Z506 u78 78) u90 90)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z3395,(R (R Z7175 u16 16) u80 80),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1985,(R (R Z4112 u60 60) u124 124),Z1985,Z1985⟩⟩,⟨⟨(R u65 Z117 65),(R u45 Z2338 45),(R (R Z5189 u78 78) u120 120),(R u65 Z117 65)⟩,⟨(R (R Z614 u80 80) u92 92),(R u87 Z2831 87),(R (R Z5829 u60 60) u124 124),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u95 95),Z3517,(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),(R (R (R u91 Z1411 91) u92 92) u95 95)⟩,⟨Z2064,(R (R Z4733 u72 72) u78 78),Z2064,Z2064⟩⟩,⟨⟨Z247,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z5295 u60 60) u124 124),Z247⟩,⟨(R (R Z695 u16 16) u30 30),(R u107 Z3037 107),(R (R (R Z5869 u60 60) u120 120) u124 124),(R (R Z695 u16 16) u30 30)⟩,⟨Z1731,Z3713,Z1731,Z1731⟩,⟨(R Z2203 u105 105),(R (R (R (R Z4898 u60 60) u72 72) u120 120) u124 124),(R Z2203 u105 105),(R Z2203 u105 105)⟩⟩,⟨⟨(R Z376 u24 24),(R u113 Z2552 113),(R (R Z5442 u86 86) u90 90),(R Z376 u24 24)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R Z3181 u30 30) u64 64),(R (R Z6901 u16 16) u80 80),(R (R Z932 u84 84) u86 86)⟩,⟨Z1876,Z3868,Z1876,Z1876⟩,⟨(R u43 Z2243 43),(R (R (R Z4963 u60 60) u86 86) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z2251 43),(R (R Z5039 u60 60) u124 124),(R u65 Z19 65)⟩,⟨(R u65 Z437 65),(R u113 Z2558 113),(R (R (R Z5500 u60 60) u86 86) u124 124),(R u65 Z437 65)⟩,⟨(R u28 Z991 28),(R (R Z3232 u47 47) u64 64),(R (R Z6925 u16 16) u80 80),(R u28 Z991 28)⟩,⟨Z1889,Z3877,Z1889,Z1889⟩⟩,⟨⟨(R u65 Z63 65),(R u109 Z2317 109),(R (R (R Z5123 u78 78) u90 90) u120 120),(R u65 Z63 65)⟩,⟨(R u107 Z542 107),Z2748,(R Z5748 u120 120),(R u107 Z542 107)⟩,⟨(R u91 Z1293 91),Z3451,Z7288,(R u91 Z1293 91)⟩,⟨(R Z2021 u47 47),(R (R Z4544 u60 60) u124 124),(R Z2021 u47 47),(R Z2021 u47 47)⟩⟩,⟨⟨Z161,(R u109 Z2360 109),(R Z5217 u86 86),Z161⟩,⟨(R u45 Z625 45),(R (R Z2866 u24 24) u64 64),(R (R Z5840 u60 60) u124 124),(R u45 Z625 45)⟩,⟨(R u94 Z1497 94),Z3639,(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),(R u94 Z1497 94)⟩,⟨Z2069,(R (R (R Z4781 u60 60) u72 72) u124 124),Z2069,Z2069⟩⟩,⟨⟨Z270,(R u113 Z2507 113),(R Z5308 u120 120),Z270⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u45 Z3115 45),(R (R Z6715 u16 16) u80 80),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1774,Z3759,Z1774,Z1774⟩,⟨(R u43 Z2213 43),(R Z4910 u78 78),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u107 Z2273 107),(R (R Z5054 u60 60) u124 124),(R u65 Z23 65)⟩,⟨Z459,(R u113 Z2604 113),(R (R (R Z5605 u60 60) u90 90) u124 124),Z459⟩,⟨(R u28 Z1004 28),(R (R Z3263 u95 95) u111 111),(R (R Z6930 u16 16) u80 80),(R u28 Z1004 28)⟩,⟨Z1950,Z3881,Z1950,Z1950⟩⟩,⟨⟨(R u65 Z67 65),(R u45 Z2331 45),(R (R Z5161 u78 78) u120 120),(R u65 Z67 65)⟩,⟨(R u107 Z551 107),(R (R Z2784 u86 86) u120 120),(R (R Z5804 u60 60) u124 124),(R u107 Z551 107)⟩,⟨Z1317,Z3456,(R (R Z7302 u16 16) u80 80),Z1317⟩,⟨Z2051,(R (R Z4684 u60 60) u124 124),Z2051,Z2051⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z2456 u47 47) u64 64),(R (R (R Z5244 u60 60) u90 90) u124 124),(R Z189 u72 72)⟩,⟨(R u109 Z659 109),Z2953,Z5852,(R u109 Z659 109)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u86 86) u90 90) 94),Z3677,(R (R Z7560 u64 64) u128 128),(R u94 (R (R (R Z1570 u78 78) u86 86) u90 90) 94)⟩,⟨Z2086,(R (R (R (R Z4835 u60 60) u72 72) u90 90) u124 124),Z2086,Z2086⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R u113 Z2513 113),(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z3143 109),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z3764,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u43 Z2224 43),(R Z4920 u78 78),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z2300 45),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u65 Z30 65)⟩,⟨Z478,(R Z2649 u60 60),(R (R (R Z5644 u60 60) u90 90) u124 124),Z478⟩,⟨Z1102,Z3384,(R (R Z7036 u64 64) u128 128),Z1102⟩,⟨Z1973,(R (R (R Z4040 u60 60) u72 72) u124 124),Z1973,Z1973⟩⟩,⟨⟨(R u1 Z89 1),(R u45 Z2335 45),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u1 Z89 1)⟩,⟨(R u28 Z579 28),Z2801,(R (R Z5815 u60 60) u124 124),(R u28 Z579 28)⟩,⟨(R (R (R u91 Z1407 91) u92 92) u95 95),Z3464,(R (R Z7325 u16 16) u80 80),(R (R (R u91 Z1407 91) u92 92) u95 95)⟩,⟨Z2058,(R (R Z4722 u60 60) u124 124),Z2058,Z2058⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z5282 u60 60) u124 124),(R u1 Z200 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z2995 u90 90) u124 124),(R (R (R Z5863 u60 60) u120 120) u124 124),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3688,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2178 u41 41),(R (R (R Z4880 u60 60) u72 72) u124 124),(R Z2178 u41 41),(R Z2178 u41 41)⟩⟩,⟨⟨(R u87 Z346 87),(R u49 Z2528 49),(R (R Z5413 u84 84) u120 120),(R u87 Z346 87)⟩,⟨Z894,Z3158,(R (R Z6777 u16 16) u80 80),Z894⟩,⟨Z1849,Z3830,Z1849,Z1849⟩,⟨(R u107 Z2239 107),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 Z2311 45),(R (R Z5087 u78 78) u84 84),(R u1 Z39 1)⟩,⟨(R (R Z508 u78 78) u90 90),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5729 u60 60) u124 124),(R (R Z508 u78 78) u90 90)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z3399,(R (R Z7186 u16 16) u80 80),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1994,(R (R (R Z4180 u60 60) u78 78) u124 124),Z1994,Z1994⟩⟩,⟨⟨Z141,(R u45 Z2339 45),(R (R (R Z5190 u60 60) u78 78) u124 124),Z141⟩,⟨(R (R Z616 u80 80) u92 92),(R u87 Z2833 87),(R Z5834 u120 120),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R u91 Z1412 91) u95 95),Z3589,(R (R Z7380 u16 16) u80 80),(R (R u91 Z1412 91) u95 95)⟩,⟨Z2065,(R Z4743 u72 72),Z2065,Z2065⟩⟩,⟨⟨Z261,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z5300 u60 60) u124 124),Z261⟩,⟨(R Z696 u30 30),(R u107 (R u91 Z3041 91) 107),(R (R (R Z5870 u60 60) u120 120) u124 124),(R Z696 u30 30)⟩,⟨Z1742,Z3733,Z1742,Z1742⟩,⟨(R Z2204 u105 105),(R (R Z4899 u72 72) u120 120),(R Z2204 u105 105),(R Z2204 u105 105)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R u113 Z2553 113),(R (R (R Z5461 u60 60) u86 86) u124 124),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z3182 u30 30) u64 64),Z6910,(R (R Z934 u86 86) u90 90)⟩,⟨Z1884,Z3873,Z1884,Z1884⟩,⟨(R u43 Z2244 43),(R Z4982 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z2269 107),(R (R Z5044 u60 60) u124 124),(R u65 Z20 65)⟩,⟨(R u65 Z440 65),(R u49 Z2576 49),(R (R (R (R Z5503 u60 60) u86 86) u120 120) u124 124),(R u65 Z440 65)⟩,⟨(R u28 Z998 28),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z6927 u16 16) u80 80),(R u28 Z998 28)⟩,⟨(R u45 Z1892 45),Z3878,(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨(R u65 Z64 65),(R u109 Z2327 109),(R (R (R (R Z5124 u60 60) u78 78) u90 90) u124 124),(R u65 Z64 65)⟩,⟨(R u107 Z545 107),Z2749,(R (R Z5750 u60 60) u124 124),(R u107 Z545 107)⟩,⟨(R Z1305 u90 90),Z3452,(R (R Z7292 u64 64) u128 128),(R Z1305 u90 90)⟩,⟨(R Z2044 u111 111),(R (R Z4612 u60 60) u124 124),(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨Z176,(R u109 Z2361 109),(R (R (R Z5219 u60 60) u86 86) u124 124),Z176⟩,⟨(R u45 Z627 45),(R u113 Z2928 113),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u45 Z627 45)⟩,⟨(R u94 Z1498 94),Z3654,(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),(R u94 Z1498 94)⟩,⟨Z2076,(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),Z2076,Z2076⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R u113 Z2508 113),(R (R Z5310 u60 60) u124 124),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u45 Z3121 45),(R (R Z6732 u16 16) u80 80),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1779,Z3761,Z1779,Z1779⟩,⟨(R u43 Z2214 43),(R Z4913 u78 78),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u107 Z2275 107),(R (R Z5055 u60 60) u124 124),(R u65 Z24 65)⟩,⟨Z471,(R u113 Z2616 113),(R (R (R Z5622 u60 60) u90 90) u124 124),Z471⟩,⟨(R u28 Z1009 28),Z3319,(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),(R u28 Z1009 28)⟩,⟨Z1965,Z3882,Z1965,Z1965⟩⟩,⟨⟨(R u65 Z69 65),(R u45 Z2332 45),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u65 Z69 65)⟩,⟨(R u107 (R u91 Z554 91) 107),(R (R Z2786 u86 86) u120 120),(R (R Z5808 u60 60) u124 124),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u28 Z1321 28),Z3458,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u28 Z1321 28)⟩,⟨Z2053,(R (R Z4698 u60 60) u124 124),Z2053,Z2053⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z2457 u16 16) u47 47),(R Z5245 u90 90),(R (R Z190 u72 72) u84 84)⟩,⟨(R u109 Z660 109),Z2964,(R (R Z5854 u60 60) u124 124),(R u109 Z660 109)⟩,⟨(R u31 Z1588 31),Z3680,(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R (R Z2100 u72 72) u120 120),(R (R Z4836 u72 72) u90 90),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩⟩,⟨⟨Z300,(R u113 Z2516 113),(R (R (R (R Z5349 u60 60) u84 84) u90 90) u124 124),Z300⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z3147 109),(R (R Z6766 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),Z3774,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u107 Z2228 107),(R (R Z4934 u60 60) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z2301 45),(R (R Z5077 u78 78) u84 84),(R u65 Z31 65)⟩,⟨Z489,(R (R Z2675 u120 120) u124 124),(R (R (R (R Z5647 u60 60) u90 90) u120 120) u124 124),Z489⟩,⟨Z1105,Z3392,(R (R Z7065 u16 16) u80 80),Z1105⟩,⟨Z1981,(R (R Z4109 u60 60) u124 124),Z1981,Z1981⟩⟩,⟨⟨(R u1 Z91 1),(R u45 Z2336 45),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u1 Z91 1)⟩,⟨(R Z587 u16 16),Z2804,(R (R Z5820 u60 60) u124 124),(R Z587 u16 16)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u95 95),Z3467,(R (R Z7327 u16 16) u80 80),(R (R (R u91 Z1408 91) u92 92) u95 95)⟩,⟨Z2059,(R (R Z4724 u60 60) u124 124),Z2059,Z2059⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z2482 u111 111) u128 128),(R (R Z5289 u60 60) u124 124),(R u65 Z226 65)⟩,⟨(R Z693 u16 16),(R (R Z2998 u90 90) u124 124),(R (R Z5866 u60 60) u124 124),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3708,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2180 u41 41),(R (R (R Z4891 u60 60) u72 72) u124 124),(R Z2180 u41 41),(R Z2180 u41 41)⟩⟩,⟨⟨(R Z348 u72 72),(R u113 Z2550 113),(R (R Z5432 u86 86) u90 90),(R Z348 u72 72)⟩,⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z3179 u64 64),(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1853,Z3861,Z1853,Z1853⟩,⟨(R u107 Z2240 107),(R Z4950 u84 84),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R (R Z5089 u78 78) u86 86) u90 90),(R u1 Z40 1)⟩,⟨(R (R Z510 u78 78) u90 90),(R u49 Z2688 49),(R (R Z5740 u60 60) u124 124),(R (R Z510 u78 78) u90 90)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z3432,(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R Z2017 u47 47),(R (R Z4241 u60 60) u124 124),(R Z2017 u47 47),(R Z2017 u47 47)⟩⟩,⟨⟨Z158,(R u109 Z2356 109),(R (R (R Z5191 u60 60) u78 78) u124 124),Z158⟩,⟨(R (R Z617 u80 80) u92 92),(R Z2834 u120 120),(R (R Z5835 u60 60) u124 124),(R (R Z617 u80 80) u92 92)⟩,⟨(R u28 Z1427 28),Z3612,(R (R Z7385 u16 16) u80 80),(R u28 Z1427 28)⟩,⟨Z2066,(R (R (R Z4748 u60 60) u72 72) u124 124),Z2066,Z2066⟩⟩,⟨⟨Z262,(R (R (R Z2486 u80 80) u111 111) u128 128),Z5301,Z262⟩,⟨(R (R Z697 u16 16) u30 30),(R u107 (R u91 Z3044 91) 107),(R Z5871 u120 120),(R (R Z697 u16 16) u30 30)⟩,⟨Z1755,Z3739,Z1755,Z1755⟩,⟨(R Z2205 u105 105),(R (R (R Z4901 u60 60) u72 72) u124 124),(R Z2205 u105 105),(R Z2205 u105 105)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R u113 Z2555 113),(R (R (R Z5478 u60 60) u86 86) u124 124),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z960 u27 27),(R (R Z3184 u30 30) u64 64),(R (R Z6916 u64 64) u128 128),(R Z960 u27 27)⟩,⟨Z1885,Z3874,Z1885,Z1885⟩,⟨(R u43 Z2246 43),(R (R (R Z4988 u60 60) u90 90) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z2270 107),(R (R Z5048 u60 60) u124 124),(R u65 Z21 65)⟩,⟨(R u65 Z449 65),(R u49 Z2579 49),(R (R (R Z5506 u60 60) u86 86) u124 124),(R u65 Z449 65)⟩,⟨Z999,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R Z6928 u16 16) u80 80),Z999⟩,⟨(R u109 Z1918 109),Z3879,(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨(R u65 Z65 65),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z5126 u78 78) u90 90),(R u65 Z65 65)⟩,⟨(R u107 Z547 107),Z2750,(R (R Z5751 u60 60) u124 124),(R u107 Z547 107)⟩,⟨(R u28 Z1309 28),Z3454,(R (R Z7293 u16 16) u80 80),(R u28 Z1309 28)⟩,⟨(R Z2048 u111 111),(R (R Z4640 u60 60) u124 124),(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z182,(R u109 Z2363 109),(R Z5242 u90 90),Z182⟩,⟨(R u45 Z628 45),(R Z2942 u105 105),(R Z5848 u120 120),(R u45 Z628 45)⟩,⟨(R Z1518 u95 95),Z3672,(R (R Z7443 u64 64) u128 128),(R Z1518 u95 95)⟩,⟨Z2077,(R (R Z4797 u72 72) u84 84),Z2077,Z2077⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R u113 Z2509 113),(R (R Z5311 u60 60) u124 124),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z3134 109),(R (R Z6748 u16 16) u80 80),(R (R Z776 u95 95) u111 111)⟩,⟨(R u43 Z1789 43),Z3762,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u43 Z2222 43),(R (R Z4917 u78 78) u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 Z2277 107),(R (R Z5057 u78 78) u84 84),(R u65 Z27 65)⟩,⟨Z472,(R u113 Z2617 113),(R (R (R Z5635 u60 60) u90 90) u124 124),Z472⟩,⟨(R Z1065 u23 23),Z3328,Z7032,(R Z1065 u23 23)⟩,⟨Z1967,Z3884,Z1967,Z1967⟩⟩,⟨⟨(R u65 Z70 65),(R u45 Z2333 45),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u65 Z70 65)⟩,⟨(R u107 (R u91 Z557 91) 107),Z2787,(R (R (R Z5811 u60 60) u120 120) u124 124),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u28 Z1322 28),Z3460,(R (R Z7315 u16 16) u80 80),(R u28 Z1322 28)⟩,⟨Z2056,(R (R Z4700 u60 60) u124 124),Z2056,Z2056⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z5265 u60 60) u124 124),(R (R Z192 u72 72) u84 84)⟩,⟨(R u109 Z663 109),Z2965,(R (R (R Z5857 u60 60) u120 120) u124 124),(R u109 Z663 109)⟩,⟨(R (R u31 (R (R Z1593 u23 23) u27 27) 31) u32 32),Z3683,(R (R u31 (R (R Z1593 u23 23) u27 27) 31) u32 32),(R (R u31 (R (R Z1593 u23 23) u27 27) 31) u32 32)⟩,⟨Z2175,(R (R (R Z4856 u60 60) u72 72) u124 124),Z2175,Z2175⟩⟩,⟨⟨Z309,(R u113 Z2518 113),(R (R Z5350 u84 84) u90 90),Z309⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z3150 109),(R (R Z6773 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z3799,Z1833,Z1833⟩,⟨(R u107 Z2229 107),Z4936,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z2309 45),(R (R (R Z5084 u78 78) u84 84) u120 120),(R u65 Z32 65)⟩,⟨Z500,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z5650 u60 60) u90 90) u124 124),Z500⟩,⟨Z1114,Z3393,(R (R Z7173 u16 16) u80 80),Z1114⟩,⟨Z1984,(R (R Z4111 u60 60) u124 124),Z1984,Z1984⟩⟩,⟨⟨(R u65 Z115 65),(R u45 Z2337 45),(R (R (R (R Z5187 u60 60) u78 78) u120 120) u124 124),(R u65 Z115 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R u87 Z2828 87),(R (R Z5825 u60 60) u124 124),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u95 95),Z3498,(R (R Z7330 u16 16) u80 80),(R (R (R u91 Z1409 91) u92 92) u95 95)⟩,⟨Z2063,(R (R Z4728 u60 60) u124 124),Z2063,Z2063⟩⟩,⟨⟨Z244,(R (R Z2483 u80 80) u111 111),Z5290,Z244⟩,⟨(R (R Z694 u16 16) u30 30),Z2999,(R (R Z5867 u60 60) u124 124),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3710,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2202 u105 105),(R (R (R Z4895 u60 60) u72 72) u124 124),(R Z2202 u105 105),(R Z2202 u105 105)⟩⟩,⟨⟨(R Z375 u16 16),(R u113 Z2551 113),(R (R (R (R Z5440 u60 60) u86 86) u90 90) u124 124),(R Z375 u16 16)⟩,⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R Z3180 u30 30) u64 64),(R (R Z6877 u64 64) u128 128),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z1859,Z3866,Z1859,Z1859⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z4961 u86 86),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z2315 109),(R (R (R (R Z5099 u60 60) u78 78) u86 86) u124 124),(R u1 Z44 1)⟩,⟨(R (R Z511 u78 78) u90 90),(R u113 Z2726 113),(R (R Z5744 u60 60) u124 124),(R (R Z511 u78 78) u90 90)⟩,⟨Z1254,Z3433,(R (R Z7201 u64 64) u128 128),Z1254⟩,⟨(R Z2018 u47 47),(R (R Z4244 u60 60) u124 124),(R Z2018 u47 47),(R Z2018 u47 47)⟩⟩,⟨⟨Z159,(R u109 Z2357 109),(R (R (R Z5205 u60 60) u84 84) u124 124),Z159⟩,⟨Z618,Z2841,(R (R Z5836 u60 60) u124 124),Z618⟩,⟨Z1466,Z3620,(R (R Z7389 u16 16) u80 80),Z1466⟩,⟨Z2067,(R (R (R Z4755 u72 72) u78 78) u90 90),Z2067,Z2067⟩⟩,⟨⟨Z263,(R u49 Z2505 49),(R (R Z5304 u60 60) u124 124),Z263⟩,⟨Z724,(R u107 (R u91 Z3045 91) 107),(R (R Z5872 u60 60) u124 124),Z724⟩,⟨Z1768,Z3756,Z1768,Z1768⟩,⟨(R Z2206 u105 105),(R (R (R Z4902 u60 60) u72 72) u124 124),(R Z2206 u105 105),(R Z2206 u105 105)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R u113 Z2556 113),(R (R (R Z5485 u60 60) u86 86) u124 124),(R (R Z379 u16 16) u24 24)⟩,⟨(R u91 (R u87 Z979 87) 91),(R u94 Z3202 94),(R (R Z6917 u16 16) u80 80),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1886,Z3875,Z1886,Z1886⟩,⟨(R u43 Z2247 43),(R (R Z5009 u60 60) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10661 ok10661)
