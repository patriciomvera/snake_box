import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s31692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 855787295239290930) (lf 57349)) (node (lf 1279072873654468620) (lf 83571339657240) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105016045559979) (lf 900819989488533558) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056415) (lf 9002947933666353479692) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 900806791724777500) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 1004417075240370184) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 90170691354660) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 94568939520044) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390243469) (lf 6715389548831227346974) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 1062972119015325738) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584176538450182222) (lf 1062977066146562152) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 83418980840614172431630340) (lf 756683904920027152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 927833890671411240) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 1044909887320424456) (lf 134704738771093) (lf 134704738771093)) (node (lf 3252619) (lf 8707800042780114944038) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1062957276816310340) (lf 1597587)) (node (lf 10805829785) (lf 756688306724732952) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150619963546) (lf 112162668904506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 8781451897892126474254) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261177481) (lf 107212048400400) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 900814488306286620) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 1099000914021089292) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1062940782262845478) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 107214464335924) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228259879) (lf 100066161770526) (lf 4228259879) (lf 4228259879)) (node (lf 1695823) (lf 122608298721342) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798452) (lf 6567833613938326896676) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1677910023) (lf 7600815242275805528080) (lf 1677910023) (lf 1677910023)) (node (lf 134702322573461) (lf 100067101294636) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 738678309214519308) (lf 974919) (lf 974919)) (node (lf 3522833) (lf 1071950177184972842) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 7379517368183718068248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 116561923440716) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 6272631656766815633428) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 107213658325020) (lf 11476787339) (lf 11476787339)) (node (lf 58827831877675) (lf 100064014286876) (lf 58827831877675) (lf 58827831877675)) (node (lf 99135754527527676485861384) (lf 122606553661476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 855780696961564720) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 109964249792584) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567259275278) (lf 86869875097630) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1712209) (lf 6493920521460625080328) (lf 1712209) (lf 1712209)) (node (lf 2023667) (lf 1044925280483213348) (lf 2023667) (lf 2023667))) (node (node (lf 31337759285257) (lf 6863008529720864587792) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 11543511084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630359) (lf 846766899294666764) (lf 1630359) (lf 1630359)) (node (lf 3408159) (lf 7674647272159237783600) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 3691323431) (lf 900803496814116888) (lf 3691323431) (lf 3691323431)) (node (lf 1450145) (lf 1032288) (lf 1450145) (lf 1450145)) (node (lf 8929278100447367282850) (lf 846773496901402644) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 900827138461597726) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 8456503324) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 1004407181514620964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429720636300764741676) (lf 127554087092280) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674638256168252833928) (lf 13087244384) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 92487031319406406334308386) (lf 819747497601056808) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912791199888) (lf 738665109437841416) (lf 114912791199888) (lf 114912791199888)) (node (lf 8255266875) (lf 792724797640802342) (lf 8255266875) (lf 8255266875))) (node (node (lf 972865490711117960) (lf 9664462864) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 7231916387398939181068) (lf 761931) (lf 761931)) (node (lf 3424565) (lf 1098981674983522352) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 9003074055346641010738) (lf 1138821)) (node (lf 10551960965571011592206) (lf 6862900447727854010392) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001394393267) (lf 113261912113206) (lf 138001394393267) (lf 138001394393267)) (node (lf 1663131) (lf 765699907113009166) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 107212987195422) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 86869874556956) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840311429) (lf 1004384090159480844) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 1044925284241702948) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 878301994975412276) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884133) (lf 94568603549726) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 950363986791481392) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902862) (lf 747687701855387684) (lf 16040902862) (lf 16040902862))) (node (node (lf 99516071190661) (lf 79173158928400) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 11275075624) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 8560226073697495678984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326211) (lf 846773498377797674) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 303139) (lf 7379472332187444281368) (lf 303139) (lf 303139)) (node (lf 12685107373) (lf 102262903668794) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 8781505941087655018510) (lf 794719) (lf 794719))) (node (node (lf 7379454313395251101828) (lf 878288798956634136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 94566456066076) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 1004396184921784334) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 801734202898137130) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361882121) (lf 107214598307894) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449600049) (lf 102265185058846) (lf 7449600049) (lf 7449600049)) (node (lf 100948774286038799349235726) (lf 1071979319612260414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662517) (lf 7674638258362913259556) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671562903) (lf 756683910691487760) (lf 10671562903) (lf 10671562903)) (node (lf 134702322458773) (lf 837764097147093036) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 801728703997820940) (lf 1777875) (lf 1777875)) (node (lf 3293461) (lf 1071960076816597034) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 100065759117336) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819325087) (lf 13691240524) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 846766899831537684) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 116559171977244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 102262903357468) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 116010289201200) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1062946279820984368) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 13691805772) (lf 88520417976457) (lf 88520417976457)) (node (lf 3288670225) (lf 7822194198753371848744) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412361) (lf 747685508200841224) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 936852087592583204) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988168) (lf 837748701971038224) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642841255) (lf 6863008549512073887796) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 6494019602851450667020) (lf 6510288981) (lf 6510288981)) (node (lf 3522847) (lf 103365904629808) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 127005875298439) (lf 116558433779736) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 87970057707528) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 9002812830075578630164) (lf 7047258181) (lf 7047258181))) (node (node (lf 774698310208405636) (lf 13087522846) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416805) (lf 6641584558137745408030) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 1098994318561935396) (lf 13893197963) (lf 13893197963)) (node (lf 130307833233580) (lf 104466222415934) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10134659219) (lf 1335422) (lf 10134659219) (lf 10134659219)) (node (lf 100617462112403) (lf 7600896320263237877800) (lf 100617462112403) (lf 100617462112403)) (node (lf 942163) (lf 747672308692598792) (lf 942163) (lf 942163)) (node (lf 14020088513050675347548) (lf 8560081975002093977638) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946378251) (lf 9664708624) (lf 1946378251) (lf 1946378251)) (node (lf 11511025036863824265240) (lf 954862085505450036) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1007699) (lf 846774595876175884) (lf 1007699) (lf 1007699)) (node (lf 3506487) (lf 8707718983484380266544) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 129754989428792) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 86871619387416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528610995) (lf 12214599734) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321749) (lf 1071944681774759950) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370119) (lf 878300893047848976) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833158153) (lf 918826688060915740) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 1004396184787566604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 765703206855852070) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600770206283894702214) (lf 954870335466537012) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707655931444491223180) (lf 810734800788160542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1004417077924724784) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 8560036937906308562980) (lf 16846315699) (lf 16846315699))) (node (node (lf 810731505810817156) (lf 6715326490739862650896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864341) (lf 11275321384) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 720657313635139596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 9002803834970951778346) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 102263038115898) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 792721505279934484) (lf 1827023) (lf 1827023))) (node (node (lf 2885787659) (lf 900827138058944536) (lf 2885787659) (lf 2885787659)) (node (lf 792726454291169416) (lf 98962489376796) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729796874309) (lf 1004417075643023374) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059530792) (lf 936842191719497770) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10035389090457605750796) (lf 13087719478) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449436199) (lf 109961766567966) (lf 7449436199) (lf 7449436199)) (node (lf 131405666967695) (lf 1062977070374420584) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443416757) (lf 801730897383931940) (lf 16443416757) (lf 16443416757))) (node (node (lf 12282159251) (lf 774698307187736592) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 900814491930394668) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777815) (lf 936836692819181580) (lf 1777815) (lf 1777815)) (node (lf 3424537) (lf 8707718980185845383210) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 7527109335172172431384) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819341489) (lf 113258154164302) (lf 12819341489) (lf 12819341489)) (node (lf 1990887) (lf 6567806583544469602324) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 1335324) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053944578930204834) (lf 954875276826345500) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443769540) (lf 127558315409512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 103366039699506) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817677) (lf 116561319559252) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318390276241) (lf 810740298346299432) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535388905489) (lf 87970057486344) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007257) (lf 8707718976887310499876) (lf 2007257) (lf 2007257))) (node (node (lf 88520954929289) (lf 7822320286348798918672) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 7010528436916257636364) (lf 6510288921) (lf 6510288921)) (node (lf 3326245) (lf 1062946276330897456) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486322021408760414342) (lf 83571205996568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 1004393985495842824) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 855787293226024980) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 819747502097350696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 7527028273677414498334) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 122608164323366) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307430383788) (lf 129754989854828) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7748434236364146507923) (lf 684626310076760080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 837761898123837480) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 7674611221371986198536) (lf 1990867) (lf 1990867)) (node (lf 1711436585663037532) (lf 846774597621006374) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671579275) (lf 774702701744455704) (lf 10671579275) (lf 10671579275)) (node (lf 1405154423310975000) (lf 12080611380) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1007643) (lf 936825693676175372) (lf 1007643) (lf 1007643)) (node (lf 3277113) (lf 8560226095687728234544) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1071971067906097208) (lf 1204363)) (node (lf 8191210140627843104910) (lf 6715371531134182948888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001260109995) (lf 12214845494) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 8781397854696597929998) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001325701) (lf 878304191582781456) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728186064937) (lf 92367298560028) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 1004407179904008204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 103365234393126) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394254614662) (lf 12080144436) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288686631) (lf 6863008537417445982238) (lf 3288686631) (lf 3288686631)) (node (lf 8707800064226900869260) (lf 122608164421682) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415221) (lf 846770199440212004) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954862087250813060) (lf 711647914417700880) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996995733) (lf 98967589650476) (lf 103915996995733) (lf 103915996995733)) (node (lf 729111) (lf 6567707499954620760076) (lf 729111) (lf 729111)) (node (lf 3293453) (lf 9002812842170206535722) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 810731502253277208) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 13422559304) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348696) (lf 855771900063236116) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10403029131) (lf 107212585271320) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 837769590141796380) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1062972117538930708) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1098971778305130538) (lf 15638241481) (lf 15638241481))) (node (node (lf 88520417992845) (lf 12483584058) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228177935) (lf 116558836432926) (lf 4228177935) (lf 4228177935)) (node (lf 8191291231262545068174) (lf 7674476113383164837896) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800691) (lf 103365099323428) (lf 8523800691) (lf 8523800691))) (node (node (lf 6715326495144419672198) (lf 810727104206766096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 927836087681400876) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 6272631652368769122316) (lf 1827015) (lf 1827015)) (node (lf 3440925) (lf 9003056036550084984874) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 837753102030815256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564849) (lf 14228095060) (lf 1564849) (lf 1564849)) (node (lf 1925315) (lf 8560054943508725055508) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136196747268) (lf 10939777052) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 113258154016796) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1004399484933111844) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 1071954578587369522) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674566190327676371080) (lf 786467) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1466419) (lf 6863008542915004121128) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 1044923083607834632) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523849851) (lf 9003074047650059616292) (lf 8523849851) (lf 8523849851))) (node (node (lf 7969714099905612644488) (lf 112159850332176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161174) (lf 102266661453876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 6567833600744187363340) (lf 14564368537) (lf 14564368537)) (node (lf 3211569) (lf 882808892869345328) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 83571340443672) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 122604673761288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 747687708834709540) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080514063) (lf 107213659013160) (lf 2080514063) (lf 2080514063)) (node (lf 130303739125925) (lf 92369580261406) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 122608164356138) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291535) (lf 1071961175657136190) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29139004497941) (lf 83572547584016) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 918826691416653864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 8560081958509419560968) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884494345342271550) (lf 1044926379994841126) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 837756402512576650) (lf 954846689523630104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957843482) (lf 102266795671606) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810635) (lf 1062952875548573708) (lf 1810635) (lf 1810635)) (node (lf 3522875) (lf 9003083061446384140336) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 1062952878098710578) (lf 155655)) (node (lf 10478164980977407000588) (lf 6198817661073102192664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559963) (lf 112162400469046) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826971) (lf 720657313769357326) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 86867861291036) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 1044957718224109576) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 103365100175396) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431691) (lf 11544059948) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304007577765) (lf 6862963501421172195358) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 1071979318270083114) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877774) (lf 1099005863165591656) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 99516071190675) (lf 837748699420655632) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 116559507521576) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 936852085713534984) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 8781587019075087368230) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 1062963873886077008) (lf 7158066364012550996100)) (node (lf 10805829777) (lf 92369177608216) (lf 10805829777) (lf 10805829777)) (node (lf 9224218816401005428890) (lf 113262180548666) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369885) (lf 103363622928398) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261243017) (lf 89619862372368) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 927836086473162780) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 122606285078542) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1071947981517602854) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 837769597188259894) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288653839) (lf 819742001921966110) (lf 3288653839) (lf 3288653839)) (node (lf 44535523139599) (lf 127558315638888) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724904574675183108148) (lf 792723698129174564) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691192343) (lf 7822176171160722800656) (lf 3691192343) (lf 3691192343)) (node (lf 103915996881045) (lf 819749698637578284) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 747685508469276684) (lf 581655) (lf 581655)) (node (lf 3358995) (lf 1098971775351849002) (lf 3358995) (lf 3358995)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 7527091320773662916632) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672799) (lf 13690994764) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 6493992585651732906004) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 100066497314844) (lf 13624270987) (lf 13624270987)) (node (lf 7181131819) (lf 900822184887795740) (lf 7181131819) (lf 7181131819)) (node (lf 128106595147973) (lf 122606687879206) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 882802294725836848) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 13423108168) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450033) (lf 10604216350) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 846758102933078024) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023655) (lf 1062939679261130788) (lf 2023655) (lf 2023655))) (node (node (lf 10330428896601853558792) (lf 819734303461523472) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 94566456492076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 7010501415318493364236) (lf 2023575) (lf 2023575)) (node (lf 3440927) (lf 8707664940288851722288) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 112160387203096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 104466222547104) (lf 8456732768) (lf 104466222547104) (lf 104466222547104)) (node (lf 1876069) (lf 9002803822876323872788) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 107212987695134) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964965) (lf 1015836) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 950367284521107492) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 129753110380600) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 13087260768) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 100066832859176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912791167120) (lf 846766899026231304) (lf 114912791167120) (lf 114912791167120)) (node (lf 16846315707) (lf 846773498109362214) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 79173159485456) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 918833288352202804) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007709) (lf 8707655913298387664908) (lf 1007709) (lf 1007709)) (node (lf 3359031) (lf 7231979457584931782704) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 104466221613112) (lf 1204357)) (node (lf 10551960982613777399830) (lf 7379409281792660979736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001394393259) (lf 927841587252805686) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056347) (lf 792721504877281294) (lf 2056347) (lf 2056347))) (node (node (lf 92918464454791) (lf 878285499884830736) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061861) (lf 810740295393411100) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377182341) (lf 122606285062156) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 1062939682751217700) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 900818892459933748) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739076749) (lf 774706005782396958) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1004407182319927344) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877774) (lf 846768000416923684) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108257235077) (lf 79173293146128) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 92367299018792) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 8707800026287440527368) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3350935) (lf 7010555475006696325162) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 7600833261072361553944) (lf 319523) (lf 319523)) (node (lf 103916399665325) (lf 102263037886522) (lf 103916399665325) (lf 103916399665325)) (node (lf 778319) (lf 738678309751390228) (lf 778319) (lf 778319))) (node (node (lf 7379454317793297612932) (lf 878296495538143256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 819754091852234780) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453701) (lf 1004399483456716814) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760168) (lf 93469226237994) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 44533509398537) (lf 12214255651) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449485327) (lf 837756400431480862) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929465358) (lf 1062972120760156228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706483601589) (lf 8560081973902582349860) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10268893319) (lf 6715389541134645952528) (lf 10268893319) (lf 10268893319)) (node (lf 846776247694688404) (lf 7600959372857044434988) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827033) (lf 87970325921804) (lf 1827033) (lf 1827033)) (node (lf 3326229) (lf 7231979454286396899370) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 819738703387082776) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 116562057658446) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 7231862348601457147924) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 116561319460892) (lf 1155085) (lf 1155085)) (node (lf 129204227498123) (lf 102263037575196) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668906181) (lf 122607358967856) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 1071953479075741744) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316510998665) (lf 112161125810252) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941055115281) (lf 94569274638376) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523123217) (lf 765699906710355976) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023669) (lf 1062952877159186468) (lf 2023669) (lf 2023669))) (node (node (lf 10330573028832560971784) (lf 102264245534736) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015642841239) (lf 7527091336166825705524) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 6567806579146423091212) (lf 5973385289) (lf 5973385289)) (node (lf 3195173) (lf 855780690384846896) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 819747502366670982) (lf 954846692208443416) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 614467) (lf 87970057805832) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 103364025581588) (lf 7047258149) (lf 7047258149))) (node (node (lf 918813498284261508) (lf 89620801880094) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926672416781) (lf 6715371534432717832222) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634004080183119200394) (lf 1004396186532397094) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 107764757299268) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403094675) (lf 1597566) (lf 10403094675) (lf 10403094675)) (node (lf 133602945179827) (lf 837761896110571560) (lf 133602945179827) (lf 133602945179827)) (node (lf 679955) (lf 846767998537875464) (lf 679955) (lf 679955)) (node (lf 1711436586065756268) (lf 8707655927592038826022) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3959660571) (lf 79173293932560) (lf 3959660571) (lf 3959660571)) (node (lf 1405154423445291048) (lf 12080382004) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 679963) (lf 7674647252368028483596) (lf 679963) (lf 679963)) (node (lf 3522871) (lf 8781505959779352690736) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 134153036005432) (lf 1204359)) (node (lf 87421577519247) (lf 711652312329994264) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911211163) (lf 100063880413238) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 846766899428884494) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 819744752043212816) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999397) (lf 927833887449874460) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 1004399483322499084) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 792724804620124198) (lf 7449927751) (lf 7449927751))) (node (node (lf 927820697673220230) (lf 107214464090164) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8707709976289488486540) (lf 98966650126366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 1044957720908464176) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 6494019616045590200356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 711647912404434960) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 92367433465896) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 6051198665889813790732) (lf 729171) (lf 729171)) (node (lf 3293449) (lf 801734195918815274) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 774702707247513624) (lf 1368227) (lf 1368227)) (node (lf 4228341815) (lf 112163608428616) (lf 4228341815) (lf 4228341815)) (node (lf 1826975) (lf 801728704534691860) (lf 1826975) (lf 1826975))) (node (node (lf 2885804043) (lf 954870333587488792) (lf 2885804043) (lf 2885804043)) (node (lf 1044931881915957412) (lf 12080021532) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535120437257) (lf 1071979316391034894) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353596925313064) (lf 1044928582776586282) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10035389090457605750792) (lf 107214598537270) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228210703) (lf 918821191845249054) (lf 4228210703) (lf 4228210703)) (node (lf 131405532717199) (lf 1099008066416705644) (lf 131405532717199) (lf 131405532717199)) (node (lf 134705544077493) (lf 846774597486788644) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546503) (lf 94567664025616) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675319459988) (lf 918828888426643500) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728711) (lf 1044923083876270092) (lf 1728711) (lf 1728711)) (node (lf 3522841) (lf 8781505956480817807402) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 837753100017549336) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819341473) (lf 13825441870) (lf 12819341473) (lf 12819341473)) (node (lf 1892547) (lf 765693304271880212) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 1597468) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053936882281627786) (lf 13690830876) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7969930299079227113608) (lf 130856850292846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 936846589766008882) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559501) (lf 14228414548) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686289) (lf 98967321215016) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 103364831543304) (lf 53331750395921) (lf 53331750395921)) (node (lf 1908953) (lf 8781505953182282924068) (lf 1908953) (lf 1908953))) (node (node (lf 88520954912905) (lf 109960827043856) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322663) (lf 819754096549871668) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 7231889365801174908940) (lf 5973286937) (lf 5973286937)) (node (lf 3162407) (lf 1071953475719856176) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209159) (lf 3416479) (lf 40133852209159) (lf 40133852209159)) (node (lf 1035927981061849222) (lf 83571340214296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 1004396184519131144) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1062952876085444628) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401540) (lf 837761900606865448) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577771) (lf 7600815249972386922526) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 1004407181648838694) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 130854501482606) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 5829855753602429288464) (lf 1220629) (lf 1220629)) (node (lf 133603213631667) (lf 7822320299542938452008) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728659) (lf 792708304966385672) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 8781451911086266007590) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550660251) (lf 819738698689249304) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 12080627764) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 1062926485121597452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359035) (lf 8781587024572645507120) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 936853188714823742) (lf 1335435)) (node (lf 8191210140627843072142) (lf 7379454317788934766616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7010609527555859234970) (lf 100064014860342) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 846770197963816974) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187370117) (lf 89619862126608) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128457) (lf 92367432777756) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 1004410478438940684) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 855775199403425830) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (node (lf 4228259883) (lf 7527091324072197799966) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898132620) (lf 14966816824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329300565) (lf 7010528450110397169700) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237015) (lf 6715371526736136437776) (lf 1237015) (lf 1237015)) (node (lf 134702859460787) (lf 810742499382820908) (lf 134702859460787) (lf 134702859460787)) (node (lf 680007) (lf 666609714423037964) (lf 680007) (lf 680007)) (node (lf 3375377) (lf 103365501976618) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 98966247473176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 13422788680) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457348688) (lf 936836693356052500) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 107212585287704) (lf 11476770955) (lf 11476770955)) (node (lf 3959791659) (lf 100062001020956) (lf 3959791659) (lf 3959791659)) (node (lf 99135754527527676485877828) (lf 90170691575844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 801737501433020464) (lf 15638241449) (lf 15638241449))) (node (node (lf 97316511015053) (lf 13087752250) (lf 97316511015053) (lf 97316511015053)) (node (lf 7449600039) (lf 954849990877544478) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125297806) (lf 720654014831771656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896951) (lf 855774093315080228) (lf 7986896951) (lf 7986896951))) (node (node (lf 1253401) (lf 98965710602256) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 954857685445673004) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023647) (lf 6493992581253686394892) (lf 2023647) (lf 2023647)) (node (lf 3490077) (lf 9003074050948594499626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 7822320290746845429784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564833) (lf 14228111444) (lf 1564833) (lf 1564833)) (node (lf 1925283) (lf 9002776801278559600660) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 13087260700) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131685) (lf 14227767324) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 122606552809508) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 12617777208) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638247921714299016) (lf 1335392) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 32439284441139) (lf 7527091329569755938856) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858284177) (lf 1062937482117349384) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389615723) (lf 846770199574429734) (lf 8389615723) (lf 8389615723))) (node (node (lf 972865490711134356) (lf 918813497142902800) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 837768495059386420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777865) (lf 792710503989641228) (lf 1777865) (lf 1777865)) (node (lf 3162419) (lf 936852088397889584) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 756691601501437980) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 122608164077576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 765702107344224292) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 92369916510248) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059277) (lf 756691607138664478) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 1004407181917274154) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 1062957274937262148) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190542357) (lf 684626316519211024) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061900174174208146) (lf 927833888658145320) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632900) (lf 7674647250169005228040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 115457101795695841518534718) (lf 855787294433984550) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1279038238836817932) (lf 83569326391320) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104749883086422042) (lf 837769594571014198) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056413) (lf 1098981672567603212) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 103366038847538) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1071960077353467954) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 6641539518842936737816) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399648939) (lf 918834387998048310) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 738678309348737038) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 10603446300) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 1062972116733624328) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 882795697656070180) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 13087637548) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577741) (lf 7600833264370896437278) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 122607358115888) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935654) (lf 1099008062188847212) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108257235091) (lf 79171279880208) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864371) (lf 954855488301465640) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 7674701293364533772296) (lf 134705007206549) (lf 134705007206549)) (node (lf 3293443) (lf 6567833617236861780010) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3539285) (lf 1099008064067895404) (lf 1089541)) (node (lf 10805780625) (lf 756688308603781144) (lf 10805780625) (lf 10805780625)) (node (lf 9224227823600260169882) (lf 116560715481146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 1071934784022183950) (lf 14832804045) (lf 14832804045))) (node (node (lf 6198790635083801870468) (lf 107212048416784) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 94564442800156) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 1004392886386851854) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1098969579281874982) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 954863187500105782) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449485351) (lf 819742002056183838) (lf 7449485351) (lf 7449485351)) (node (lf 61028331806791) (lf 129757338894444) (lf 61028331806791) (lf 61028331806791)) (node (lf 112434676543674628493180980) (lf 846773497975144484) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691241495) (lf 756683908678221840) (lf 3691241495) (lf 3691241495)) (node (lf 134702859460773) (lf 837764095133827116) (lf 134702859460773) (lf 134702859460773)) (node (lf 974871) (lf 765699906978791436) (lf 974871) (lf 974871)) (node (lf 3178773) (lf 855787294702420010) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 7822239225953552613400) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 112158508318796) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 6567779561946705330196) (lf 1892581) (lf 1892581))) (node (node (lf 11476885643) (lf 107214597963804) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 102261024309276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147913) (lf 116009886548010) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 936845490254381104) (lf 7315742795) (lf 7315742795))) (node (node (lf 114909770817679) (lf 13423370312) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288703017) (lf 10604232734) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412365) (lf 7674512142180183867400) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023607) (lf 1098968476816965668) (lf 2023607) (lf 2023607))) (node (node (lf 10330573011789929414664) (lf 100065222246416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 11543740460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 8707601870102859120652) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3473695) (lf 8781451916583824146480) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 918817895323631640) (lf 100616656707719) (lf 100616656707719)) (node (lf 1597507) (lf 1032316) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 801722101290909716) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 10603487262) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 1032220) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 1044957720103157796) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 130852622024760) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3422724115) (lf 1335420) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 819747499480105000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912656949392) (lf 7674584199774221926408) (lf 114912656949392) (lf 114912656949392)) (node (lf 16846250171) (lf 7010555472807673069606) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080612379) (lf 79173293703184) (lf 2080612379) (lf 2080612379)) (node (lf 31339772715033) (lf 113261777895476) (lf 31339772715033) (lf 31339772715033)) (node (lf 761883) (lf 9002803818478277361676) (lf 761883) (lf 761883)) (node (lf 3408183) (lf 7674701315354766327856) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 114361826410552) (lf 1335429)) (node (lf 10551960982613777399822) (lf 7822131139562495524888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 116560447045686) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956932425629850) (lf 103364831592462) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499207) (lf 107212047613968) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786647049) (lf 819747494782369820) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 1004392886252634124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1071946882005975076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113810124955783) (lf 900827139937992756) (lf 113810124955783) (lf 113810124955783)) (node (lf 6936768500368374268044) (lf 6715425577628246376478) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 950367285326413872) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679219) (lf 7010510435711887654948) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136316053) (lf 6198817656675055681552) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 92367433236520) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 8781587002582412951560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 7231916403891613597738) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 7822194189957278826520) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 12483264570) (lf 12685058221) (lf 12685058221)) (node (lf 1040479) (lf 747685509006147604) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793767399558) (lf 878300893584719896) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289445) (lf 837768490630152220) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259987013) (lf 122608164126734) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 103365502828586) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035244958226898321416) (lf 12215148598) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228210727) (lf 837756400565698590) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644900102929432590) (lf 1071979320014913604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443547861) (lf 8707655926492527198244) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282175639) (lf 7379472327789397770256) (lf 12282175639) (lf 12282175639)) (node (lf 1098981675319574692) (lf 900814489917128748) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777863) (lf 103364831576076) (lf 1777863) (lf 1777863)) (node (lf 3375385) (lf 7674701312056231444522) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 819738703521300504) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015911309471) (lf 954876379156611150) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 9002749779680795328532) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559947) (lf 10939531292) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167022219) (lf 13422362652) (lf 129205167022219) (lf 129205167022219)) (node (lf 128106595131529) (lf 14966587448) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1098975076840013872) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 112163273293900) (lf 114908697043081) (lf 114908697043081)) (node (lf 1369121227708629008) (lf 6715425583125804515368) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53331750412305) (lf 792721504474628104) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023657) (lf 1071960076413943844) (lf 2023657) (lf 2023657))) (node (node (lf 88520954929301) (lf 837748703850086416) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322675) (lf 7822239241346715402292) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 765688906225369100) (lf 5973385241) (lf 5973385241)) (node (lf 3260709) (lf 936845484885475376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981128999074) (lf 954846692342661144) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 122606285029384) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1062930883168108564) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046280383705464964) (lf 107212987924510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 6862945487022662680606) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1004399485067329574) (lf 1679437) (lf 1679437)) (node (lf 130307833036972) (lf 114361827065936) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12013707411) (lf 10939777148) (lf 12013707411) (lf 12013707411)) (node (lf 102816485367955) (lf 102265856147496) (lf 102816485367955) (lf 102816485367955)) (node (lf 1745107) (lf 7674593206973476683784) (lf 1745107) (lf 1745107)) (node (lf 1711436586065756252) (lf 8781442903887011250214) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3959676955) (lf 711652306021744664) (lf 3959676955) (lf 3959676955)) (node (lf 11511025036863824265240) (lf 98964368785460) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1007691) (lf 8707664920497642422284) (lf 1007691) (lf 1007691)) (node (lf 3178809) (lf 9002866888664269963312) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1044949469739221048) (lf 1335431)) (node (lf 8191075032088930599054) (lf 711652312464211992) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001528610987) (lf 100064014630966) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389402717) (lf 7010501416418004992014) (lf 8389402717) (lf 8389402717))) (node (node (lf 92918464454789) (lf 878301992559493136) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 92365419511836) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 122608164110348) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 801732003874881574) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394321764490) (lf 12080021539) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8707709974640019669132) (lf 810734802667208734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1071979318672736304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 6567806592340562624548) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 86871082516496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11363716796102272647188) (lf 7527082324569524437036) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 729159) (lf 6272559594774731063308) (lf 729159) (lf 729159)) (node (lf 3326217) (lf 846774597889441834) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 7379508360984463310872) (lf 1400995) (lf 1400995)) (node (lf 34638576148511) (lf 113263120072776) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 87970862792724) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 80396297311661228071944203) (lf 107212585041944) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1044931881915957384) (lf 98964368424988) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57730333745221) (lf 950349691261059092) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 1062942981286101034) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389090457605734408) (lf 107214866743354) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7449600043) (lf 112160789856286) (lf 7449600043) (lf 7449600043)) (node (lf 131405532684431) (lf 5460866824533992112136) (lf 131405532684431) (lf 131405532684431)) (node (lf 1103514964915290292) (lf 8707664933691781955620) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282224791) (lf 6715425569931664982032) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 112161729380396) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 1062937482385784844) (lf 2023635) (lf 2023635)) (node (lf 3375389) (lf 9002866885365735079978) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 102264782405656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564861) (lf 13825458254) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 846770198366470164) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 10939760668) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633913990596238000266) (lf 13825064988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 1004393987374891044) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 1044932980823097394) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559497) (lf 14228676692) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879653521) (lf 810740300225347624) (lf 11879653521) (lf 11879653521)) (node (lf 53331750363153) (lf 855771899257929736) (lf 53331750363153) (lf 53331750363153)) (node (lf 135256306680024) (lf 9002866882067200196644) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119307280490633) (lf 900799098767605776) (lf 119307280490633) (lf 119307280490633)) (node (lf 855784546461073558) (lf 819754096684089396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 8707628891700623392780) (lf 14564368585) (lf 14564368585)) (node (lf 3162411) (lf 1098975073886732336) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (node (lf 1384489) (lf 10201563160) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 950356287525617672) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1071960075340202004) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 7822176178857304195102) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 1004399485335765034) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 134153036365940) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 15944596496403) (lf 7822104113566684741648) (lf 15944596496403) (lf 15944596496403)) (node (lf 6863008549520194945170) (lf 112161460944936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 7010555456314998652936) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 103365233541158) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627475) (lf 837753097467166744) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 98964503232564) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 882808890453426188) (lf 1827037) (lf 1827037)) (node (lf 3391803) (lf 9002947953457562779696) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 1062953978281427006) (lf 1597579)) (node (lf 8191210140077751713934) (lf 7600815246673852039192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029098) (lf 109963645616186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 846773496498749454) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001391241) (lf 107212048171024) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 819749693805658140) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 1044957718492545036) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 936839992696242214) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 107214464319540) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288686607) (lf 7600878300367170224158) (lf 3288686607) (lf 3288686607)) (node (lf 8707854107422429315212) (lf 122608297689144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329300533) (lf 8707628904894762926116) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1677910035) (lf 6862945479326081286160) (lf 1677910035) (lf 1677910035)) (node (lf 99517816152213) (lf 7379517379178834346028) (lf 99517816152213) (lf 99517816152213)) (node (lf 974931) (lf 846758103201513484) (lf 974931) (lf 974931)) (node (lf 3408145) (lf 882798990016839722) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 810731504132325400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823216705567) (lf 13422805064) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457315920) (lf 1044923084413141012) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624254603) (lf 107212987154460) (lf 13624254603) (lf 13624254603)) (node (lf 3020251147) (lf 12214255644) (lf 3020251147) (lf 3020251147)) (node (lf 99135164195684672269221896) (lf 116009483894820) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638012073) (lf 96767761121328) (lf 15638012073) (lf 15638012073))) (node (node (lf 114908697059469) (lf 107214866972730) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449403407) (lf 10603986974) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125265038) (lf 7674485120582419595272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800679) (lf 882795691481956388) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759301653) (lf 810727106085814288) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638307680295) (lf 116559775957036) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 6567779557548658819084) (lf 1826967) (lf 1826967)) (node (lf 3522845) (lf 9003083058147849257002) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 900803494800850968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548465) (lf 116556689277012) (lf 1548465) (lf 1548465)) (node (lf 1990851) (lf 6567833605142233874452) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 878296495940796446) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055131661) (lf 786460) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 116011094540324) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 104464342564920) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 1597536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 63225610002451) (lf 7600878305864728363048) (lf 63225610002451) (lf 63225610002451)) (node (lf 114912724066449) (lf 1098966279136378888) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389615675) (lf 7010528451209908797478) (lf 8389615675) (lf 8389615675))) (node (node (lf 972861642219094152) (lf 113259361976336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 837768495193604148) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564270233) (lf 846773496364531724) (lf 14564270233) (lf 14564270233)) (node (lf 3195187) (lf 1062952877964492848) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 774706000279355420) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 1004407179635572744) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 792723705108496420) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301739535) (lf 107213659029544) (lf 5301739535) (lf 5301739535)) (node (lf 130303739125901) (lf 756691607272882206) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 1004417077522071594) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 1062963872007028816) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801155093) (lf 684626316653428752) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061901273685835922) (lf 113260972589096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 103363220275208) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3162371) (lf 1071960076548161574) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 10200776728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124557991190806554) (lf 837769594705231926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 7674701295563557027852) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 1062947375842525234) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1098981675117740082) (lf 1106053)) (node (lf 1302559) (lf 6715326495137909162008) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 927841585239539766) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056395) (lf 747685508603494414) (lf 2056395) (lf 2056395))) (node (node (lf 79791760605869320014209028) (lf 3539327) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 86869740339228) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 1004380791624548364) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 936838893184614436) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431687) (lf 819754099167117364) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915460010125) (lf 774706003769131038) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 122608164405296) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040935630) (lf 6494001601647080685604) (lf 16040935630) (lf 16040935630))) (node (node (lf 117110136283283) (lf 9663905808) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 954855488435683368) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 7674728314962298044424) (lf 134704470204565) (lf 134704470204565)) (node (lf 3318163) (lf 792726996664057898) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3359063) (lf 9003083069142965534782) (lf 872488965)) (node (lf 88521290481808) (lf 756688308737998872) (lf 88521290481808) (lf 88521290481808)) (node (lf 12685107381) (lf 12483035194) (lf 12685107381) (lf 12685107381)) (node (lf 14832795852) (lf 1071960074937548814) (lf 14832795852) (lf 14832795852))) (node (node (lf 7379382255801213173892) (lf 107212584484888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 11543085084) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 1004393985898496014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 792727003643379754) (lf 1908841) (lf 1908841))) (node (node (lf 26939175837705) (lf 954870335600754742) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228259855) (lf 837756398552432670) (lf 4228259855) (lf 4228259855)) (node (lf 100949364644900102929465414) (lf 130856850522222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662549) (lf 7010555471708161441828) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893331) (lf 756683910557270032) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460757) (lf 102266124582956) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 792721504743063564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3277077) (lf 1062952877561839658) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 819738701508034584) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 13691224140) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 738671706507608084) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 109964249595932) (lf 13624500363) (lf 13624500363)) (node (lf 102815948431499) (lf 12482723868) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 122606956314666) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 1044931881311469616) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559503) (lf 109964250021960) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288702993) (lf 86869875327006) (lf 3288702993) (lf 3288702993)) (node (lf 44535523155985) (lf 738678308946083848) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 855787294299766820) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560988180) (lf 819734305474789392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730988573316399126) (lf 11543756844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 9002749775282748817420) (lf 1777753) (lf 1777753)) (node (lf 3490079) (lf 9002812845468741419056) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 113259898847256) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 1004379691844468744) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 8707664924895688933396) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 8456732700) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1071979317867429924) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 134151156957240) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 82814444134824463330082835) (lf 1597564) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816619602099) (lf 819747499614322728) (lf 102816619602099) (lf 102816619602099)) (node (lf 696403) (lf 6494001586253917896712) (lf 696403) (lf 696403)) (node (lf 138004951548090) (lf 7674638259462424887334) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1946378259) (lf 9664692240) (lf 1946378259) (lf 1946378259)) (node (lf 31339638497305) (lf 116560312827956) (lf 31339638497305) (lf 31339638497305)) (node (lf 778267) (lf 801717703244398604) (lf 778267) (lf 778267)) (node (lf 3424567) (lf 8560145030894435418160) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 127555966140472) (lf 1597573)) (node (lf 10551960982613777367054) (lf 711652310450946072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276699) (lf 954863184882860086) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 855771899660582926) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325703) (lf 878288798419763216) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128485) (lf 837761893560287260) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 1004393985764278284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1098968479770247204) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 927840490224205876) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709976289488486564) (lf 6862999530218191224862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 1004410480854859824) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 7674593222366639472676) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 6641539514444890226704) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 11275305000) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 9002947931467330224136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 8707655929791062081578) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 774702705234247704) (lf 417827) (lf 417827)) (node (lf 103916332548268) (lf 12483280954) (lf 103916332548268) (lf 103916332548268)) (node (lf 778271) (lf 765699907515662356) (lf 778271) (lf 778271))) (node (node (lf 7379454317793767399556) (lf 878301993096364056) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 900818886352863260) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 1004407180038225934) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 882798996190953514) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389073414974177288) (lf 12214362166) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2886000655) (lf 900806793335734302) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644899552838074382) (lf 1071979320820219984) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443547829) (lf 9002803831672416895012) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 7600833256674315042832) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675319574676) (lf 109962706092076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023641) (lf 882793497290637324) (lf 2023641) (lf 2023641)) (node (lf 3408153) (lf 8560145027595900534826) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 7379535382582227583000) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015844192414) (lf 13825212494) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925351) (lf 6494019607249497178132) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559941) (lf 13087014940) (lf 15944059559941) (lf 15944059559941)) (node (lf 837764100167843978) (lf 109959484866588) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035209) (lf 14966816928) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 97867272749106) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773261) (lf 13826023502) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879686313) (lf 6862999535715749363752) (lf 11879686313) (lf 11879686313)) (node (lf 53331750395977) (lf 801728703729385480) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007273) (lf 1098981674178215972) (lf 2007273) (lf 2007273))) (node (node (lf 84122774184073) (lf 837748703984304144) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 819754094670823476) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 846770197829599244) (lf 6510288969) (lf 6510288969)) (node (lf 3309861) (lf 1044931877552980016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 10201333784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 1004392885984198664) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1098959680723943444) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891648401546) (lf 107212987940894) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390292645) (lf 7379454321087469649950) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 122606687027238) (lf 44535388921869) (lf 44535388921869)) (node (lf 1067481769849749676) (lf 127555966599272) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013756563) (lf 13087260796) (lf 12013756563) (lf 12013756563)) (node (lf 133603213615283) (lf 837761897989619752) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728707) (lf 8560036922513145774088) (lf 1728707) (lf 1728707)) (node (lf 1711436586065690716) (lf 801731996895559718) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10671579283) (lf 756688302966538264) (lf 10671579283) (lf 10671579283)) (node (lf 1405154423445192728) (lf 98964503003188) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 614427) (lf 103363488710668) (lf 614427) (lf 614427)) (node (lf 3211577) (lf 8707746005082144538672) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1062963868517138488) (lf 1597575)) (node (lf 8191210140627843104918) (lf 6641584554839210524696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 12214829110) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 846767998940528654) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499205) (lf 837759150552727568) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339370061833) (lf 11274616860) (lf 31339370061833) (lf 31339370061833)) (node (lf 6912811079) (lf 950363984375562252) (lf 6912811079) (lf 6912811079)) (node (lf 16577798375) (lf 91270202982438) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394321764486) (lf 12080930868) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8707709976289488437388) (lf 810734802801426462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1098994319367241776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329415253) (lf 765702100364902436) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087049461892) (lf 711647914283483152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996995749) (lf 810742497369554988) (lf 103915996995749) (lf 103915996995749)) (node (lf 974937) (lf 6493920523659648335884) (lf 974937) (lf 974937)) (node (lf 3358987) (lf 8781451913285289263146) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 7822230218754297856024) (lf 1466531) (lf 1466531)) (node (lf 69823216705591) (lf 116561655005256) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 103364831641620) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 1044931881915941000) (lf 98964502642716) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259970569) (lf 950356288330924052) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 1071950180540858410) (lf 15638257833) (lf 15638257833))) (node (node (lf 79724190736521) (lf 12482723875) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449436175) (lf 113260301500446) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125297862) (lf 720652915320127496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 9002812838871671652388) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 6862999522521609830416) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930803) (lf 918828890439909420) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 1098966279404814348) (lf 1728663) (lf 1728663)) (node (lf 3391773) (lf 8707746001783609655338) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 837753101896597528) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819243169) (lf 14227865684) (lf 12819243169) (lf 12819243169)) (node (lf 1990891) (lf 7231889370199221420052) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 13087244316) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578863022218) (lf 113258019799068) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 1004396186398179364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 1062947379332612146) (lf 16846250155) (lf 16846250155))) (node (node (lf 6493974569610265067656) (lf 116561319805012) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97318323159184) (lf 810740300359565352) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858317001) (lf 936836692550746120) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056315) (lf 9002893903664964468772) (lf 2056315) (lf 2056315))) (node (node (lf 720660063086346376) (lf 918813495263854608) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161190) (lf 837768493180338228) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777877) (lf 9002776796880513089548) (lf 1777877) (lf 1777877)) (node (lf 3457327) (lf 855787295105073200) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 10201579544) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 1004399483054063624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1098981673104474132) (lf 6778560549) (lf 6778560549))) (node (node (lf 43431850270727) (lf 92369916493864) (lf 43431850270727) (lf 43431850270727)) (node (lf 95119232770189) (lf 756691605259616286) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 116011094589482) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 936853186835775550) (lf 8523735147) (lf 8523735147))) (node (node (lf 46730922074131) (lf 684626314640162832) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061901273753084066) (lf 918826691282436136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972254741) (lf 7674638242969750470664) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544365527102) (lf 936839987327336486) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550627467) (lf 918817891967795224) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 837769592691966006) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810643) (lf 936852085981970444) (lf 1810643) (lf 1810643)) (node (lf 3506491) (lf 9003056039848619868208) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1098982775300456510) (lf 1335443)) (node (lf 88521357598865) (lf 7822176175558769311768) (lf 88521357598865) (lf 88521357598865)) (node (lf 9224227824150620029082) (lf 900822188511789114) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 846774596010393614) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187435657) (lf 13087408144) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824421) (lf 837764092583575580) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 1071979316256817164) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1044926383753330726) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854093) (lf 98966986276916) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449485355) (lf 819742000042917918) (lf 7449485355) (lf 7449485355)) (node (lf 8707854109071898083468) (lf 127558314950712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 9002776810074652622884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080579607) (lf 7527028265980833103888) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573477) (lf 7527091331768779194412) (lf 134702322573477) (lf 134702322573477)) (node (lf 778263) (lf 9002677717688710758412) (lf 778263) (lf 778263)) (node (lf 3457297) (lf 1062942977796014122) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 810731504266543128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 113263388508236) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1062937482922655764) (lf 843877) (lf 843877))) (node (node (lf 10403045515) (lf 92369915805724) (lf 10403045515) (lf 10403045515)) (node (lf 32438613270539) (lf 100063880069148) (lf 32438613270539) (lf 32438613270539)) (node (lf 99135754527527676485877768) (lf 90170691674148) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 103365905481776) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417992841) (lf 954873085252239432) (lf 88520417992841) (lf 88520417992841)) (node (lf 7449600015) (lf 86869740879902) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092016033906830) (lf 720657313366704136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800631) (lf 936838887815708708) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759301641) (lf 810727106220032016) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 954857687458938924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023623) (lf 738667308461096972) (lf 2023623) (lf 2023623)) (node (lf 3359007) (lf 801737494453698608) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 1015904) (lf 1548449) (lf 1548449)) (node (lf 1990819) (lf 792714902036152340) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 878300893987373086) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416811) (lf 8322285596) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 122608164306980) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 114359947362360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252850312) (lf 10939760736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 92484965266054652776169490) (lf 7822239234749645635624) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912791199944) (lf 6493992579054663139336) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523833403) (lf 8781415882289246978086) (lf 8523833403) (lf 8523833403))) (node (node (lf 972865490711134344) (lf 116557896908816) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9076653868811560468630) (lf 109963242962996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777817) (lf 7010555458514021908492) (lf 1777817) (lf 1777817)) (node (lf 3309875) (lf 1071960077219250224) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 819741997224149020) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840344261) (lf 950373879711924232) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 801730904363253796) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301854223) (lf 878301994438541356) (lf 5301854223) (lf 5301854223)) (node (lf 103915728511141) (lf 6641602572536254922782) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 1044957720505810986) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735119) (lf 1098992669026058320) (lf 8523735119) (lf 8523735119))) (node (node (lf 46732801187861) (lf 711647907975233552) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 927833890537193512) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 936823494652919816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3187075) (lf 8560226090190170095654) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873654468628) (lf 83571205439512) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105016045559987) (lf 109963377180726) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827019) (lf 8781587004781436207116) (lf 1827019) (lf 1827019)) (node (lf 3178821) (lf 1098976173398360114) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p31692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x974324902d20f60b4c83180c11b0a0c9c69e5083a10635c2843d08720ee35c4028814f9aee053c6c150958dce423e36586cd0c1941ee6b8907b1aed421e83b8d7104a635140b6837f00a235dc118837520f7419c18d83c91b0909a6330802304d21984011874920f306dc1ee425384a635c45e5907785ea360a5e5c37f04622f2c32386491b0610141bd801905a92f2e1bf823104ba0024005908306f6195c16a47dd808a34e400480511aee08c41758d831b16101484743ff84621a24387825d00160de2129c2531afe0b6413a80510722360c6c78307061234e46c580b10d8e0b143ea877f1092214c1ff82a31b12199437084ed09ee361c84b84a90c7d0ffe3a782b484a735fc1c88d831b1e0dfc0288d7704621a2412e800b210a053e1ff831b1b09014611890871afe053c6a2805106fe0e0c1c882531af6360c6c7829f0d1235b412e800b210a0ffc5e54051829e351484382310fba0a7c8408d8704a6428483b8d8500a20964003826f04d61a6c1da83c91b1235ec33481651b060e946c785790e1a41ec1b150778fba428414f8253213a41da028c14f1a8a1a246c790870fba0a7c840867f09aa42543318645214635c485082531b0e00dc233823104da09bc02880651a7a02cc84c90791b0a0f246bd81650e1a0014391909b0ef942661da814f1a8a1a246c790870fba0a7c840867f09aa425433190a104a641dc6c283c92131428e14f908d8462427c12c86450c8e4232850c29f04a6421c118822d045e35c46bd909f04b21914323826d06ce0b4284fc007001209bc32782d2a13b0a7c129908704620fcc83c8d7105a20b3c323800904b141e61fa907884a7421c8408d870462095c1298254a13721ac42f50779afe41dc1db9079a0f235ea83bc14f210e1f7414f90811b0e41dc83c8d451b1e15e433990999af61c341af907b8fb61dfc42f8722a0ef1f7414f908704621a2412b83a51b0541c636782d297972f2c6c2435f82ca0d7a5e5c32d20e235c23eed0871ada1f745e58d7104623614838c33b067241da5e5c7dd1b0a0cb46b647dd9796363c3ee8d831b161a248438231074a09740048045009a34e46c3851f09ee2e541728d7108020b3a3f6c7db10d61fb23eecd6d1796363c34490870fb92f2e6b690871afe2f2c6bd907b076a0eec6c28d8304620e5c838509788da0134345848ca12b15d42bc8d87212711b4026868b091d42462068708a11f1b3c16a507b9ada41ec1568d890d22199c13a908f0fe21e0c42686aaa11f0fac6bf50898bae163a83dd0872102361c339907b21123622845c8490d5542266bf82870d221aac42687830fe20faa83ec1810f531e1c3d4507ba10e2f2c6bd82310cfe095c83cc3971b052f2e115814f1a8a421c6bf81650e1a0ee41b187db0efe217c5e590811b0e19cc2bc8722979735fc1dc822b0e1a053c6a2816506c61f6c3bf884904ea0ab46c486670d221aaa0a7d087046201240a78d8b0d0a096414f8d6d0fbb1ba436486cf1b1a0cc46b844db90da1f720a7d08b029d000e11782870772000a0a7c4db1a720124843823104aa0a7c6b68bcb1ae241e4074814f1aad41e605b90789797421c118902f09b634e405d82d289b71b7402490870462032c8448d712116097412a907d0c9219fc3458689053e361c28f8d8309ee41ec6bf8d6d1af60ee48478bca8007136c0018362a11f1d141ed85b10ea94236137801105a54226172908921170e8c6c1508981961b7402490871afe08c412e82550c9219fc3458689053e361c6c784f71b06147c5ca83851af605b4816837b0e8a0ffc3aa85b107b9147e28f85f90a31421e17f8d82a10b1c3c1bd4253809235140228d39004a002423382310c8e198c342868904a6362c6c784f70af211ec3ff877f0faa0b4c6b8822d0d8e02c417282c507e610bc6c15081846201343458258a0fb41f46a290811afd420e2028d82a1030e0c1c88d831af6363c202907f8d121c3c1bd800b04b941f6024825d0c921a246bf8d8f070a360c6bd907b880a05b41bd5079865e34f2421c7811086190a83bcd3d1b1a030483ac6d505a541ce37087d510d6214a838c3ff06ea0ddc005864904b91bc634786aa8ddb1bb432386f0a0df21f43df41178b4e1f0c4348828822b04540088116a0db41bc83689d90a862772837c9d31866151c61a506d8aa2152c61f506b81821b3c16b50698d3e1b2438550679ada35dc18c8d70a0cb02ec17880e88997132c26185c4992f325c64c85c4a0c708dc206837b0cae0b42369c6d30e054186211905f8eca1d8c330505da076087482dc1f10045416624e849f04e5136e348826289ab136c2d684d4a0af11b42c3868709211b4e36986d10c1941562ee81dca0a717740ef46b3906a1ac6439881e8c7f1acc31f86b0a0a3185c0fe8637209f1edc826c8731069412e274853ea09306340ee459f8b4a167c3ba50478c62126c27185570a71359e6b38d73050e35e2384c6d505ad1c1e384864f0e0d41163df887d0f59410e2ef81dea08318bc0f6875f041a40fe3ba841d8f8e20f444241e183d60fda0ebc1e10b62075a20dc41d0c16106a81ec00905a540ee0d781ef043940e60f98216a06f18a42e486110c7140d60d2820aa067184c2a984f8a063184c31485530ba218d205ec0b9017a1832817c65b0c8e012412e502d82da0de2815c229047d) (ReplayFast.packedGroup 6 0x40e2843c5d10c7121c630a903d210e21c42cb8873106a18e2852c1ed0eba18bc0d2835b086a0fdc3fa88730f82082a850c49b09b142764398870a13721d4410857ea13320d481b5091904620f443b876ca0e7177c839482190d22082359c5670b9215fc3599036a10f18b43ac903d0eea420e438907f90e621fa83dc57f038e207e40f88730f5d41de10585a50ee941d62bf882110d21ee40ff5073844206a40ed50678eda18e4826d04d10e1418e0d681da8f8f20f43e35057a09e07fa3dbc8730f6d40f63ac876c9b1b07fc6c4c7bf1b0b21f43da4d77835240e26b8c1f1042d08fe01c823e9a7b189423e858a972b02ec83a4b498daa1c1242ac2330d4621523eec7430fb9219e32d864f00be09ba401c04301e11f6e05d80e8858b04ec07440f39b12219c0798d89046e01441628d8507922e545a4880305ae34f46b883371b1a1a7c13687db056d200e032814f056e09aa162cd891aee0b1418d8d7087a30f443e542c581e636246bb823706520c9c16240f381e6420a1f5c3b507d5053e34d880281e736240a740ef81de00240794d8b8bb617126c4c4611aad360e11b8d829b0f1a6c15383d29b0705b41d090849aff1f2c43687ee9af71d146b6c5db0d7a1d526a2c0c105a534e623384f708f5201e418880699031404289860c98ff127c0114bcb88ce15e423c4b95846e193c32b827300260df25a4c23700220064139865106f9219e6bb82371ada0c8c8338325064234f46c68d8501824242431c5d50b89215e0258587032d215603582708fbb1a8c2e2478b8096415a06cc78b10cd01466c180d91ae201446bb831b0fba3612429c1f703ea008a401c06504e51df63be80048fbb114c6ab40d9a0ee01446bb823120c6361406c8d6d0fba00440608d3d0656363436a869f05a2111c13947dda0c6361406c8d6d20ee01446bb8231059e0b4c36a8d8d088e0cac69e87b380ca0b4c327827284bf07d420f40d980a2036412f82b50f661b543edc6950e091ece02887b31aed1f5634286e88f670c946c647a990c221b4425449188da144424846ef88ce19cc2bc847a8a1b08c402483a304b9094628684ff0c19036606c80511aee08c412882d92102361c23387b304b2095c0128045009234e46a282dd05d635c46c58d830fba1b3c1d28d7b1b1e1bbc33985790f511ece12882d92102361c23380d900a235dc33186850d12362c6c782eb05be34e46b88d83008a1b8405d83a3072e35146bd80f10af200dc3d4c4ed0f0611ea128c2511b051e3643587da8f0f07243c687b28d831ea4432458188da124229ac06b0b89094629a8d8f00a235dc1188c7f0d820e8c6a28d7f04a201141838259210219fc6c38d890af20a648448b4884a31b041cb8d7b0746351429a8d8f01b234e401785812102361c23386730af21e0c23d84ed04a213dc6c586850d9e1bba3c1c70d0f0320143c188630e451b0606c87991b0e1b043428d8b0dc234e428f84f70b022e52370c231008a0c1c12a46c18462095c2c0c2f504a114d6118868904a2360c1d282f504ad0f4e032826e87a321b43ec42c59b1a34f4060870884a709ac13680110c9e0b5a128cd7100a235dc833831d04a2019469e42519ae201446bb823120ce0c7c137869f1b1903661e883d305b209446c7885701b109461bf83d10462094412d80491a8a002c1e98bcb04a60fcc028838b1af6360c1ba82f520f509461e9885307a60b641e88685058a01446c586891b1e1b0412886630c8a0dfc3cc8d8708ce08c401984f70dc221543c0880308f6419c2ba857904de3514009819687a70f441bf80511aee08c412b82550d0a01146c5903d0f0d0f465e5825307e60dfc11883d11afe1f546bd85351b1e0e441e94535846241fa1e9cd45009205b412e864906f50f466bf83d11af641dc5e5825307e60dfc028823107a6363c1c88d4502da41ec1ba43d3a0ee0f446bd8bcb04a60fcc1bf805104621c3c83d837687a335fc1c28d8f070635145e5907704a635c41fa8d85048e0dfc0288d77046231fc640906705460c7418f8d3d1b1a019434f827307a20f4c2c0873518fe320432b870b0ea214d42e247d390d61f4a5e5c22d1ae241dc1178d7b045a2f2c6b842c5a0ee1e1a129c37f00a235dc1188253058a0b6412b82550d0a01146c5903d85d634e2162c37f04a608c4162868504ae215e1848d82858b094c06c8d8f0f0e41dc6b886c11b1619b41bf87991b0e0b14429cd39060e360a162c0b109ee41cc162479984620134345825a8f0f03646c7837f046209540248d45072235fa360cd8b06fe08c436086c71ae241dc81e825481b3362c1bf82310d12095c12d8025008a01340248d391b0e351406c86c710a503666c5866f09ee119c370885510ae1e043c388030f3211ec0bf80d90162214e83b8d70908f214c370477f8c861e2c423425384a635ec3bf82d91afe1f561bf823107060e146a290871b1d1dfe1298d7b06fe014411890991ae2419c1518d7f1b120e0c1c28d831a8a363c024868904ba0c1c1848d391b1602c433286c7058a1f543bf88530dc213b427b90571b0d42666bf837f04620e0c1c28d831a8a363c17a908780921a2412e45818b02161c2e284d50d3b11bc03385350d3a129a831c0511aee08c419483271b1a34f436a80c120ee0b4a129c37f00a235dc11882531a8a01240b69087205e)) (q (ReplayFast.packedGroup 6 0x83e317820e8eef18b43bb47738c5a1dca3bdc62d0ef514be315852e8a5b18ac29645278c56149a295c62b0a5509061148240847708a411d47f98ffa1fe23ddc83d0f75204e4368860900321b440047cb90da1f2a3cfc85d0f3d1e5e43487968fc321a43f047a390e61e8a408c873102917ce43e85f282cf21f40b340b590fa02d23f9c87d0fe51fee3fd885090131fec40444e190621382131c83104c51e4e41887928fe3216c3f847a790b61e9a321c86b0c85126643584988efb21ac3be480d90d62162321c8410c85202e42286428be720b42f947a3905e17ca2d3c82b0b4d1e5e41485a689c3204c27047899022138224cc80b0931098e406849882cf1e8c0b340b58f2e02d2002c789000908ae1158262a30b0694105c62f0415460e2e886378c5218da2c4c5d50c4a1622842c1a9042d1de631687789ae318cc6b84375846e0dd26bbc6331aed1bbe01b86ee829f08cc0a74d45846a35121e9c23307a52e5611a8b94a0d708d48355059846e42121ffc39f07fd412e11990589acb18c48254709846a1c2212ec23104b9096e118825a891f11b424747138ae21c4a0b8c57302e1095e118825684b308c412c425584620952138c23304e109ce1198272859f08d4167426f846609ba136c23304d909ae119826a8b2315b42c8458b8ada162a2c7c56d0b1d13ae23884ea891b11b424645398c6214e2253c46f094d0b5e11a82d685a308d416842d5846a0b52169c23505a514ee318853a8a6f18c429b453d8c6214f229fc6310a7d01460288d6486f708dc1bd437d846e0df21bcc23706f10dde11b8376a05b08dc8165181835a410a10dc633043508563198214a07318cc81c42178c66085a10cc6330431448622691209b0f08cc6c350a385de428a81dc63320750876319821ca2ff12742e2517d841217bc29447878f0e20fa8bdc03b014945e62ae84d2a2ef18c424d85c4a2eb1c543aa517388820f5a8b8c39107263ce28b7d1070f8145b60ed81df030a442a85ac633216945ae26285c4a2d311340da83d89a2f15e468b509b8e3e426a896c62907ca44b28b3c1e503fd45963119044a2bb1c7c8ae516383ca430284dc5670c46426a411c82310ed45863ac86230ed942be3a290aea0cf18a4833515f835a077284dc76d02fe426a843c629210d040608081050045457631191408c7318a431c515b83ca44028acc5c109b1455e0c69112a2ab18bc0cf820aa0ef08c483b515382e6435a407c869101d454641f90450f7b1ff43de487b90fa18b443d8774a0eb18742e59074a29f1d7c31684370e7e1dd283fc73f2292447c3fad07f0fe9453630b875f229707ac21e90bba17616642cb903ea2931d7c21b90fca28f0d248a2c2611d25447e3af862d223d450e07180228afb159c2be512781a608023f3c7c310d21f9c89351198c4244628a0c17f20e944fe0bf81fea27b0e2c0ff4785800a20c43c2513b8c2e0794875c62f21d544e60cf81c6a26f05cc0ff50358c5e110c81a51358ace05cc2bf51018c5e4402411c83d10451e863fe87a0902f21f440b5071807603a20e5c23520e1070e0e58599038544ce2209126a26317c42f181fea25f16642cb83c48b1315b42c44d3d8ada34f2896c1a321c51226244804ea2571d141ee5129835218cc10f821503be076c08091289acf3da414e8d66a253060c885512784c20f123ebc85d0fad44960bd81fe8b1b15b42c6503f8c5a40fa891c18f030e008a890c633036a07cc10e511f88761dd288ec1eb21e5446e2e085bf07b1446606981fca1ff138c30643d78c5218543ac90fe87ab0f542e183d6a22f1eec41e8876a22b067c83d503fa07e082a889c1ad222317640ed510f8bf617f420f50a78c66429a85ec5fd0bea42f2886c09f20a5442e0498089004544260ef81db007a43ba3f2c7e5220f21cc3fa47e390fa1f8a413c87d104e169a882c5f12151440e441881990ba2062860c62f08864302880c43f206943fe3ba90b30c7143f61ad81e08b1b06342c650fb8722071287cc5710c1943de05e8022a1eb1d6485450f382f207fa878c0790389439e316873f21cd41de33f82569b0b07943ac843d03fe361483b50ed8c6643b2877c633089643bc02d821aa1df18cc22590bf1ae207bc01150c18eb2430481a46358b9e155431b45198ace172431a857d0a8211cc28c50ed889240e2843c617210d43ae843819f107e082c3e4c7fd0f9143a676d8ef5071e3a0a873c4410ee9439643487e6a1c7185c2e89087038e438641b87b190d21ec286fc7430e821982860c41d21511efe86087bea1bb010c0c8801901e142262b69088a1b70cdc7ef50d98ada18942c650d78ada16322c4c47d0b11435633c86e8a1a715b42c4483b907a20ea1bac16d06e941160f581fe9b1b07940cf8d8d0415127e82281c6815f127c2e240ad815a001c05750d18c5e03e410750cf8e521cbc33050cd82f641d62b39074a1970d9c20d50c98eba1db2863c367083d43162ef81daa1870f8c1e150bb8c5a42ea860c87d106541de3169076a17f18cc22590bd836a085a85dc639106621f483bc7bf10f641da85cc5df20c521c63168870a16f21dc41e87bb03fd42d60f88101042941ee2e6856720f51fae3fe87eaa16720cc858c87d10f542be0d690aaa15b1d140da90ab86ce0f62854c62d0e7e110c3ba46a58d6a1a92853c44d036a) (ReplayFast.packedGroup 6 0x208443a90c8a57f1b7c3b752bd861a41ac18b52b7a56e4afc95e8f88a57f0b6c1738dcea57b0b846ee52b79e4a4adc78c52bb85b60ba47d352b985c63f7295bc2dd1b814ad616d82e71bad4ace0b481b8a5630124957c68904b92c66956844508762c62956c43f0866110459652ab833e127c8aa46998d321a5c2e252a98c2215fa52ec5c90b9a172c52e529ba5363bd2953c5410a6d4a9643d8636a5471a14185825ca543438431c447588ea15f2411c82320794a7e387902ca53b0024169507b8c3641ea94dced107123a0a0e5c2fd03954a6607f8ca2a52f0d3c18b5295859219823f5c7eb110d1f960d1835b086e1cfc8a487e507854a4e0f58623040128b65168bbca52305e4420528f8eb207ac21d83f6838f05e40e3528d8eb210f48cb90830ee94a2e223842706ce443a92cc1a524b121ee43d8832a4eb07fc900c7bb0fed426603b81c283331edc84c41958332002c0ca507b83461c7c83d4baf8d3609ca516ca2d154e2ebc5188bc708b6117c0bd861d17822f1481b8759106a426c3db86b1173245942bf8ba70e2a49d25d7ca2d154e28c45e3862d02f618742b38bc1174240dc89681a30e7e20cc41a88371696210441386b10f6215fc2be81c50e2a12bc9008baea513465c84e87c0a50f0024053525ba4b61ed2942c17925070f8c420528181a6033423b927f9012001293ec04501d1210e06080228f13210c3c447b381821eca8eac44b084e475293dc75921351f5636787d4a4f3111485d5277a0ae421a93ac74524aa0d9c3aa83d5075e0eb4024867f05460962939d04f210d49c60f2910120de20cc843526fa3c214b283dc3e320f5071e1f181c6a4db475c419526b8fc61eb2934c4710c19499e07f8208a4cb066c1ec50d1888a4342931c6110c6d498683788330c69497e3df9036a2e71cfc8b9525d8e3e432292dd06f240d439e3ac90e6a4b310fc86852578db2031c16952558b6216bc22390aaa4a710e410647e98fd243943e38881220949460f6843d0ebe42ea927c04504b9481607d92050a5513ee2f784faa49b03ec104520180de07049009132a3fb07b421c9154977707b48fe4a2da49a28b42e88bbaa49b17342e48a2ea49720243e852498d061232923c1f102160852922c1e52069490e0f2820aa483129c2e2519d834a467291fc05b022548f60d290f524771cfc3cb88808ff30fdc3fc8878a473459c91bd04f0c7148d605b80e8a46706b40ef5231893614da917d0b510b548b641a91a38f6e42748d1522b8a7e051429b5229907618ea913c5c303b54896304851aa44703ec10652218c2217242a784752359487e0838022a36346c42bf521d891e1a0c28d485d892a2172423c643108d1b1636285f2a4371efc31b5219813a075a90bc09d03bd48561b98712a4271cfc8d252118d761982907c5df03b948363458580a417170c0ef4839903220e2904c1a903bd481e21a81ed230948162f78208a407126c2b0520188e615f28ffc05f056513e606984f8a3fb10f48aa51fb8e2240b28fcc8230ed147de82882b6a3eb02dc076481f903e15fa8f9c80f097947c630d817d0e3e15fa8f7c6070a3947b62ea872d0902434a8f5c0f9041147a635e86bb091946760f6919ca3cf016c053485d81f621728f2c0a723c7004c0c851e190321f12057c063015d477e3ac91c0a26b1c5489a51dd808200ec28f44f98c421edc40881fd0bde13e28edc04301d147663a3836b0e2517b62f68772a3af41bc8589105a20a40d28eac1f306ce448420f841b0eca35128e9c1f30439474601e80a6a39f11043ba51cd803206428e0c443238242a28a9c71522a5472e24d8538a393068c1f181c8a38f139c28b51c58d021ba28e1c4e50c1921a60db8868a38322148dfc7c7041d46f6222913aa377067c0f28208a37341bc4198638a36f185c31c81e5106641bc10451b58ee616940e251b3a16618e28d8c6b1106a18e28d7c52d22061dda8d6c57d0d6246ae41a8636a35305ac10a51a7835e008a8d2c7590ee9468e898876ca34301bc0e2519f89c614da8cec75f086a40fa1e8c3d10699466e2f785288f0b1e1440551998cfa12328cbc6232191207e40f81c4a0f3099483c5195817603c28c9c04d0d1609728c8d06f106618f28c7c4df0a4d46363db882aa317185c8c1518986ce0f52879c6bd21e613628c3d0d321ae063c246517d8eaa11cc35384baa2db138c29c51418dba146a899c5db0d7a135c879c5bf0ea943be35e84d4a1c71d143aa50cd8936134284fc17321b14176055803d0082163a828c03d0082162a820c1b700c301842e24d8d890a434a6c2c28b1dc134e61498ebc90fb1c54439c1730b1d21b6024858e90d71c5436e876890d306c401148618bae1d3c26690d28a3318a428c485d8c5645f242dc5d922d9216630e914090a306d487748458c463612420c62921c518be3178d8c907b18748664783870a1e0a418c63320b920be3149050905b1cfc89946b38c221aca415c62321e520a621e90408c6b18a431a423f8cee08fa129c23504a51ece11a87b2902b19bc69c435f845e0d7a3fec235213d0836317820c8c7b18a431e4363845e0d8a1b0c22f06c10d96117836488ef119c23b447988ce11e223dc46708f508f6114823c8a5318ac294457f8ace15fa2bdc5670af518ee314863a8eeb18b43ba42118c5e0842104c62f0411))) (q (q (ReplayFast.packedGroup 6 0x33fa644c33b067e33ac6c38ca8860b0cd464883051a01133611482d9047e08ec11e802b006a19ac33a8671193a32141828c9b18ce32242668ca0990b321465c8d331a5613362c384cc96ff18c43838b7e993b34c41828c9c96ff18c43198c9f1a060ccc6598b79827604524d3c2f5134e335c318863316fe0d4c5bc4b7f99ae33645bf8c8d8c621c1a5bfc31f19cd2de608a8ca51982118418e8cd896bf1b8c33049a785ea32341788cd9134e4d5465289a10656339a4d0c6311341269e17886310c66269c6528115027233024d3ccd5064633624d0c6d526c521ee31886d50d2a1c2a17ac87b05ee0bd464a499f83ca185c0fe487b885a3254183830110f6341a4cec139022921ee9ad936910f62d7c1218b791a320c1c30186011342267c072898103ca185c4d3875924a242ec4ce84310841267e3188b7f133e15843188633022a32c24d0c631134204e46564b7f82a204e4658854516e92de63188b8113520544072813916fe2de268cc6310c662bcc4c6815101ca04e45788b7f8a8a32c25afc243171121ee9b49361060e090c9b2887b16fe2e240f6843d041a41bc419863110522d7c5be4b7f83da18c42de85ab171a2e042a68b7f16ce4124419883f20de1e841068209025e0fd40cf806f1a32289c1ce81dca0932e345ae8b870c7a17445138b858e624cba5bfcb8d0c622e042a681ed0b7a16ac21a92070f8a41bc3cf8833025e01bc5ae8b8716fe17448248a2696ff2e34318919117012d762e4926290f70c1c12186310c0618042fa85ab10f62e345c08b710a9a108c2108367073a0e7c2188b6721ae06949b38b8690f70c1c12186030c0221ec5b5842306ce2d840d291df171521ee1838243063618c4301860110f6169439f820f20de20cc5af8b6916ba0d9c2114b5f8b2e153431e487b8c622d7c5b4854d16de18543ac887b0c752d7e31886030c0217d42d5842306ce0e741cf90d716be2dfc5b28b850a9a06949b3c5c924c61efc1074b5f8eb20f5c2cc85c923822d7a9b2d361060e090c30186010c6617d42d58afd15ee4d9c576842308420d9c1ce839f08622bac86b9364a6cf18cc1218afd0ebe2bdc3188af30a9a29ec30b863b10660c6c18f9366a6d30c749b05367a1621dda549d14d15254d9657a8afb0e7e17241eb53638d3e1c2a9b0c30719f14d7e1918ceaa6bb016c088499f8c6226944d08545133d4d6e1218c8b05ee0c046638ccb063e334c665831d0632328c66193598d3e0f4a9abc03104754d56318863301823fb603281189a3f3fb468f8d05051e336a813d03b08b608527fcc38d1e9d3fb67f68d13052633627f6c28b053233927decd0b19ea0cd468a43c187823fb47c883351ff13ed621d844516050f061e09027063e3ed21e0c31b06523ef21dfc3c10b4a0efa9a9c28f052a35ca9a8c1cf25654d3e018902aa69b425c2468041056d13262649096a6970f8c3f2534982f20f9c420519181f615348c8820ca68f1bfc3bb5345892a152429453438e1e0de2981c03b026e4c0a99fd33f1866152461f5341871a0e0c7904ffd9ffa0e341c18f349ffb3d0c1c38ffca67f15142a78c34a67b1b2437344cd899a19f4020848ea65f177c0c690d9265e163a0b5c5cf0a9218da05fc16b017e008a97dc5cf25f54cee2e7863ca67306d4225822304354cde4418885103220ec29385950c6d4cd66ee8f2505da3f72999c2d105ae02ec18b53318d761d52997c745035a1d540ee932d808219f4266848ca6570bdc02280f0a6530b5c18653279f2a40041968f70a64b0ecc0b6837c9ebb4c947ae8dcf05c637027aec2e51eb94c966fc8f4b05c23e9a991c0090032064a990c0070026064a98fc01d001e03c298ecfd71e8e0ba480e531b8f4220fa98cc221042d4c5e34482569ebb0bb478c4f3184c210cc15d8f5c9bcf0b6c16f82dd1e623ff49518de6a62b02f48ed5313a09e08028d5c7b72355415e82b86389eb3371c7ac82eb1e5d4c4636a82d0a61f02640478022a61b49cc88e4fff84c23a5a7c2c2ab04a93cde00c81969cd302f497480e89ccb434c0cb4e459cca39a479b83911c8939a61c7838d1cd139967ff8e6507263cc278acf151b7a0b6c6ec4f1585c20b747904dcb9b963e141738f14a617010c0cb42058c42035c10141fb83f61794102530992f2154c53153078096008a982c52b0bc218da981c0b701d54c0605d80eaa5ff213c35652fd809201342c5526da4da18e297dc6150c6d4bde86992f721ad4be686b90d302da4bde0258190a5eb17ec2fe8420a5e71f7413952f189d2008a69ec5d51a794bbe75f831907f14bb618e832b1d6d4bae1918ea2a5d3010c023858a82034b5c08051fb884247ec20d41018202416e96b821b043206cc82d52e7812a022c01152a3808a4a8a972c0b702252abe2e88638895712ac557525f834a0794221925f04154b8e0f98218a5c316c42e084d6a30b497c8c252df8946041c29c52dd85d23c6a96dced11c6e0e1c74152d98e7e0f5a96bc1ef035e085a96ac71f0d6546c630891b0a5a7492c23b52d1835e43b2967c19f25214a060679280a59b1e4c42752cb83464a42964c71106f1469e0d991a6893f05ec2e681e5093d4b1e1228022a58b07948aa507b82fa41ea937c0ff24de084288ac61b2229127e0d2849f23094246848857ea58737941708f90a583173430d871f23e2) (ReplayFast.packedGroup 6 0x48e0f285ba80ff18ec3df820c806b178c2f890ea805708f465981cb16961bc4318863300561f4405b8fed056100ae01586f1047a00d45ca8ccb19460cac66940358de232a4015c45b1966072c3788463006a010c63b8b01047a0dfc3198d0b18fa3384015823b0f9e1f2c3c987d9069a48d41138caf0376048c03f434d82360d3201ac6f108c608f465981cb16960ecc01a81490e9e0ada01ac3b307561c3c47c86f108c608f465981cb06fe180c30085bd0c6616ac11381bb03ba01bc01d80e9003202ec210837d076a2c0468e8ce107d235fc01a48f98de2118c11e8cb303962d2c6508c77056e323433c86e90d9e23e263bc1d318ed32861d986810de2072c11e86e90d9e1b2447ccb011a1634a418f8cfa83971bc465288f90176072c6504ca59a0e329467c4cb38de231ca146cc9105191246023868309212ea632c82d29747001c0048118960308f43198ba316162c0463d8fb4974708f42228439087e2ea463d8ba2960318cc5858441160132565c08c94995702ec0e54ca99996328c18e8cc6852b017c052428d851a0a52653c23505aa19640114ca585b6337a650cd251a0e0ba466f4c9d993a330264fc0bb059d327666582db198d326e8678754992f19fc649c04504b1133e26780aa99231a6c13643658e1a0d9247ccc9511f2337a647c01105a523e61738d0691ef23e447b910a991307b48aa4c878cfe0abc641c03f04b12e0666f82ed1a490a365c08c83051a33925c0c28f170131de3198149044d127e1f2849e852b336463b82951a25321634d827098df31bc6828cd904f233b2637cc6f19aa0a2c6774c6f84fe09dc66d423d885a08f25c0c29b18dd2df634f826c8de31184667423d8de208f46838b7d1702346a4d0c06504d51bc637886310c660d4c08a846119451bc63788d21134218c419f870708c2334a4d0c6f113423214193831d19f53216685833319e9268637880f5099a26846428cf3064e33b2642c3390646342a63dc6030c02431a636c03d01511bc6378845b19991bc611e86f105320a5c13f845b04ea31b46614c798d3619d2636cc6d163a3342378c4590de131ce68f8c7b18f2341413c829118e531ee68f827519b2336c13f829719aa2c746374c7984ea09dc145828d19de2c7463c4c7384ea347c6768b1d18ed31c602f826e98cf017c1354b8184fe33c25bec2751a0e346c14b829918f6348c58ec05f05eb1a6c137423d847a0bd422d86310e0e334c384c63117221bfc5be42f5847a10b417a80cb04860d3c1868c8d0e122c7422d8ca2963b1bc41958b1c96f3014c0404709a6aa03044ce82b0847b10b417a80cb047a090c1a7830d08c6323426683618182319a11ec42d0c02180c11e841f06ce0d84690407f80a601fa1b0c63306c218cc3844a9386c21c2657e843f16cd0d86222844115d50c6e20e877a847b08f45c086310c660d84657870906362bcc57e898d0dfe0d4c6948d0b13422de2384c0ff15250d863188633022a03041a9870906c234a25c0cb81088a10e45b84b818c662bf421d8aec863718c431980fd01f22bca11ec6310c6608f41a981150e0e0c6c5c08ca9067e340a5c0c335066632ca18dc6330c62045467d8caf066e34a211ec42d05ea032c1898b81063608f467d431b8c620c6c190832919d641a46814b818c62342c67a832d1f7a41a46764b7b8e7e46725b4c5f50b560e741cf90d6952718c43198b7b15e62da45498b8098cf18c43199355056204fc9ae4c0b8c66046c11344cd98160d861b0832909990d861b08d0a981732cc69483271a292dfe30a925096f30c8c67949a7822a328a33ac26f002e19822ddc759217516e6311875d22950d861958325195e4d54679430587ea0edc1b0423d863e18c4694831920d233ca01ac229047e08ec11e80350cd619d42dd42f5885a0c142dc82f50c6218cc4d3811b024604543838cb2934f0b6418282f506fe269c01583d1047521ee02b822a85fb12e435642f58b720c141a182f50c6218cc17e830f061a21ec05b87d1023231cc032831918e121ee318887b20d22de46548319194d2de618e935e90f7340c18e8cb28fa318c431987d085fb16e4182887b05fa327c63386310c6641a46478323190e03043fd487b8b720c141a182f5062e02ec43d4b1d88b6334a4cec6310c661fea43dc6310c66349c63d89a119e20c8c65687fb80b604622dcc3050b7221ec3fd45bb8ce216ea43dc325065632b43188633022a04e49aa8cc28ff70c142dc86310c660c7c192832b19d632a403280b7023116ee6428d308b730c141a182f5061a0c941958c8f26aa321a182c5b90b7616f42d583051a0e1fec1788459192d1fee68383050c6218cc22c8c9919f63234694833716f232ba3e8c13702291bc622d8cca860b0bd4301860108620c14210841f06ce1bc464987d11a0a0eec6769355134232ac19f8d148fa318c431987d115d62c7459286ff1a2a21ec4d082b28fa318c43198445181603fc655899d19951bc617982f10de21f44222929716cd1f463788633252e2baa378c633088210fc3e8430585ea0c1437882f305e21fec5bf929716e12dfe22287fb0c664a5c57647fb887610e431987d1a52e2bf2378c305192602ec3848d15099b0cec6769355067e32aa182c631060a33d419a87071a290c164d3837f16fe13343e887fb060a0cd43388c890de2)) (q (ReplayFast.packedGroup 6 0x30de61b854918954db60d28210a6d7196c37453698f3214729b3c6dd134e0b941758f86a44f186c913536584723ce28ecc55d08fa145a395c72b23b143ae30a90ea9a0b18546824cf583ea33d290ed21d0a2d4d8e04e835103be4d8615b82b103562eba9afc0990312075a42fc64310bd4d7631080d704014d6e0448cf902b92c060f68b008fbf05943ef53558c96008a242c4850b214d4e27185590a3541f636f8ba08fbf41f43ef49af83da26ba9a8c0d104014146032810e89074ba4075404f8906414497492fd009d07660b9806f03b14cce0728160a3e747cc41b532f816e0582995c6150c714c9688b8200a3ff47fc26b45818936156c2c05319835a4bfe0519054a5e3187c95f52b98db213aa958c5a1231d31fe2378c7ea52f41bc8fe52639fda0c5a91cc1732341489e0be8c98a323090c1a891909b2f187c6cb47f98ff24322911c7dd04e14056322901498ef197432c847118ed053e158814f056d487e329826e9757194c237865908e22eaa908c0b7143d480e21f8c14943f016c087497587ba0f543a3837a80f7287c03d8974a3ff013490647e98092096a1e1c7e908860f0a8fcc359084508be116822f07f947c60248fd8a3bf090c1d951cba64a0eb28e0c16d06f546b6135826d00d21f728cec26f00d20f628ccc0c705ad464604582650561459e1188235061945568a5843d086a30528a5cc2b08862fda89cc4591db9449e206830ea23b07b43ae83fca20b0d641fd50c784864a5a859c4c72331426e121876b2123103418650698d061b3437350498d0a096a813c6cf0dcd405632786e6a0071b3c16b4ff98b5e16c41ec452981f614a27f8cff11dc5324e344830119253fc671f81c11ab534761598d1d056d3fbe3ae8759185d399e1c08e66879b0f341e585c49fdb192432b86e69fc3137c2a286ff266e1de27ecc68504b93ef6081921e9f6f0b1c2104fb58dba0c4a7c6c68904b53e16222843918553dfe38a8359075d39be318849b10c5098e13192fe9c9b21bc85890f49a6334c415b4de5a09a43226cbc75d257d35fe12683169a671f441218d31a3fe029a695c64504e534a649689310045135626b920309a9349e3ac92a49a4b126c2d54d238076118c1ee814b054a017c0544d218a7614fc24d85649a3b017c1394d1b84620eaa68cc54f13a5341e15d83f89a0b44e48708aae9a0717c41064d0182e61c541d94cffa03a3e9c1fa900285ab0b54323825c99f711bc2b785c499f3036c070802299eb0db46774cf39bca15e46cb4cf199e20bac16e8fb699e33fbc1728f8c99df069c0b845a98b5216dc0ed48cb8b5e489a464c23704660f6a462cfd91fc215e4730458189b2134c33e85809187016c01d80a887ef21fc88383f6810f23244658022810b2314461802280030214000808699db06b490b4ceb87660eac387837c91d723ac47680228c33156c8e544758c3211d233ac2330ce931e61198c7899cb185c9364ce18c42449a0e3c1a3038d337e0d291c099b70a4c9a94cd7835e409a66ac3911ff115ae16d92b889c3185c8b341678ad6059a24cc46b09c111a6234849884c711a4131454b8d0e152a668c1a92631017602e9350999702ec9954cc7807e3e12661c0c1059d08fe2e691f0845308a411f48158066205265cc5c90c2246b2656c1a9195932ce1d492b0995f0d641fd82b906260e5c1884ca382fe328a580c3f70fee441c3e3887f1601128e29e853b09464bc23b8c367049609243b84cad844243b2431c56d10c5149e2a484950a4d32a68ae85f12135329610f81a903be42d48854ca38c22172491c4ca1813a1afa64cc71f212126b62ae89ac98fb40547f8827f1efd31de3b3860c9817073c2e2493d8ebe1d6449e4bad9c8a39bc1c08e4c97571c1429f4b9585560962583c0f500de055a582c46d08de177426b4b03a5c2414a580c1ed155310f43ba8aa38b4a082a550c4130c192a7e54e8f9f05d23e1a54ec2db05c63f4253ed333061d26be21e9222935b11b4237809f0bba134a4d3cddb1be60b7c6e648f9855a325a1a6c1eb069921762eb858a907b177c2b7846f0e8a06b42e24829a316413c88e47d184860d3c15b477187aa0994133885320be107a3b5c42b04860eb22d5c10309d214e22c3c61b23f215fa2a5c587091d0f46003819086c31adc908434d8b9a20f20e5c76b0bc61dc208fd0872166453a015c23d0c6218cc0e583d10b5600ac5858b07160a29f430b854d0c7620cc858811f0ebe2c049a3411f83961bc42d58463047a18cc01583d10c622c146598b4b0c061804581842106c203f4656402b8de216ac1e8811b005608f40e587d103ca152c1a688290c2e18ec419906f1602342c64c811f041920a62d583d1023608f40e586310c6620a45dc454b8de216ac231854b047a32cc0e587d9169520a6580811501f632ba3e8c6f10b56118c2a5823d1966072c5a587d115421f6605186bd056d1f461e88631039608f42d58aa301f62a942a68aa9267620cc83788172162217488285a5153a20a463d8a9e8b570f4401586f108b6046c31886331916332c08f89a68a97302c1e8c02b039632cc378854b16020dfc6858ce107a232622a5c45b0056072c65986f106fe322c6608ccb07a30f449ab43e983ca42ea1a6c631069a0fa45dc854b17590fa62a6855517550d3631889b1135e15244d6423b8c2e) (ReplayFast.packedGroup 6 0x8a4d1ce371dea0e4476d407b80f6268c03e807713a101ee03d8a5aa89319f424744b389e612cc23b47818af21e045e5544782a603ba06cc0d90e454baea238ecb25d63842a23d44706560cf474954479c160c9470354459b221b046d440b981d202e410a54438022002405440a580220024052544182ca0602a1fc70d06c550f63358240a84f0ee4a13543b81fe06941075439a402080a8e3c1a903be3294392c14303de0852350c36723120f6435083d2809f027c2ee862508fa34f42ae804f09a6061463f80dd238d0f0e39f83c2860f0c1c64b46c182ca15e438681810d821c923d3c1810f4e11eaa1bc0590105135ea1b84d50ac9127624e84d687430e8481654378bb61592a1ac0130032044aa19c4b913a550c6004943095a31844309861715a150c606090d090b31c7c42c542f846208cc158542d8c42188c622499f8c2e267c3db88350c750a3614691ac80ff079403f542b844a027c0eb54298aa603549f0c81b263604c269ccd3927c1509e3e9878d10f619041b15425a09e4592a11c87710762d72a10c5df283f077c0ed805b007a02fa9aac23126aa096aa0ec03f283719fc12d5419a432027428682b0a82f15cc2b6819686ef1c3c1bb5415835242d410a815f03de442a8d5c61f01a646ac949541387521fa217ec6650d220bf2a08d2bd0092412412d83130c8e4cd606082d69b0b4cd46c250078b32168c25f41bf8ba6168c0df84be8b1b17642c64771888e1dc27a7d0071e9e0e04809540f85763e5261ac54d18693dbe1f0826106b63dbaa06c817216214b2a05d037209a465a958d0b1102e1bfc9588772a8131b3c3658420a80f217439a4f419e463d041418f08a7c339f474082991d11391e723838b1e894cd69f0933505ce37e29f0c2ed05d237726c2cf4b27c24cd269ccd39051e361269ccd391d8d3a167478e2b0af23a12a02c7dd24814fb60bc862ea74306a41109052a19b155c866481b8c26154c31d47978ada15c439a45eb8aaa4e82296c52d0a5616842f645e98bd21dd444088850f2e1f1c2f582108bd317c42f4811704211f162a687c510664fb440d5103841e08342d185a50bde17c429791030ef5500e013866509ee500625b8476a7ff3af49fec45d1db521660f58858a25344a40f78ca4a55705ec95553fb844a33b29fcc1df08c6017c152826ea76b185c31c519d87aa19443a3919ca76705ec31753058cf21d52902c1ad0e8a23223e2c81720de48122cac7c5260a20642ca852c903718ec31e85e11035466e30a863a8a5315348cd88330a51363639685d71b194aa62e492a8a42b07d49da51998b924eca834c747242913fe27f906888eb172c23a48c3826e230a66bc1ef19ad1b6636c91988a33184428c477184621dc2734c56d1cd123de04e88f6a47b18b491e481f8b9a207a61ac55518694df69be8516a7ef185431a4de58c2a379499553f58aaa30f29f9c06f0d7a135a9f8c39f0e1e1cd29e6c8330b3f11142cf4aa983da42c4837875f1551478621083dd1a071a7c5a445e5834a4f322cfd06f1a06167a294c0fb0a9a4f9c31e85e50bc2165410691e10a514fbe06090509037166440d4d0381f2340a9f6c5e50c75206e07d881b0a554fae8eb93dea7d315348cd533b8aaa4cea9f3c54d0c76466c41953e58d6a127426853e38a9a3152551d06f21621ddc3bc85f11545434618990490619167e858906f088a167c86853e185d6370264cc6150b9232629efc8330c752dce1b082b69347268c03c8b72a7bb19fc9edc04904b94f6687081c4a7af1b3c37453d58d021cd2242d2af090a09729e9c7630eca0d8482f87430ea943ee3ac876e839343ec0e453cf888a4f3a9e8c0ff18114f3e3ac9347237e22142cc883b265546fe9a3888501fe46fa9e3c3e510590d461b08351056d40fe03b93c6806b17440cf84430e7e49b401a85e5207d4f3639f903ea797175c86c4d058ba23412914d22911094f2692c8c18a78f0f940e453c58eb24f0e2229346a337205c83780fb041e08342d1919aa783067c10752b18a8a4ac229ec5bf0a7934962ad8d24a77f090c1d553bda372494a9ddc4e7019149a62b79268a773147428f84e30ac54ede30a903ca76b0dc46774d1b846e346a82ac09120a9201607a815a8f4f1e9c40253b38c2215ea9d8c5730ae20df29d7c54d181143fe31890fea75b121c2c553aba4b22ff29d4c6ad08ee4e9e400884aa40b03ec90285a30a5945060659140a4a707b492953a589c64e8e2ab9230a74301e409950f98cc2417c87c53058f8a41bc40c88332609494e07c9252a3e715248f9816aa72b4e5443f52378c2e48dc4cf50f78b6e06ac87b520b8942171220ec41d04213f863098fe08b5f16bc905539f82f615fa9cec17309c14e6e21c913aa733003400f8190a72f02841a89332a72b441c1fc539385c63ab22a5c04b0a954e461768ec8a71f1a2c2474cf5830633d29c6c7370b89013e2ee818b009d0f7e11b823307bd287607f8a1ca71708dc11a841aa6671574999538982e645929c3d2df10a54e16222820ca707032c10153818d061a0486947e7834a10fc3f39100a6ff010c0c9481b90361f24104537d8d061ba29bdc24306a20c5a9bbc62326ed4de68d68ffea6ef1b7c9ae9375a22e1dba8b6c55922d94dce38a858ea6e310d4875536fa4e64a4a625c64f0dd1308e60e85491845)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4c8c54125800a2c840908125181a49e4524819f0e2a16245ff85d3025e07140dfc17322a104be4e2800516422af40f292791492067c3d6906f23d5049655e92791492067c0bd85cd038a1ec441b918b1821048655e80051642079493c8a49033e1c544e28125025e30340bd85cd038a1eb43d7906f0f6e08240908074825f271438a812e824b2af40f292791492067c094812504121f043db8075181a04be0388c1080eb18740bd81fc800b1c544e29279149201d42a0800500de01e403b8bff16c6176c879400580ea001460689c5182e49e452485cd157a05ec6088c190eb2150493c8a490aaa154c9d7932b17fe300c2718833106e48c485887b10de646d203acc11000a303426380f5138a2af493c8a4916ba20fc3d088370f6220cc858817b197211cc2e6861d0e2a305c60c875900ea071409985a5254a0ca43b94075a4f252045244005898e03d438a89c518220014038c5550aa65232002d279149217442ba8715157a24bc495918b106a20dc41f880f0f621e840028c0301a6523c098812f17f20d241a3807500f201c45b18ba1085206fc0b9817923be2f420dfc8110f6e185c27d84f9223219b423c81e703d249fa002c5750e2a2af493c8a49125e24ac276858922a22ffc0b98079025e070c0e280cf019a168c0ce81a1037e001425e8667101211ea8a8c71527953e0e3058214898f271460884c71f0630348a88bf9157a49e4524817b197211cc30b85d10c6e20dc3d887150892474c0cd81c5290301bc03c807729022ffa8a8cabd24f229240bd86170ba2454431b44c7982227147c18abd24f2292430b85d10c6e20d43db8715098e2fe4a478c03279605cc8b28c16a91f2af493c8a490ba246ac60b44c7983211248e981f3098d5236601858917fd4e862fc860721ae10840639122a063448c86b44c78b8617040cd85b10ada1c5449689310eaa4e84a478695291a14e4263862521fe363482f44c7a4f229242b29031098e163aa46d279291a29229d0cc11138a3e0c55e92791492185c2e8863710664e84604548fa4f2292429f948d8bf2138c81890d6a917445c8b054898f6a1edc85888350eea165c31c452d81ea042460486ff0a593e0e7c1855517fd521e3798776a7431bfc07e940ca71b177c89452798f3a3042694d32520791e763ce92791a514e1604c81dca6eb03e49c251b98e6216327c1c553275e411c6014d299a522c8441a87c1157a185c60c86390b3211149214d29906a24b449881a9044208540f781f11a522714652c5df194934a655e8617125a24c431a8bff0bba43140ef91f3007a008a3cecabd0c2e46e460c80f51f0627142ef92790f821e7441a887f0c6a2ffc9c28b210c6606a41108cad274247cc8628bf900de028c01e875f08762d8c1a481330aa64ebc601810b274a126c69486f30ae64e343bd5279957a185c8dc8c190f6e305c3ac937517f232b493c8b20a6eb306455e9165229a05cc8398b20a3732af40f281eb164232b45fc5019807e075a7f9c6dd26e93e0e8dc822501ea306449689310bbe521c59081a90212471c0ed81df18121c1c8d4809d18ce1bfc7c18b631fe609fc80c5487957a185c31d8abd03ca3064419906f270946e607a8abd0c2e3064a438bff0b9e152460481091642079422291b90419521e11280f5157a027c88681d72742066c0b98b2103ca08243e087b709c152163af911f087621fc8838d06a9071a6435f47258352087c85a8725221545068a0876ea85303d4a145481a2662d8aa3fc1ed21d540c66088c03138a40c441b87b10ba205cc0e2806f00f201dc5ff8b630bb635b435e878b09a951f622c8f88a8f710ec37f875f0ef513662ed84d8a8f351e421c843b15f951e6576844516e1504e344941308364bd41cf870f0f32501aa3bc689282513162e284c503bd51d611b823307a951ce5478a9b088a110453d90a7151950063349400905f189423e851487db0e141f644fb81a613ec41754718146414a0c1c1a703064312a37c367088e462420d83ad28db428c231546ba102434aa34c11d038940261c09008a57706b41ee81df03b6017c63650f796262ca41ad8b2080c306ac03050ada15a39f2789c2e51e25312e3228c4aa15b3a9c1708da69e97069c87b444d889a42b234bc6970d32132c2eb848e9b171afc3a28d8a8ad73d2c95d856b1f113d2e7928f4b05be3c62a33c109267112660fe9119019a1262a1cc0d1287146a60d481df194a05048d4546583e20852148c291050a3c2a809d0131cd545c68b88385071e3cca8b8cf3907123fea809d1712025518e1569076813705b4816844706f50246048809b227f008c4298fb68fdb187489f43ed87da1fb4a1f54618052199c25b857908f2517e9d386ae85ff0bfc663534f8ce20bb49a7545d902e42c48c785a10ee5516e3a283d8a8b317441eb5457835a0f62a2ad0b9230200f40cb54538c8a1a6c39a8754a4df1254937516f887247f48b78d06a8a3508410d527788be38d27e5c17924ed0fde1ad83f7229d341e0f58d0690bf1d7468341e18eba078240cc45508ba3f2a2cdc85f0e4514be3d188190b3614ba1d8d19702e60d6438a83b0a387470c330544f86260e8c18850ab8e8a42aaa26c06b04dd512e15c83108ff31d743fc5305a81a20ca8f9c1ab0122414a52dd1c5260a1ba24e8c5cf092a47ca06fc0df01ce) (ReplayFast.packedGroup 6 0x274415586890d163ae47578ba1125a36941cb83a315792e860a58ba097f30ee41f64bd1802203a25d0d44301d12e56276847696c71b7417182e91d4e11745904a4989da03ba1b2c16506c90b1605b82c4925f020c0008053023648d470440d59d020b8c75540b185b24c5c6598689255e493c13a8025009a00fc06a86fd1492518c14f8b631d6a38fc77d892f1e023fc4750822d0162119c348805701061e3c3e9877d10f605941da83ff1dad2d8e1728e2f1d5e3acc7558e91096e500c0e0805710121e5404140d584ea0b646c886c31b6a36bc69b9463053e19bc6d98da31b5612dc348805703820352496c92d1b592c869c98ef0957b38bc7548eab0af21e0c40a4a499ab60b946a549d1807e2e524e2cead05c23a0a06ac6af259a020a013c2d90a1a0e8c331868505b2518c013804904aa09d414f893105ca3c0477d892f1d421a4402b86af1096213c400879308ee035404049319d6a3acc7578e91280612dc348945e925f3c0425b8efa925b3bc41728eac925724ac6d282db1b4124ae17382dd1cf51ebe38e82d90dd91eb69d3863e8e3b0b6437e80ef0d851c661d292ae8dfb1bf417582e51d4d1bf675a82dd1d911b0e6d38db505be3692333c09d20851886840858e8bdb445c8b245a38c2e07ac06893130c7514b692582288a4f3a4c73e827b1a99146e76084fb88ba3ba227cd1a70b8913d61aa809d02ad134e37f91ae89a34c145ae44bb8e7e05aa190c623257d05ae0b586ff1066205c85885ed0a4d079e0bd857c82530c847ba40738bb6134a019c43b1a0d0016002927914922af4497892b182e188c0398c0d02f6173460881290e361c5c9958833106a20dc40b87b70d6242743d8913103fe07ec2be876f0bde079c0f480cb006611cc36e84f71806147c2ac855d18122ffc29393450d8612ec37e87848977014c0d081c4825301cc6068abd24f229240bd85cd23623042039cc17182204a4039449b86a6070e1118462825318946018129183104be9ae85f125e104a693c8a49157a174499588330bfa17e43ac8129237a2c82094d0b1000a088c9588c090212085410c85c10862521c29f4073a4f2292455e8c11182e17449958835213a1edc2eb807317f245948a9919680e7175c93c8a49157a304460b85d1265620d43db8073164207944158bd10e624e7486b40738bae49e45248abd1822305c2e8932b106a42743db88332162205c0398c030ada188c002892d126218cc0f98449025218343ab8c19025e2f440bc81fb0eda1dbc38a84f521ae434c296804b20760642097c5d70e62435c0c78223020104a622481f30bae001449689310c0e04a439890d70386004406393a107321092094c60703e649e45248abd0ba24cac41a909d0f6e300c311800517a205e40fd913101ae1db45d0871525f2435c869804b032200640b4812925720424224821c825310a42114073a4f2292460885d1157a305c311892f125604a426e84e3181204bc5e88179093620cc41a8837102e1edc84e880f105607ec89881e703d2175c3b6876f0e2a1c7438c858921a62ffc2398549092a149c4e884bb0d8601cc013868f0f09126e93c8a49210e2af2243d27309c104be09484e309ce182493c8a491822174455e8487025e2c82243d27914922af46088c170ba24cac41a87b7000a24b4498812502e6070c8b2844917f1070e0c79123234e041410e412f833e4f448db4129a4f2292455e8c11182e174499588350f6e04a40e1812f2261070e094812f157a305c3119279149230442e8932b106a42743b687150b122ffc3b786dd0f6e20cc40b8005125a24c48b281fb03fe13845fc80cb0bde2c8428e851b090e1564604934501ea1124111905a8253305c93c8a49157a2f446088005025215042ac855d231630245ff8833106a205c3db882b0bde149c37f8c18825349e45248abd17a205e460885d10c464cac41a87b7213a07ec898914080e318749cf400582522f44608811d000a2af493c8a49138a185c2e89087106a1ac49cf8c0d0e6201c2094c11d157a49e452489c502f213ec0fd80d30252300c0e187b1106e13e20e1d27914922af40bc811d0a8200144e281c307ce2d8c60885d10aaa4ebc8d88bff093630342ed86bd08fa134227dd27914922af43db883509f3421c60844bd8be2080208ec005157a49e45248c110c2e462c41a87b7213a04745e8817922621db460b411d800a49e45248abd1822185c2e8918b106a1ac49cf8c0d023a300c27c812f097913e6002927914922af460886170ba2462c41a86b1273e1cc460644bd800a49e45248abd1822185c2e8918b106a1ac49cf8c0d023a300c31288370f62203c4e2858917fe01e40e285a3097a11cc263c5d721a5033e06780cd0efa1ffc23d412f82e6049639893ca823b49e45248abd1822462c41a89c501a61edc0fd811d000a49e45248abd1822185c2e8918b106a1ac49cf8c0d02f21cc45e8411d938a2af406984ed1822001493c8a49023a2ffc2b280791c02363c01d80a702430044075411d800a49e45248abd0c2e17448c588350d624e7c60685d5138a034c40887b7023a17bc81984730b1e05cc0fd411d99c22af2002cabd24f229244e280051642067c0f28121024a304430b918b106620d483787b7041204741004125938a2af40928c0301a6188409080051642079493c8a491822)) (q (ReplayFast.packedGroup 6 0x19240b6902d032e06442ec923280a72d8c00182df05ca0c1402a80ed0d220d7402980b30c8209d4337822d05b2368406a813108ee12cc27694471d0d04c623387ff10121df43ca8163010606ec0e08e2b008606441bf83a7004e3a3a076c68f0d2209d433780ed06ba04c46d08e051cf23a3409d806525ca14c474387ad096504c634882d9053e368c0bb8e0681db1a4432082d91cfa369c70582bd1d2608c402280b700ca098c38c8ebd1d9a009c1bf8391070a493c7188ebb0c9605b4011405584ea0c14337800305ca0b7c5b182d909e2015473e8da7057a011413187191d9a51843578e3110960e8c5ff405589e2059c13a866f00060b9416c8055053e368c70386af008a02dc09d884b01da20045ca405596c613c40b3835d04ea19bc00182e50d8e0b7c1168da11c0a39e409d806501aa4b949d485211b42381405b8cbb197e19bc23382d909da13cc4018e870d5a38ac29888491096213c0e08e8d101a190c4008793000250dc3808479010604c439c857700aa209c3cd44f184ea19bc00182e516c60b6419784f11096213c400879308ee13b4287835d00a6020408d852b053e03bc6d0452b81de368a287c27500060b7c5b18e7d1d261ebc150811b16f23532278c2750a1d0d761628d49053e351a162c2a5055639e215ec2d91cfa369c705803f1805059e13a866f00060b9436382df045a2d8c16c82bd065e0cc40b382630d5a212c400847709da13cc16287af1b4e053476242c585563684702803b029647d2131c2d91a8e353469b8d3b02ef011416241678cde119c02b850f1092212c42787d30c861df4400879310f615a4259940108f2020c04081a306ba1cec27885cd02ee04c43cd879f102e059c29585e704c6169a287c66f0d5d0c16337800305be2d8c36e82d91d0624b475f8045060a09d415582ad053e354c7778e99005a12dc348832f1c1a02dc09d80ed09da517ca0043058dba2d8c741892d008a000c16f8ebf05b2095464b8c931dde0c1471b8ef506fe0b642878307806e19bc1838781100e190442786a8860b0b7c75f8c931dea0b6402282590c8a325c777825506fe0e7476d8ed1060a143e25484b71742354a182c70d05be3afc0138d53060a18fc1438c711d310c1638688490f1a0c1406cc4591dd1009e337802d053a1eb423b86df0e421ea431f40039d56000c757866f004e12a45b18e7b0dba0b64287892f1d723ab406c825504ae012401f867f1c5e352c5818eb307220a740e08a16925f0b64058868901b20964022892c8a1f3ab413a80031d5e19bc01384a916c639ec36e82d901b2143c058946305fe0a7c75c8eb31a963a4434889310d5e51846d2884b1c5e01145ff450f96c639ec0018eaf0cde009c25480d904ea1b7416c86fd0d86011438c8eb9249e19fc759863f109620041838e2f0a1e352c05080a30e3a16240ca4307806e2f2a06cc307074600dc7174003804e12a45b18e7b05b21a2c026908104ba09d41bf8eab01b2352c64382a11d663a4433286910d5a3ab44248719072e1f4c3c68eb91d521c3400140d99d562d8c73d804d05b21a2c8408275004e12a436e80d91d220a7c15186fd1d661b0c756863f0a1a213c71787930052070449740d996c639ec02682d90d1609741bf908104ea009c254805701b238bc01481c101061e3c3d58ea9072e3ab23d5c165284d03665b18e7b05b21a2c604402796c639ec16c8abd1a9603643d58275053e3a4475580271d5e1a2c50d8c098a1a3ab250dc04d05b21a2c12e8a1b091e4f2c84b4a1b86fe0134345848f0aea152c1cf8e2f1d5200a40e081652882509c3d2402781b22d8c73d87ab055a3acc14f8e910d222af433282750dba3ab46a584b7005a11cc16c830701623ae450d8049004e1abc6d2884b17ff2004287430787460e947178eb9060e2f2a3d5c0d916c639ec36e82d921023abc33787ab1d6619fca318c9704b224b46d28049074a13dc7178eb9060e1bba3d5cb631cf60b643d5804904aa0e8c75647ab957a352c5b18e7b05b2420475784b7005a19bc06c86dd1c5e1eac4968da528060c1c98b8eb9143738bc6a58eab03ae07041c88a34860f0e9475c8579060d1eae8408eaf0cde011464982551d7215e45e58ead060f0e5c75487831d55036655e8d4b16c639ec36e82d90dfa3a9c36180451d5a0364183908104aa3acc75783a3096e0a6c7178eab03ae070450d40d985b22d8c73d86dd0dfa1b0c0228ead0e323ae43368abd1a9609d406c850d074619fc3458eb31d5e12dc3d6850f805a12dc23c94010aea13b40cb80191005036616c8b631cf61b7437e86c3008a3ab438c8eb90cda2af46a58e2f00522ffc7579097271e143c2ba848506fe0e5c7548eab02ca1c340e0818101b21eaa5ffc02904ea0b645b18e7b0dba1bf436180451d5a1c6475c866d0af22ffc40487951d5607043c1892f1d5212dc1cb8eb30cfe493a5ffc02905b22d8c73d86dd0dfa1b0c0228ead0e323ae43368bcb0dde12dc36f8eb30cfe0974755837f072e07043608ea8957b2d8c73d86dd05b200fc6438eb30cca2af437e8ea70d863ab45ff82a11d220c8c7048c03826e48d25ffc2d9007e1c6475c86fd0d86321c759908104aa3abc1bf839707463aa47178eab0e1a00dc2bc87830f021bbc25884ed1d62053438e4abd96c639ec16c8c871d66199401f86dd198e) (ReplayFast.packedGroup 6 0x77c6338093178a2d2c2e982550ad1174e2ef8903120a44a22b4c1a9044643142ef8cad178e110448281a9221a1cfc48191a510fe427485a885b238e46a42e982bd021215a430a8c37184649745cc45698ad22a922e9d1c7235250522d3c2b1175e0ada2c8c35508c515de0d192848ad32e945cb81eb07ef1d7c1fb45358352199a26dc4370e7e136c8a745318e7e11047f0452b84f23f3a290c75f1601143e004825c89b71fac26d44f18e62163a26dc1a306b6430a264c74706e60f6225cc4c50ea90d761ae881a896f034c40d904f03f512d60c6858e896705cc86244ad835a5154254c37128b511e61b3918907b21d249fc43f1831a04921e7c1a922190efe213946e874f174c87843a5a5fa4aba1d0c23304620aca1b2c61d22490d8e29a940486bf07ac93a9148841707942708d8904150d768278ce0860f1cfc3af91490fea1dea182c2a916390bfe38783a085fb3a7c1498e78858b0e9498b42bd857a3f347bb82771e7d0af615e8f2904fe3c3a15ec27905163d9a156c1a3278d0a7e6b98d6904ee3582147c6510e920dec1ec4263807a4792116c09f221a47cc0eb81a7260d08ae07c89aa837b089490b4181802e00840dc8cfa82ef3de41478f6082cf0a446b54163887e50ea0a9c173285504d621f805281db3d8c70e832f1f1102ce13084331ef502c60f285cd2555020e2e881c680af174402ac1a3207d014e31193ec80a31f1c903403784da26841358653000e416a014d0e5077d009e30e93b2800719a42588477274e1aa2000cb630006000416f8e7d08ba3a0a000c02700060b7c02a800108ba3b0a000c05500060b9416f8b6305b21a2c02690810a1a097438c827506fe0e5c01b8da71d7a3b347188ebb0cda1c340b280011d8a014476382af0546353474981c100521eac02b878f0f4a020c0c084a90aea4e3a028c1650e1a19b413a80b11a9a0a84749869107721aac1b184db1095000602682d90d1609741bf908104ea141484b920d09921ebc25485751a9a046c39181c100021e4c4324037809a0b64345825d072e420413a87190a1a0b944e8829f00a6014401b8d371b5636dc6c88da90166368a028cedf1da63bfc0288e3b01663a72029c2d921020a7c156868b13a2013412e839704ea1c6428680531c7a3c0c76a8d591dc23a7c059c1c102ca2fe2029c2d921020a7c34589d1009a09741cb837f04ea1c64286805306ba38b474b80b1897218fc0e0884d0fe20fc2029c66504ea1a440298d511a7e353c076908a80a71a4425c805705fa212442787d30f1a1e4c11582bb00a60ee471a83651dcd014e76780531c650156013800305be1b7416c892d1dd63afc76d868b210227449278275055a0a7c6a98eef1d321a4402b80371dda12e417e8849109e1f4c3c9822b07723b441ce8e3700a707040148082806f054c28280ee804f0c1400182df16c6014c013830500060b7c01b845d1d8d00de01b802d060a19bc00182e505be1b7416c867f0a1a02c43618dab1b22518c0e0837f074a0e5c6db8da90af251140b2805481630b6433f850d005a19bc0228c97249e1c64156837f072e3af47188ecd1d7607042bc81650d82015636f87a6806f009c182800305ca0b7c16c803700aa353469b88f91ab1015616c8c87007e3b1c6d98ee10e320bfc0a58f0307460e5c71e80b31da900de5b180b10005009e182847300060b9416f8b6305b2009c25484b7096200dc09a8e7d1b42351c02a804301d248d4a218e05065e0d7209ac04919660e8c09a8da71a9a3b140a680ef01d214240088019014e065c0ea90d2826b0e8c659804905fe34dc6ab805501de03a428480190263065c0c880d58bb2434a01bc027096e12a400182e505be2d8c01b8e2b1a7e364471882ab007e052c06a40ed8f1a0d741dc82bb06bd00de5b18003006e02c618282df00a7117473e4037804e12b425a84b1096e0c14337847300060b9416f86dd05b200dc05880530af203b46d38d4d1d8a1b840a6827505421c7474984ed0d221bbc403884f0d5503b602982ff1a6e075c6a88c6b18d21b8402a924f072203b40de816313be04c409a93310f361cdc41341638b22189407741318bae2f9a076d089146d014e76682ff1ab900de01384b709520c1400182e505be0b641d280371d9a35740298db6806f009c25b84a900060b9416f82d9006e354475e8dab00a70aac01f8ba0806f15e4182839706fe00dc01384b1096e12a4337800305ca014c0768d371b6236a415581550f0602b423d81bb0dbe5112076c04500aa02cc6a782ab01ab02a405681ab218902ce2bc80370cde0b643c18a4908f501560a581531aad014e2bc8037004e12c425b866f00060b9416f86dd1b4e35347628ebb029a1e0c38e84ed08f5009e182800305ca0b7c5b182d9004e014c73e8da7008a1b8438c837f07463b341838e3080a71174182402780060b945b182d9004e0094016805306ba01546d08d47029648d41978e0480ab014c1ae82e505be0aac197826280a70b9416f8e7d1a9a0a8415e832f1d25009e182800305ca0b7c5b182d900aa190434880531cfa369c749804505421c6475e8d4d1d9a009c1bf8391070a493c7188ebb0c9205b481683cf032e06442ec81de80a701543488641060a000c1728b6305b20b141ae8053053e3a5c6d180450e323a94013837f07220e149278e2d1d2a))) (q (q (ReplayFast.packedGroup 6 0x1edc84e842d040245948cb876f1c1a3bac0bd81750cda03dc067452383f222dc1838615129e07e416b84d1010e15341f9800f0cba008400e80172306212441a87b7213a148c1be80850b4645948cb88ff0c5705cc38a86a88a470c1c4a782d70a9a07e4268811b001e005c3be844b036a176ca2d80a70a46231c03c80f38ac603ca291c3590c2a460c41987f3251d13c6183894f03f20b5c2a688b70ba2259c8d588d286f722e403c8946860f07e44a782d709a21fd418381f905ae021c278837b0efa24a2278c8b5119e046c0078021003a005c2eb85db12a2064c053894102f601e46a18d3f085a28b407480d11a690dee0fc82d7129e13441f9865d00420ed41be811b129e196400e8653002e03f437f870b022609cc4274307860e238a043c94f03f20b5c26884f1001e00843fa81910a46153404388ad114e41fc355914d115e22cc3d288a8810f00841f9865d06f6460c9288849106a427404388df0f122422043c46d0d5643243d680868a4722d448988cf03d64d2c41589290f6a1ee48378821135e08fc47187a512a113c64b0894f03f20b5c2a6891d11721fd441488d6810f003c010801d002e021c414891089a322ec4b1854d11b607ac30b918b105220d449087b7068207fa16bc2d712d50d06236817302f613c44ab43318f1a39141c283891c8d0c1e928895c85af07e44a786590ca610ec37f870b113e0c1c45a83310c66148c07a82d7036a1df43d385db116622c42a484d085af1bfc21d83f30cba0084329801706fa22bc139873f28f6220c3eb82d7057622ac1a983411ee60d6c456842d1ef90d0618c8fc507723f4a16bc65907e6007416b83410c563e5a291c65907e6007416b865d0042194c00b933906fa22bc139884f0a463e5c7af862b87723e82291c2bb065e0c7445583531ed90cc632986590e1600740fc894f002e22a408c80ff1c52389c2298330860f194c32c870b003a253c37f843b002e0c1c08c85230c5638a42298e268c5719641f9801d05ae03fc315845b1f6518ae15d831d11ba0d4c7f584531fbd148e37f8307066319641f9801d05ae3adc70882bb01fe4bb446e83531d950c1e37f843b04460c1c2258ef8860f088c37f83f30cba0084329801706fa09cc1838ee51db20ee4751430788761d7c0078021003a005c4949347110a20ec843808483f30fcc4a7862b08da196432e8021003a194c00b85df03f2205c1da837d0fea212c31981a919f61cdc198889d111a22940f5875f086e21543bd830710fe22443cf89df0ace17243d1827302261c2c42785232549215645286ff129d0cc6425822107e6008432e8817076a0df40fc894f0cb20074329801705ae09cc089870b01fa213c70483311c0d213e7108e2507723862425c7f5102e07e44a7884f102e212c0fc87f5129e215444e888d229a229242ad2070f92221c8a793e712c5213e471888f11de1534424470d8e1a3c9c78d82dd1b8521368b88f4e909710d421b88ee909348a48a7481783f2177c1f9894f0cb200743298017102e212441e877d02220b5c385884d0ac6212c4ae85490a9a274a426c0a30d7a2c12425cd2f19620cdc67e48498f3a24a240bc95d07e6205c3ce86590cba194c32581ad0e8a19d41ee481788b61e7432e80210ca6005c0d6883d0e8a42e413783db06f60e641ce802a83f3177c4a7801d002e08940fc8005107a1df447481192531203690d92428fff1afc3aa43c58bbe4fec3ce41f992ba08942ef81f9078a06f429a9219033623a40b988d3086a082a1e2c80d08c6259c469896b0ffe41fc21b9213229a246c43f88e9085a441c68383c4901b0ed4329801704e20fcc32c801d06a623d416b8f31120907e64b581f90862257411285df11a6203440b809f20a648240eb819b11d205cc105480d929e1fd44ae84310e7e1d7c2e7880c902f11b449f907f0f3e24322b7c00f0042007400b88ea83f325742e48431129e1fd41f9896b0ebe1cfc0fc809f254a15244a241f98e7e17242ba85670fea08942ef894f0ade008400e920903be07e42de8c770c4e26b440b925f118e235c24a923c902f2384406c54925491fd63fa88cf0c4625823fac6150fe920260f681eb11791ffe3af875d12dd14d610f85348feb185c46b47d3834648ec8a747ad8e2a42223d5c73103211ea62e692268f4f175c3a28cfa8f4b175c3be44f18bae13c23cfc73109691e4e21690c6896b176425a478d9c8a2eb41c183871e891e2622581b528b50abe157941c8f0705cc839478196423a0a3bec7450e7718cc0da8cfa8247111409147238bea17dc34c471d87a60f72071c0e3012e0582386c70d05ce0b847c5470d9bbe0b6c6e845eba63617aa380c04907460952370d0530bba4562363d08702f248b2360c68927e11abe17789d08d5b012412c46ab8c2a508c92e46a9885a0eba24bc495092e1e22348cddb1b7e0b6c6e6466f831a4442334c71f2551199699585972349190e1f181791c6918fe2e892d88bcf3ff473645698382354a1e2c9031696088c1da8261078a00dc74d8441178d0f165a5856908922e9c1e283e514610f165e38431169609842b48223076a18cc39f914f11022214872883b225e0f140cd81a30bce21544d08b7d042a27c43028609235a14fc51785db1456185c31b85491451179e13084551ee9174e34c87548ad306a41da82230bbe) (ReplayFast.packedGroup 6 0x25d62eb90e292af20d440d42e1914e3cb47c782e11bc52546858883b0cc9253e0ca888907591bf6169925705a207dc30646c38dfa1b0a4a3c0bd100525064a089471f8e0e047974947871e0e1479049419faa3c8c1c48fbe927f3f047e683851fe924f631191a292670e7c7c649318182044a497c13b25c924ae2eb85c486131a14184850c865339841948e749253402c22f8edc92430cb474c491d83d6188c99291969227032ca254911800e478a486c7150b9e379245ed477117924268528004920b17248ae490384ce0f7247fc009239923f60d1928291730f8c45c48f98d2e1afa47ac1ed26e119ee33e867b21a523be83788332769014621a805121f923b607291c491d7185c98645eb8bd61f7a471c225035a4432470d35d17c51f7e30b8634805f059401787df287d237e8228b2891bb459490081e091b71d540ee82af1119231e3969330917b1e6434494068fef4df4376405180a21fda45dc36307b922e61ad8ffa8b6b16d42db83d8916f0acc0bb8b4a916b0a8463848b38d121d52377c7cf100e1bba458ccf708be3312457c043282d22b67ee8ddd05ca3e22455d367134e0b747cf48a9a6ce3f42453c8a705ce0bac16e8f1c914f229c6e282db1ba9229e16f82e91b7122861c790088f2f1a043cb489f8c8a191c38248918aaa30ca087c017003a043a447c5dd01464282446d01319aa39241c78e7691171054550488982da064a43dccf31bc11a46348887b1e460b7478b487b85ce0b847c34865925642b242ec61d27d904ae0959432816f02dca1847d58aa646aa293c0390a4d04462e4811081c7157407144f5844a13d20f3c5cd03cd11ee33b847a85f30be43ea48558d924352427c137242101c62e680709097185ca1648419756021a41cc0c7257120a63128d8c902f0d3c6994269a8ea09a2406cced26c520262339280890b189424243c3834a0f0a3fac61b24b91f5e31291d887470e8c024819088f700e423d47c5a512481a3dcc61710191eb62a993e08f5707949a847a5807648d23c6ca3f02f62ada3c4c76320d11c2e16286208a4f19dc969822882df0e6c203816f20b10a7e83d800485370ba41758da08503149c140829b1cf10a06140827f053d14ae31293ac85370a2c74b42899e860bac6df428385060a246b38299052e35ba144c2831ad23d8414d8f78850714ac144828105063602144c52b1ae60a247e7452b84fe0a1c1428d7884ef1d3c0bbc17704ee3d0413f82871e5505de295817705160a4c7b4452b9e123c1c14c8f1084ef09dc13e852a842f18cc30685b7042d1c0e2a289dc83e3330c0f846ab9b36367c1c28d988433290c4fb8a5120fe29920f8c21903e20b3a267c15d099e055a354cb5115162d345a78a17023e2d5a31ec1b512e9184e74c8ebf064a3bca03fc61700fd17b6224810925c5168e2ef8221241116560cb80230356216a1e7c1ad0bb206f21d4c445237d0d0630b86c68637434c1d4858a841b0af41588d85169504460bd91b081f7079410640f388861cfc18d9244810f25744b58087129203cc4a785450dfe24f408840f3810e03ec0798949129e151430986ff06823f8421883cf01ea148ea0693de879f088c97143418a8a184c2cb85a10c6e20e48c740f3810e25244a7854511d203cc4b541cf839e055a10fc1e51055044630984df266e51743b988330b2e18da07dc0870ac2253c44f800f0cb20074329870301d625242a688d312d6034c37f8dfe81e703fc37f84450b2a440a043c0fb0682228430a8341010e223c4a788a50eb203cc41990b1278503ce1a0894f01e618ea043c08706822284656888b0ba24cac419883521621ac40888891047e13c44ef4111914a1134873889481f703ec4b58111129e1bfc3e24111822223a208ec5cf25b10446656808681f7021c08e84f1114e22cc2e480fb117222ec65488ad089a45cc45740fb929e153427888b316ba20cc837800f0042064c45380870682007400b81111152089c07d93e903ca380c218924d02fe066c0d288ad215622ba08ec5a30682005c04383cf003a087c4a784f10682153408e85d10a9a1fd431b88370f62234c29181a3074e25122d1c3cf0ba2253c2a6846d08de176c3be87f509e218dc41b87b111a6001429181a3207e07149f988f48a4705ec4aa43cf929e23a42e8854d0fea18dc419906f033e49340f288d286830d04043c08712750d062918341035a177c3a28653088e089491993fb18e20f721a0c94f0682234c1e7883320de168c37f84451545168e16b88ba8a47234c1a0852312de24cc67280350b9e22dc4d689468a470d044a793cf12d50d061a088e889e311b400780210bae189486987ab09a3189442e4341929e196432982230e16429c00288d30682112422084658dfe3be21a0ccad089243b445d819b0682210489683e311fa24842138590879f421c45b434182f20d04490437b888218fa183d18d10690b5e0cf81e524cd087e089912083f3185c892417582e61c5405340f7a1061dba079c54d113d033e10f83ce814f17b48cb4087810e07e445c894f03f20b5c26883070a9a174431e88332162453c554808711da046c007801712661df422581b50bb6516c053837b01e5021e278894f05ae0c1c2a6808703f213443af811b08da119400e80170c2a49442918111044e222445488bd1012460c2d1883511ba)) (q (ReplayFast.packedGroup 6 0x3c546e54a918d222a444a04a9d9342319c0ab4a9187020e143e740f1800e00440784a659f520cac70d4a518bf217f4064453788de11c429b808694933f246f782eb202127de05d89f694874a7412c499b93363e1421d8b40915b22b45218a4905ba37e2524cfa714870bac16f8dce9453006400580f093ef00ec078432386463d6a4f8c43318291f36006801f032d0fae3e683ea83ab0754a0b8c0a9353004c00381969347229c05d829a93373e14593466ba8ea519c043810087d70fac79144fb89f619aa4c0c2550e022772499c17b1d0a38c416d8e2e914f000449988a71d9124ce0008eb4914f0b6c745429b914e0a6c74582e71b69229e73e93911b4d0b8608f8bcc817300ec3d280b8859f229c17040c5859e330c062821492431d7c15d843b272a447a455c2dd1cba398c1c28e5e915300fc150825490f321e47298fa307163e4a43cc8791cb60e0c7cc487987220e1472848579c9e0bac6ca48159f22375c1758fba900f19248e0450f85a20b3c323850e8fe322ac454448782f2121a3f7c3a521a51fa621e802685c30b843f482ed1e251fa66dd82e31b9119ae3358f268f9b2a7c3e647cf9b8e0b7478f47cd9e2e0b7c7a145e785d23ff473385e68f970ba46f683811be51e2e05f860c8e6b1f7434c8176870f1cd43c58e5f070e3efa3c5c38d0702397239acf232682390a387c019001603a2363caa90f6919ae7f482e31f1514ce0048f368a4f02ec40141d383a600f40c8428985123c8a1c9c3931cbe0b6c729451d8cfe143227dc4fb1ea20b6c7d844fb85be4b7227bc689249d1276151907688f300fc12a43eb953a3e1a196ce5f1cda0b7c72942fd8d360bc6638918084fb09f417e8e9684fb09f477082791d1109f613e82871d010a7676d8d53053a3bba177c1731efd03660b98844806300c4216834f08b203641778ead05e22a4c4fb92e313422482178c031085a0bbc75680d908b20d3c8659479036a086c19a832d1de64d6474c42ef846a036422c8031085a0d3c76d82ef08f23a641dd800485df0b64018837f05e210b46d682ef1d064d5c3e687f107d63b6a23cc03715250fce92a81ad08f10366018842d01b10fbe0c681d684530bcc1f782291346002c9a143ef85e6026c17f86490fd243a219dc2f3067643a46c1869e867724cc179cedb1da20e041c283831dea3a0ca3b8e3680631164018422993463e3434f4031869e00c45a9413188364b24210403189f611741a7803125ae429c11482ef08364d0c098422989f600c4853845d069e07cc6bb92d707e60d4c1a18ee921d21a7c9a191fb221e107c17982f113e2181c6d6885728e6147411483e327fd08a64cd80d316b500c627d845d069e1274098866b1dd21a7c0b980310b0a1a1c2a592d5170e111457a4031869e117427d849d02620fbc335869f0f1605b4774871506a60b6436382f305e20b1c20c84171b5a08a482880311c1a0cec4c680d314f50cee22280f91302034c4d44031952200c45bb42298d3e05cc1148cbd198239e4306883906720cec70285331d1908a67758ef1045213dc3e78a9115e2149c40381e520ea2052363c34f08ba3ba475683351de60cb474c93590666383234fcedb1d060e3471b466b869e11743388131934643a40b682ef0f32012497a813087df13ec22e834f07de43a4180830305de1e6434f92f523de10821f7c4fb093a0fcc22e834f0e1e19ac2fe88bd1dd21b1c1f794728d8f1174335834f1dd213ec1f980cb03c61c5434394730c4608043de8879207a2e4234fc6090bfa0c049b4466b89f611741a7866b0ce30bbca09466b88ba13ec335842105e20bcc77484ed093a0fcc1a78a9328e60dc434380319db63a0c6d68ef1071a4d3c01886711c6e1f3c42b88071dd611dc23d85cb195119ae22e8ee90e2a13ec1f9834f0eae51cc3438edb1d060e341f786230eda032c43b87bb03f50fbe22e834f0d0e3a0c76d8a93076a1c5416c874f0a96185c3638dad1dde0fbc018866b0fde1f2c815468795f611145c9454b95ee11145c6449d89f611741a7910f08363ba417982ef05e24b6c94d849d1526467434f841f0c0e1474343854b08fa1cd234fc60903ea215c28e449d88ba13ec1a7835308360bbc163869f083e182494d92db1dd24e2c54983d520a221041ea878b09391a7e22e929b25b61e2c774938b0c0e2a4c1ea905110821276a2d874f0ea206dc434826f007a1a7c24e84d71a4241b47438edf07023b4a499ca27134641640058932944f01248e08a1b8c92096a27dc34f09f651e450b89f69433402c7a38a19071e0e3480f8d831ce128668058f47070240023fcc1eb0ff1269e27789a716a9285e96b81b5043618f414783d293ef27dc21d843316cd27de5ac844116e127c650c8441144d2776112809303ad274e0d590548e270dbc38944c78c4a131a423c66d108d26be4248431135752248b24849844206a4a28908489df26ac57b8aed14f62bac57e81eb0c2a18a43ae873f086e469442492d9291221fc2c985cf0b92459494987a315de2bd40b984ef1a7a2bc24d6d10703c126ae4d58a8d16c22d642dc8b66935726ac0f290c1172126ae54781ed21822a6a4d3ca9916de2bec5b280510ebe2e4a3bdc225013a0d54a0c82b10cfe0ad220ec5370a721bcc07a841d0ef5092600383550492169a3add30f03ad1b163ad86c50edd) (ReplayFast.packedGroup 6 0x3316529907f14711f960028beb0fca309a45dc7450bae15b46bd88ba998315b49c09094997f1ad43aa4cbd804606146774cbb86b6237265cc539010d21b68c9886c90e711cc4394cb18902163a650cef31d320cf470641759a7a05d42c44c9f8f6e41146174c978dc64ca2649c55d27c931e61328c0898ef162435f4c6ba11e1ba2634c5a5074d0f0e1ac83c298bb0bac71f4c0b98160eb233ac36721960f547fc85b505921f7433a4c5b880210141ec4c0d8856303262cc0d713ad30661768dac8eff06a431992471756306401146f9982a09845c646f58dea1be43bf4c4da2ea0442580c3d90ebe2c024e1c9b9138641fc4e44c418e8a515a182c745035a0c123c6c78d09c130de60483da986702542d34b0186b22c02612c1ab0112077a597cb3308ea2cba611c75505520bf260ccbcb00c1305ea3280229823279c5a180f918ca314c607c707022a1bfc7144c0d84861dac605d135075530262e287dd2899300e4e1916313251e360bf878c97ff41fc5f648238d7e05da2bfc8230afd045e39f862d248a069408b4bf981ea03ea5f4cd0904c246b47b243b18f6e441c1d84b5f8dca2d7a0c4c18927092f9e97382b097c7387486d8f888d1f004c0d3924080071a3c0014bcd8b9a283a1d8d09d07610ef67fd8f75077a402a5e5c60504292efe0aa851e977b13bc5c54baf82fe4b522a4c54914bd2eb63a983629757491c0868022876307841d89164974304140364adb88564efa177c2ef15b52e1e22384ad87e612b2351c74707b116062ee809f0b0116e60d6844721550bbe17785b90d46315a59cc2430f26277e980830e935b06ac0ef4925a65e057a428c18913b91e7641e88488f0726b443f45b998ae16e4177892518821e744ef8783096d1e7662b8c5b184a0bbc2dc8b390f3a41fc4284b398896519ca3a808710911b1e36392928b73316c6128b3918b216e462b480d84862032090c0070241220e1648c788a5f00fc18644df8c5a137c37f934710fe14bc4414a6b885a2e1a177c2ef15b529a61f390988f5b034c3d645619a421582506d0b121cd0bbe5348c5918ae0bbc00285d122e6316a177ca69124a0bbc506844d18ae429c11189df18822f9c0bc84b6941b29ac5068c568c0f181c304841e94d7315c5358c5a825f42743db812e85df2b6c6128a6918ae249462c88eb18822f9c2e881eb05dd2e5602a926b05592e1e1118353146d1f560f5935c85df187c3ea875d13be29a48439377106620d45de87f306a60bba42fc62303d650e442f441d83da1d7c21e841c9707458c00243f3884e111c1f94b67875e0c4c0b99382924b13b44928c56946f112c23149af88aa516a4aac9531dd1236e22d88da92a7116475f40ff892a03fa493c2b91f69249603d8ada92271b744894665813e4cca182c5df0eaa077418283dc805f19943db9107213a10ec0174665906a21fc21d866490a32f9c4a9895527190b8621c81e080f701ec17085df124a48145c1822120e6168c3be803d10a10abe1578316924b28dc5b38b3918b641cc0b98617170e249449389af181d2e1e30b84372912459462c4b8396ce2ce215ec2bd15e1248639f892096cf453462d4b3b813e3282315c24d10d10bbe216909d0f6e1d748b2876d05de07ac31583fa94db07ac9a842e185c201ec5349087106641bc8fe8b39089606d43f9945b06b231640f0843b18b528de3af875d18b90b86170807a91b711847eb42e185c20012315c2b911b50b860f5861705c229a4843811f106620d43f987b7213a10cc62e885f03c243248b28bbf06b218aa170c2e1146d29162198d06946f2fa44758a6c85c328dc47582e0946f291483f8a3680f72b6c03d8c24945b49849ba493181ce35fa188c0e50dca0c42459c67f11651b462ef87b7213a1b4203dc6a300f5236e3db909d04021dbc0658fb48da307fc81e81730e2a236a351cc5b195a2ce40f28617088a42ec3ac8c5887bf0f849b2407b95b601ec612421f906a4ed203dca6916ce310410f844d032a429c111912103e606d44ef85d118b24cac41a87b700f610a451680d103f605e45f3407b8ba23164995883f0f42111c3a283dd07be516c4ef893100f6099c36884610d451b4638286d123c11a8e5f3817906530ca4738407b80ca277c07a935904de4e94351807b233e15040998349170524c60328447010e4b94498811308421d9459d8a2d01a20d1c2308ddc96770dcc59d8267069e1984123830c9677118405b421f96ce29a4620821f088e0d9c88d9087106641bc5358b3b23760b5c07a80f9189a45b44ef421f94d2421c41a87b714d6317459d821f17d129ae8de8b38941b29ac5068a6d0247185c0914b7981ba450a5bbc173074d2d9e0028a6916ce316a282c505062d2d9e2e8917318b12d9611185908bdb088c2f640838f62020a5b1c0d103f52d6e1ac928e87ef10f40f683f6805f07ac0f08623232e4594949913d005d2d6618b830d2702409a5a7d1951b092c8641c888a963b327c6c24b05885a29f257ad0970635285e0c589dc8a5b4bf48fb44d3a14e285a07bc75901ee42a207fc0ff09a511ee296847a95e34adc1868b4a95df403c66d8f38865f3e6c1978e2295db021c3189268945328a49854abd9d723a3c16d8ecc91432bb455e82e911412bb61c083851eb12af66de8f2105d63cd2552c2cf116d2a861129218953f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c0d4852120e637046f78375070237a219cc84b03ca0ce2368c9e118be29bc06c8c610f361b421d2c5d923260e9406a47ed81b231843cdc9270f551b461108b3c83b303442cf834701f21e6c3da812d03b207ea2f1c55909c64e1c87f45218c66359c91a8f8288a729d436f8a6287db0e046ec4339924e0802199c1e523ae17943da85e326a10596a4587aa81bb037442d81a703562de209ac1bd013a0d549b04129844206a48844127a83e086a06cc12701b204a45e18b9702ca2f12094cbeb18be049c06c816517de318c09380d903ca014c41587b520de46ec09a83ed040e266c07c832706660ce419f812913ca20b41a98f891a063d8a1f6c12701b2014c103842913350aa697c82a925ed04d609a8c14855306c4a2d4165888a014a06cc12701b22f0c5cb8a2f1b5205945d2843d18662f120b2cb97035a1d1422383dd0bbe059485c918102e62f1415491610e2a308a154c62303ca42da0b2c1ad0e8a111c1ec837307ba24040f2822513624dd42cf87c90f6a221c3f68ce105de2ecc63c8bc5278a2ee206cc1270da234d46d08c61040e266c62f82a9184e059406c90b882cb0ed4494822511b63634290884513720d240b283ed1a950aa60d68745055236bc61484532172360c4d7445388a62c026d7c2a90e2a36d46a58bd6855306b42ef87450eaa115422f8daf07ba0aa48c04db59866309a6d7c1ad0bbe1d143aa845505fa0f726d0c1270da2318451c8a531b4229c26a5c43d0ebe07948b0928d10de169483787f3216208441fc83370eed34d636881271a9635bc8aa8d3522c630cc5fb4d4b98c630545f790a518551b460938da918c229bc6cf842917d606b43a286d098f318c40d685df0e8a15b43d385dd1a9631e466d46d183ca317c4f0862326ea1b443e04da9824e31846d2cb8318bd368e1a48b889387270c4f24da1887a30ca69acd3517d9367e112835317fd3666429802320be3eda6c6cedb08b6402a619c84515521484437838b22c1179622185e497ff10a42238462924f167c3da44038806101c1ec482f89c620ba093c12717d520b62308fde8e17417c38547e58896088c26943d182e605ec9e582ee824f317c5ff812716790ca644090e51059074e0658926825310a422387e4824f2f0463087590f520bbc093832903a6112c1e8812896e7001c1228c32865310a4224812989362782093cc610eb21ea417781290652112c1e881270fcb3634231412788960f443a281b507ba15b431985d70b8a01ac1ec94750efa05e40dd8461024e0f9c5c487e511fe360c8e0816d00464be49988657048a189453ec6e714f91f963f28715014e309a3f2c7550546223234ec62525f1049e735816d024d0f463a281b508960f642eb81bb06c7117c85f90bd25ae05bc97b432998c204a40e9c2630fc904a608d87590f520bbc2eb856d02f206ec2148449025206d43a2877d214e44843a383dd07b20dc423081d31cde0f44383832883a718cc60480650b8a4e2c0f983630d3a042c01182450652074c0218b7328120c5a093ce6b1f9206440e980431afa049c6f74129885236640bc84490eb21ea417784630252098e1f1800482534e2c0f9811b0bae15b431981bb201639ac7e4891123f60b240948d9f04c6074c01081af02da33dc88786071cde47b43a190f89b3f3f246be85a7024e0bdc6f74129a35a04a26ccc4611b1936561f383e316c136360188d8987ce3b6a677c56d19dd32a62e68ca886ef0ddc97c47478e8e0dcc8b44d7f8e3e45825ffcbff14de33163ce8b3c925306b422d945b12520d6446e83910ff11e7622594750c661e725ffcd89198a00146c68bff0e7e363c5888bd7223e21fc3db8d7e9b1f41fc6134d8d9682318c6158bef182a0d6c219907302e62372662ca73198a291a6c4ca6f1b0332b459e4d7fa71241ca481c4591f911d263a48902981b0d9c6064d77848e0c5a6b7cbff182535ae0438109108135a615d8bf698b3034462c4d6781de18947344d61a4920c5a513c0371ef51d860048a2685871d8416183f89abb436484b4d3ba6b6057a513c4e724391c2e94a84208a371c2c28d44a38a6e128a3d2c72f26611c2e22f88da8a4f1c0438542fb85f6149a3b1c39d144d1c4e3b187128bdf04dc3d241e78c3a079a2eec5d91a75083618b820c81234e2c04844998bde126224bc46b092d13162ee84c49ab71944a2946978c8a1a5a2f4c62d0bd12dcea178b72845b11b41164d598b7a3d2a3b8c4270ee11a8622386a0806f08cc01b47ab8c461eaa6abcf711c3e0cf4802472b8ec61caa6a8c023021620c21e8c8ff19ee0f440894d4f882e18326a6c1852429352e31887492415148e2a686ff0a45244e1fc89130edd35262d787548ff3188c3fc4cdb90a6336a6a3c0a121dd33f667e8b349a871c5484f4cf38bbe1cc40c683f10f3e075c4658cf28f4f021c31887a69a7f15b4820905c96f7304c5bd8c289a77062c2954d35979e458c5f74d33962623ac5084d2f8b9e282a67ec5d70c4a4f2c97b92f902d2516a2ccc173043f138410587b70b32087a67bd43520752ffe5ff8c2890e3175c398903090231c54438476d903612dc1ae80d3106a05cc2f88473213a4dcc3b640d381a6206c1ae88350bde20448194cf3a65a1d52677c7dd19b715b4414862520be470a3b2d0ff0eca417c86f920a99ab1cc48c3867b21c5) (ReplayFast.packedGroup 6 0xc7e4e28dac84f70a8c33f827b19210bd64d08b7d063e2f8a13dc69b05ea01ac13d49118c8a191c647826e890b001c5e84319808a1c3c0c8848486030c0493e40ed863203b2480c03f1f190a462fe922484f701a46c542798bb602b20b3c27902ce3dd213cc27904f60a4479c42799ac609e46be489d88ae1e02197c32f1ee9226e136826b0c8a001c12c48918ada24aa388d0231e920bb46fb44f987723d8a191c011001202aa18ec63309f108768d3821c86330c7470d83191c2d0c7618e832286fb1064388837c825304a415b4295807e0a52426c86907b513be2778a9880c302a405685df00c10c7e532831f063a389a416c349130d1f9602d87e48f771eec415c55311211c0e38189d886071a1418189d08fcb050c05447bb9a3227623c1c987159a01e44fe46d78e86347232bc4db1561187e4f88c2a8a97187c87d452b98be1eec5e0452181a2035c4ed440b81a21b1a1efc6490cae1ba21c4c6d70ecd0ba60f58623229e10dc43f87b7220e4274489820285ab453c21b87828357188c69441499de2306474140d981b22faa094c03b1a610366094840b0a560e2406c8129040a06ec16c814903561bb486e8ef11b5a1eec29041ab85b220a49ed8e83047206ac16a8ebf05b60ba475693d71de10b561a1835508b2152c28d41ab85b24f6c74181ab1d7e0f7c16d82e91d5a32ac77841ab86860d549ff87e51b29052609481bb0a5623fc2eb820501b20b6422d846102921bb486e83df1b0a22b4324872d1166464c02482d50e8a434c816910e82930e24111846108b604a40dd852b2732244406c820505b213c441493db07be05245bc816902da516c42691710e9e0adc0d58d9515dd14ae0948179040a036416c8e3708c2398429586ed1ce60ba417582df1c9236746658e548f771b7c621452b825205e41028e371cd60f9c2308e610712088c2eb80d905b220a49e5852b04ba1c543a78e4903560b9c15b81491b39148606b8c4489530b4c000438982520e24205c2ef1952317a1c4c12902f2036410281bb05b20e2447f91db081636b406889e088170b6447f91db08c20f7c39688290dda31645248d851bf601241c2819102da37a21efc2d927b636149eb92b687130b6471b84611cc20e240778c591b390e262eb82d909a2464c724838905ce14446ce43899c9239cc29582e905da0b8c7308d9d20ca3952131c40b114d08165f580d905b210bc1318129037608141778195088e117c8538179195238e41ef8c6283572e2c57b8b8d03ca06aa102c12901b20b64217826308be11742239475037608143a285d7095214841c444a991fe111c86e804309e2064443484a887130b64432829b0d9e296a102c129040a036416c842f04c6117c22e81791c621d142eb83891c56464c45984d1249e1bb462e8d9087130e0416d8e33080a38ba102c45f02520e2406c82d9085e098c094844702f206ec102816909510f7e2228b3e87474e0463542638252098c17785cd07460f8c60a927b18250e8e09481bb04c606541c4c17924ed09fe3ac87a884c704a4131827f07c630546d28b1e84ff036409481790376117c71a82d927fe0814005816d1d9e09fc74082e905b60e247718eab1dce1b3c8e2427f85b2464c95791f1098e3b8c86e82eb1b55098e094826301b20b64217812902f206ec22f92d1040b4ffc71a83a303223a0402182e71b5506aea45882a826b3204376412997d604a406c82d9026a29bc11285df0f7606ac3ce81ad230242e43a293fb012611e44cd9417143211645c4823906723ce413f882c835704a453787bb026a318406c82050a6a06aa102c5df044a0b6410283df04723ce41f0800490db11e412a804903ad20b650c84591e491fb698b886d04a91eee09a81bd01b108165b5907f16c1070e22581c2837b0b6421741358252318406c82d914de089465685df026a06ac3a28447035a238c8c093fb095a0f7423c8d230ada4fe460488670c8a1ba464a41ab8bbe089416c8205154202741aa81bd0b5e06ac2d3879b80921b46459825c840b177c16c820507bf4c5c23c90771a9108162ef83df088a08145c4823919ba08e46398f391e4a46b413fc27f1e15081622c900b1e8e08e410243df963e0f7c57b413594de177c094822518c2036416c81350e8a111c0d6918127f612b41ee84790ada11745c4833998e6302209ac5df044a0b6419c8aa1013a16bc09a85219166143209ac3390bbe04d219cccad05b2260459e8005088611545c4823907c23cea102c38f16c20f845c58e4d22c1076611190a6825329bc63080d90da2076462c8129040a0ce44f1420583ca31643ac833913ae1fb419090b910ee05cc3dd8204825329bc6308521167e177c094452194de331406c81d918b20b6407786d114de1484630879b01b11486630875901b214845998b1f06422834437452198c2036416c81a9195a10bc0628d8f1ad2373a199c1eb124107663688a6f18c203642ef852113c604a459f8333182606b40ec412992be258465681291add148629089e08fdb081c60145218fda29bc2ef8521113622744c98cad0252270a290c6d114de318406c8cc50a421e6e5888bcf195a1cfca428bd68a430344311852105de05fc6bf927b10de21dc2cb90b10f764694101843103c633442208b1e8a43034416c85dd0c4a0e946c0842f0a422c9c83f8b1e8a43)) (q (ReplayFast.packedGroup 6 0xdc1a180f3146e07f40028449073629d4632811f18590e6e0fe84310666174484392d9148a30ba0fec0f308c500de0798037092e0e6c0f9844905b2185c002852513ce29d463280d1210e12bc39f8441106620d485887b70ef21dd437986ff0be21d5c62981fd08420f4492b8c4728523482292c51b09e6174484384af106a1edc097852501a207ec1e891731891149622089e889e7110453b44af8e2a1cc408882ee892f0b648ea80370737185c1dd9087106a1edc019839b185900ce84388350f6e20cc3f985d10c2e3fbc0978ba50e2a00cc0688a6d03f60f446104033939600cc4f443bb94aa29d453b8bc30eba10eca44403781e6088c01b83551d7d0cce52a833314ed00de24b822301e600142578449006e3b6c28d83bb1d3112be27980f3095e30bc1bd8a54895f295c2578b6e89e707ac49084bd94ee2f8c63244af87ca3b6a24bc22305b203cc51b90a7089619ac99c9467036a07c4003892f0e8a0f741e98491989624b221ec5c90ba227e2216c56702f6079c41384af0389109e271855926a64b7c5bc441d82e6049417743d98ebe00ca1ccc833106a42c43db84bd0ee90e5e8d9914e858706a40c18c16824f06a409390848583211c39e911e857f458c5fb424988aa0402117d0fb0cda10ec88f82c3045e1ce439e859a8407025412441ed88ba21920a9c86f12a221da08bc5c9180503ce0798c5f022e03cc630411781e6045c1cb8a6f167a25ac2e58c57000a10b45e08add084e309c49989e10e7e188c0f6843d12b21d64316914f251a21fc3db9107213a2ccc4938d9721f60afc16082e5092e080c0a98c38872f2b743118427184e2cf40f6843d085a2f043f492c50c5e0bbc3e081730f6e04949ae8c42869b2c7c9628a46822f03cc08b8427085a309c5e08add12b62574839938d109205cc42f89e0822f03cc53780f315ba109c61381eb085a2f041cb8921000903ce2798c65069a25ac17786110b92159c2e58399084e13cc3148ae3185a2d0c00281eb0ebe10f439f9035034a03cc08b87c10f72149424987a30a8210746294399869a168c2ef81a9044213cc2168bc515c6259c4b28849225211444f380b914c90d36279842d178a109c5718c65185a29d430b8399168610f45dd862f0f820d341e887b70faa311a1cdca6d13cd0e662798c65084e30b45718a75085a2f1408f8005072f112c0da874507b20e5c1cd83dd073210b4213845f08ba35c410d90bd19860194438849089e724e427985cb88be172a49cc9390eb213cc30a8427085a264c5638a55174e421c2e88835174a1edc84e812f0e2a43ec6108c23139630648de8b28983306d422582231831308e2168427174e03441e881fa9833086c6618000980705ec5e74bc393fa29b44bc49938c2a24e4928842d084e1d64279845508be0d945e18a85142207ac2e89087069a4ddc5e7883307a2264a1b2c7450c2a06d485f90bd043635c41ee81e31986019443882ef206e20d43db909d21f600045538365146124ee85a8d6b2215172e2ef84550b9521c63a288c90f4e21c249cc4f315ca24ec53b879d168a06b449c493b95ca109c617842d17c62f1a49ccb1108be4312279c4f3084e24e46178b29000a458c5634939884e30bc49c800512760dec52a896988aa212203dc1e5155e20d43db836500f6138231fc5c922e501ee0b9812500f513ce30a896909e600148a78885107618fc4b5903705dd18fe31f9251150918fe8a6811f142113ce2168615000a453c21b887f110a1edc88386b1213a20ec87d86dd0c7e06a411085a320e625ac0b982ef0b922d742be854108e613cc60188d111a62b4c9c680b90a3d300e36e81eb124e080c06582e50a3e2ed231fc437180618fc4fe4c038c2a453c43f909d21f6441c3db8437085a07ac08f892714620b94949485f8862217a1a6c7150e620d34177496992d22d1400281ed11ea10d453b918505de25ae22f8cf292d310b45728bc712d225ac5f18a7720e621249c681730862217c4f44be383d61d742e893771bca2f3c6248bd78e2a0f425e8c173179f50949954bc3954e45345844aa995822aa45924bb9835219ba522c75d10661fcc858914f148a2b925d9c5df0eaa1c546f24831846a210c4184bb1958e07e45944ba58c2a419a5cec56d0bae30225cbd12d00092df6407887292eb1cc44ba4aa9a76a20cc8378aa883f307940fc48738bae45f426344c1898221cc0e24b338ace186c3d14957825e255a588c173031a13840cc82ee9267496c3d54491914e2194177849112652c068b78b3c8bab17546584aef93fa32245634aa9a40e0012532c0d114c90a7e57189fd053e2aca532c3471b4d296e3ac875f1591107626e841c94932ec45ce9163178928be376829a8dbf1b7c59a49278ebe0fe210ec92723ce0872506d2f3056527c62e6817b0389172e3a289f0892f1c6c38b85670b96125c91e49f1a0c606b41cc47d38c5a1f4a4edcb790a3d12260f280fb041210c493240e781ce12224ebc06303712716459924e874715b41d149c38182329a4dcc0f519bd26c62218004935f495c306439987320f624c9cc49166a2aa461044df8876137a2bfc61b0afd25860cf85d1236d257e0dc886292571c0c4f049299e9a384c19b8f188a874cfc61c8c430a86313a238c46f08e232e2493c011250d0b4622382d0922736746fa85791bf5) (ReplayFast.packedGroup 6 0x421c41b87b10ba200cc279822f02f223ac0e38c2d000a0d04654844b036a12dc38a82ef035e3082117c0d3210e20d484e883321621fcc019861717e22f6448c8bf30eb207ac8cb8117045d0d8e0da945b0bae0d8a279c0d3012a00cc4dd88eb139506bea2d85d70d39034e53a80d310fa2ebc0d782ee8333175c3128199003e4bda0d7c095000a29dc279917302a6484c2e79161110a297c38a883b0b124c248cd41998bae15b40f98625105213c497b81af0b2a33da069c87d120629d45d782ef0c6606643a381b50f4e175c224947503e61d141ee8cef012a4c248cd8835213a29dc5319161096e17b40694903812a25e210ccb9d07b9066652a81990bae21f40f58033125a0d7448682190c4a24bc0ba89030b9e37948a98bce925f29e483f8a4a921b07ac496835d0332175c019844b036a516c53a8a630c4a05d497c890d14bd24b60cc887d0aea02544bd897d124f41fc017419990fa0bbc2e4819914b249ec52b419990fa05fe0bf86170332411243ec033147517b6239887c8a933bdc76983b71dbd0cce2a48a66806f00dc531411f838e001204ac0330666174484388370f6202540ec8005038e2fcc8b98bf0812b0ccc0198095210e20dc3d885d1006600140e38bf3023e2f6204ac095115d0cce19985ed0852112424d4921a35a09b42b683ba8bdb00cc2f68a3b14ee41fc52a45ed80660ccc002809586a6088c319844b036a1d14a3390bf03864b5ca2d86050c7a0e6c269816f048a02546bd8465975a0ada199c223006622bc19984490bda1c1c0028a7709e611945334333806622bc00283331461240e51a8a61148241fc52748af8446112c853842f08c60d5426948a181e64dea438d0971ac10996072826490bf173c5e84847855a0012404d08107651a8e1b586a287f709842208f6485eb0fec8cb425384a60bd23eac7b7220e427419b43fb83a61c540b98359075d074e0f592930eba1dbc0e983fa8f9f10cc28d4079a29e01e23dcc0f323951e5e0798cea837b03cc0de420581e608123bcc45512051d9607991de8e7b176c649473981e628da378c0f316c90e6e111839a8b2303cc2c8429585420a52347c0f3219519d60798c7a875f03cc1d743b381e60eca1d6c0f307590eae07983aa885f03cc217466d81e61e5a335c0f3115d17ae0798d1a80572da4079802a8bc303cc378442b885619d22cac6310ec906462ca81908b3b03cc59c459b86862282114c37f045112662f084988a8b03cc60543fd8ae61a3a0eac03d03a90fe6079898085fb0bf46484393871e0e4a1ddc7431ab50ec62eb8cd48737112c3354365a56a1f3a19dc37f06750cfe38983610ea90c96079824d0766010c186426596be0c5a03cca6d178d00de2a28a66806700cc01b807914ea2f142e88c650c2e03cc84384af106620dc13287e321621ec44f38349171e090c1cb83ad06b20cfc00281a30e7e11043bc8325078d0cfe2268d7b185a30ec634911e80f300dc019839b0ba2421c41988370fe61ec41b283b100f200140d1917313d20d245c88243072e1cf203cd087106e1ec440784af068618cc079844b036a11343a283dd0776272c1a48b6d048635ec83c8397076630748e880790aaa0cfa1d8cbc722e6001422581b5089a516c5ad8ba686cb00cc1cd908710661fcc41a85d1006e0d0c079822306ca070c0fe8bc7086211247f78c2f03d64dbc1d880cb25de3a641218a9c873700dc019861714ee28c433689790692288c121873901e6112c0da844d28b629541ac843b11ba34043fc433f874e0cfc15b43378eb203cc0f583f903c100de019803714ea0cdc5e2439781e605cc0bd812d07650cde2e88c650c2e03cc84384af106620dc3f187b104ca279c19b800503460e5c1568c2d0b362e3a19bd087106642c43f988350c2e18a422581b5089a516c616835903d61d7c21d911f07fa1ddc9a3859d066e1bcc62987a30f5a17ac26e8c47274630ea132c0f314d6126c0028449072e30b2096c73105dd015621d88da806f00dc01980f30736174484384af106e1ec40968bc713d2099400281a300aa2e4412183b302e61cf65e781c5185e01bc0a742658c66112c0da844d0e8a30bc1dd83dc825b17443509087106e1ec440784af0ba218cc079844b036a11343a283dd0776272c5d3812d1af60d3c1218265183a0ecc8e880790aaa05cc15b81c5067f1a9c803412d926e1d64843883f0f4220dc3d888350d6220cc85885d116da2e7403b82ef03ce05ec088871b038a16940d0819d28b21dcc19f85eb101204b21cdca7712f20e6c39cc00509e645cc90985c90b9e22141778a5f10761cc42c4881b14c50e6e225844d0736295201bc2230066185c079866d0ba20d9401b8bc686cb0d94350d17300090d96111844b14d6429c1b2466d81e629dc518875906a629ac24d8005086211249098a5510fe07ac16a87b7220e42741fcd03d21f60fe41ac87150dba0ae45b345f1836a1a84890459b8486166a2e5c4611ec1166e1d99239029f1124121834f0b4e053c0d94525934209ac0d9c1b323a5125e28d88db12a50eee25785d10e8a03cc08b8bcf05de05cc4ba8b9d05460eca14ecd870bb602b414e439b8876146a01bc3531d7d00ce01b839b044600cc1a389e6806700dc1cd82230776174416c803323aa00141a3917313d10eee1a389788067185c01983ba8737))) (q (q (ReplayFast.packedGroup 6 0x295215ec013229a2d0a14cc0f30c2e0bd45e741898bbe06a40c4904303061dfa073c6e523ba039a117c6530cb20856382853683df1cfc00241e98c2e1db20d7c54f25f506860d4922e81fb03f4291419d831a17aa0afc18d0e621e7c1f89097076504de6b8923f043504760798930820b04140af410b846e08c41d640cf8e9a45aa05cc9df062d01e60f5861703fd00ce90083d8804b44e475e4013819e11640128013019e10c40d4822128e202540198cad0c2e41cc0b98079000a02e408e85cf0c6a042c41a873f193d047660e8cbb1875042e30b8639106a1edc8228c2d07ae30ba05ccbf317e204745ef4079804a004c0858099011e06a41109471012a046c0198cad0c2e19bc1779037106620d485887b7026e090c05c8a65000a01e45d34137844206a433782ef206e20d4358907302e61acc38a85c90306177c65686330a8a1ee409b82370e9a19442b8865d0b8a1dfc25341378bbe19bc17786b30e2a1d543a087b88217168c01240cf804a33440f182210352004ca388095019e02642598025044233440f181a904364b5c30b81ff0f6e20d431d87df186a25144a18baa819f00940d4861703be075c2e3817320ad02a601f9354802700940d482210066177c00980d320e605cc04a8cad0c2e02a422c8005228e2d4c5c8835f16d902a60d482210bbe034c33782ef0b9200140548459228d02a65c791731721004e01285a320e600f42ef8095023600cc6568221035218cc66892d7043617f40f1860500b6488c0548013032e0124067845d0676218413e8b52819f21840bb835d171e2db40ba8b748027009411081a9043603d46b885a300de41cc01e8173023600cc65686330c2e03cc33780cf08c60bbc1a185c9206e1acc3d68835107e1c5435887a10f7215f4099823106060c0423985411092147c4a44007800e004c0c84109a01a0a647ed40d38c6626845e591ac809351dc3cc80491cc9025601290730b4600f40859417006632b404a817301a60bbc0c2819d026e32b408490730b4600f42ef8221035218cc093845908aa0cec04792f30046184c9238706833b185c4da89bf136e26f4219875f1355042e04a802520e605cc0198cad044206a433782ef01a717244f38bcf138245cc4e740cf8ae21d040858060812b009401982210352185c04a80cf0cde034c17741379146225c83f88928213229444a907f11310256019802520e632b41bf83750b4600f40b985df044206a43198667216a30944908095043608540f7893b26aa193432a82350cb62cec382813708a210bc0bb88f311ee23ec08488f0826f355c4948381065d025631980250bbe00cc11081a90cce24846128d6b216a41cc2d1803d02e632b40a08137030a216c9aa864d0caa08d459d8177012a23cc47b88fb11e210bc084c75d05d1033e2d182210352033c10a81ef122e24ea067c6330352177c1108c2520e6168c01e941725e635ac85a80cf021204dc42d891f1216241c25d890e826f168c09b8141028604246b581a9044242d4067866720e600f42ef8cad0c661f340cb8101284206bc0d08627033a147c24790932892191c0bb933508aa2bc20cec5df27aa4124835819d0e861c8c3aa419d96be06742178647167602520d7c5df0ca21d041fe41a18f9a04dc0a08143007a505c0d081af267e07a41c486d90c1907a601e81e908aa43420f4c42f08f20af20d7d21d0a3e1b64247909328920c4455241a1a7aa4124835908f0ece1834275819d0e86174a0cec66116be19e4217809483331d0c8bf410b8bbe1ca43a084b881a7172411081a90cde060c07990730b4600f42ef8cad0cce033c49d8c2504d608dc3268655046208d432d865f091e2cec2a287b90e0a1ac441a8b5d0a82025410a85fd0c1214ec2a1851711da145204ac141026e05dc57840338f3a00960128c6501a6421c41b87b1012a00cc0d7802517e205e441a87b716c62f142e881c702160014098c5d7089210a49c5877d0169042e0699087106e1ec40bc8a69106a1edc5b18bc50ba2071c019861705de06540888715000a1124214938b036a4484a2d874501ea22341b883dd0a4601944b38c53171e042c9634095804a02544f34025835e034c84388370f6220d43db85d1012a00cc1b18025026205e40e3834119522d8c25b871505de11240cc894d180a252c05a8bb6826300cc0128bf2819b0b1c098402586c606bc22480d3210e20dc3d888350f6e174404a8033004a05e40e3834119522d8c25b871505de06640028449036a1e9ca3a80b51769009606985d1006600948b980050bae11240f98633036a1e9c3a283dd0e8e51d467780b517c2255c5cc40b58852175c2b6844903e618cc0da874507ba1d1c5ce87dd045d009606985d122e600140699087106a1ac417781e708e6119c08887170e361c540bd80330eb2112441b87b10f6e20cc85885d10c2e06d4890945b0e8a03d4a3a837107ba148c032891b122a2f940858023004a0e9c2d2819d03420f5c3b983350df61bdc4058785093207a406680b4874f07141d3806f00ee2f7c8998b5286c702544f481af01a613cc65482ef0bae00cc04a844906821c540cc856d210e20d43db817903f6032c84e861721f61b7441b87b10ba2071c319800513b206d4853874506c604bc3aa83dd08c226cc13d831689e7025401989ba845f231c38541af81a6) (ReplayFast.packedGroup 6 0xabc0fc81d305de172430b80810c7220cc2cf8bdc855f0bbc2e48617010218e4419906f24a607e60e982ef0b92185c0408639106a42743db8833216201d4009832f179e1d74536929302e61dbc57f80cb0dba177c58b914f161a06b485c874503ba117c23082af1765074e0e983a703f20bbc2e48617010218e4419859f18610e9e1d381f887fb172430b93cd0c71074e0fc807503a6185c17785c901020e9c31c883320de167c9d543a785de172430b93bd010107f607983b310d60c3a0e9c2ef0102074c0fe429988b206b43a285df18820f7414c8d8321c6118417e429988c242e20fec5c90c2e18e4419859f185d074e0d6874501e60bbc2e486170c7220d484e87b710661fcca058bcf0e2a05cc5d983af076642e4907835908c2074c64341f987e601d40fc82ef0b92185c0408639106a42743db88330fe6004c1fe81fd165a2c2c14c8343074d07f617785c9002611a20fcc08105de172430b8639106a1edc1fe81f9213a20cc3f98013161207f45968bcf232e0a640b9871508ae0c120fec1f901e60bbc2e486170c7220d484e87b710661fcc0098b2905320d0c02a41f983f20bbc2e48013089e07f41a183a708d32c64216d2d900090e9e2278b250f9e2cb20fcd0b902e610b203ac2ef0b9202041d3903700ea07e423488330b3e28fa234c61705de172400980810236089c81b88350d620c84419807503ca41bc2cf838883f30bbc2e48081074e40dc03a883320de11a48a681f888d3494c52c4075906e1ec441a87b7106641bc0f2817b033e46eca348074874f0e9c00980810236089c17785c90c2e18e441a87b708d20654502817b16c62bfc2148e3688d3185c17785c90026020408d82270c7220d4358832116860bbc2e4801308cf1a845a24451802628421d3c3a7085b0bbc30b85c90c7220d43db801311bd0ff6009861714da2ca21d3c2ef002605ec508408185de0e9c0f2808107fa24144f343fd810200b44dd4081874e0bbc65183fd05de0e9c81b883320de079401685c9010244045ea43fd85de0e9c81b88350f6e00b4010878d02462fc21d3c2ef005a0e9c1f9c01316850e9e0098baf16250e268808a4c864303cc1b3844723121a3ca368544822f0d9c2a284470d1e30343b8801d1751040e01f803d0765016611283f2805b00b408b82ef0b92185c081903700b2185c002926d13d1044688089c68207004c4cb80131332172408185b9002645cc4c84103802626643ac8973044e0444257871b0e2e0efc228899081033394002402d85de00b481b883320de079408b85c90c2e0164880800480b320d43588059106641bc0798367088e49548c48745083612242a290ab01ea22cc0db88410ee209bc3278389148500b608b82ef00260e9c0168b43044a177c0c18013000a2d141128c2510a2172400986170eb21cfc47388e9004611043ba92a510fe22142a086b1213a20ec04083531a762494081809f166e05ac598408190a2004c47488e700461d6430b8b0906424edc87d8b350e2a1b745bc84e70a32147c0b98aa11011016611b82310a8900b61fe8117074e0dfc177801314262c8c5a39087106a1ac40f388370f6205ec2e481a3038a00b489681110ce620cc2b386290e7e10b4413805901021e3c3c88801102611dc39086410a6211a2228c5c90c2e18e441a86b103ce20dc3d8817b03460714016912d08ce20cc8588567002618a439f842d0ee6209c349805901021e3c3ca846911ca1bd21fec2ef00260ff431f8b4487fb045c1d3800487b328548b98a06874f0bbc2e480130c2e0d9c22390af0c7220d435885451422111c1b385b50cea1d148c4925504f631321c4c2c70c550d8e0c983aa83f3048c52b417fa8ee24040eb411785de045c0bf81f906c607941c48bdd120a30c21c4c2ef0b9233941778389004226dc93d89cc87132fec93d8bc886c705fc08b82ef065f17240098b0f165a49ec59541f982fe045c177832f066a40dc41a87b703f2296219ad1bd14a90cbe0099037106a1ac45048b0f047e2caa0bfc11705de0cbc19a9037229a20cc0bf906f137e481c0108bd4866b0cbc08b82ef00260cd40bf898e866b0bbc2e48013066a2c5c42c8b46866b0bbc2e4801300420cd493d8b0d21ee0b5219acb1520fe2c8a010c5df044a30949fd920528aa1d1485c8019001600840b6884d077609ba197c11705de0b0481b914d106605fc94b8a3e8583004c699411785de045c16089cb00260cbc59681e5206e20cc837833522022ff219ac013165a089458890b8865f0c04188c12318590c060098b288583045c177801305820c044f58999281640dc588871510660b861d787f306b20b82180c2ef0b9208941749037106620d483787b7240e0bd485c817322ca319217ac01315510ba60098b448583045c1778013229a40dc41990b1132a0894174875f229a07ac17785670026185c31482f5106620d43f990b10be642748a7846b1686239400291972172238c362876f0e2e05cc598922107b20b0217ac5df184a21440c1914d05de172400986170c6e150447388e91f7a008c2518d2509d22cc42a78b3516f2057490e835326222942174c75f229a004c59b843b268d045e177811705d10af69d2873d0e09045e0098117206e20cc83782bd168e47f453c4117822e29dc08b8013229a2842174c2ef206e20d43db80131762)) (q (ReplayFast.packedGroup 6 0xd74033910f075e0eb48698173031e4204345823d058e0b2417b912321be1c4c3aa86610d4e1a5c35a819b00c601740ad85410c7620cc837924315260c44027c6170c7620dc3d8880f0ba244b402781231801019e1ae80370e62042c2eb80f30ada004c1b7836d00560df420b91ad00ce0b8492b83b30c1a189437680730d4e1d34083806d0c8e1ae41698323002202ec0dc8d8502b622445a582c11492150424985cf035e20dc40784bf00fa28c2083c7310766063c08585d701e615b409c80c11f7a04fc0a29123041a02bc99f407382ee22dc549931c80db18942eb856d235a004c3a6806d05a6198400881b90e4501b60c7817301e6185c32782cd0d7e448c4018c7f011a218c6c2815b03362d2c16085410c7620dc3d88a310ba2341489681c5050a0a5c83e8f6a80cf175c2b6802b235a00dc20b836d06fa0dbc1ae8731021603cc00982c705920c041d98173031e448c19a8829113e0e9c86985f900da03d409c8067020e016c0a2831700e619e499f8177152601fa036c89f03ca004c0a8875502ee170c2df8a9300da14fc875808d267e287403f41518d7219e418b80cb02a2267c29d933e874f20a42eb856d0b0619f424088710c1a1d540a881390a7a20e21aec841028a08ba19ac5d70ada008c38590df094a1d5444886950d6a018c19a84c721a61b9c2fc83170a7e032c99f899e866b1234072825184a20c5a180c2c9082e0dbc398810b0bae03cc1ce824d049e0bdc9e5858f10e211b438590df197d00de398810b0bae03cc2b692f50836434c86b836f06da00ac0b9839d235a00dc180867d270215ac45b43018bae15b48d692f521ae05cc869804b03ca004c180874318961d542b586a70d2e1ad45a5819b0372018c02e8a490b9e4cac91b8833106e032c837880f0f62056c2a0804f0623048c1c4430188da4bd482f86610842182418886db0e0e3ef418043118dda14442c4882315e10c0623687070d921864213848c806f0c3418780cb02a2039409c8683267a13fc4cf92370a76174401b42f5a21e51ac1d642e1873a1882160cb9f22c62eda00bc36707aa0b0400b921e85831a3c16482c706ce1cac15483ab075a063c0c3873304d10aa634782c70cea03cc9c5824d049e21a421541f98a2a32ac28b41e1805e0abc0dfc44706ce0f5433a856d0e6225d413d83ac82eb0894889404da2b60012017c02f185a00bc617802f02460c02017c02f037e0132027c07d098101361f9802f809e00bc02681eb06ba4534624404d805e01348a682af02ea29dc4f4822519e624245f94175805e01348a685d111ea0bd2026d14d009a05d453b89e911c6089461e885f217105d64758bf2809b45341578731170a29dc2e89087179e20cc0b982e0805f013c01781eb06ba004c59a402f809e004c02681f9005e001483f8b44805f01340fc88eb055e15d400983b5005e2d12026c2af00261cc4026817508a233cc112899482eb004c2e89087179e20cc0b987f3075e0d640f08469255a2c92026c2af0e6203cc3ae81eb0bae185c5c2897508a21744843936f179e20cc41a80cb02e60e5c3f9909d0b1e0ebc33f876f212e013499686dd1af6096465784610ad23b6a027c04f185a013c0ba8123185d013e0278175037f4534632404f82ea013c15781bf0f82494a0bac01316520fcc16082af0bb2004c0ba82a90b9e2cc20dfc7b7213a45940df919685830abc0ba80130bae0c4469782a9979e350c6f2428f8e2a2e92028c5cf1749013e0278c2f0026013c0288b4518ca0abc31291b9105205d4160828f05522752160c175066a05cc9e587150f8a0b046f24335843e2f3c21a82c18b9e3002147c225055e096c88984310b3101460278051055e0a3c0f282c11862273c52c80e506a617440cf9087060e46dc41b8bdd01ea1ec43988589098e0f4460f81c500de01f40ad8b710a062282160c2c1273629e2160c2af02ea0c4453082a98b9e2f3c0df8de4851f004c5968b4706222852027c2c1009d096e11285d70e8a06b49fd8c41222605b46c1828f0ffd01e62eb82a8809f004c594805100f20abc009825b132a239c027425b855e177431291b91052175c2b68013132a2c4c1a9907f000a0f143a281ad15f2096c197cc7306721cd4411407980262d0c1578575002601e4188892714090c462e88bcf17ae379203cc2af00261cc4092858902e62f3c2e785d11415014603c8c2f00f22f1c157807905d210bc18884bd00a218941d285dd0bae25bc4f5896d17ea089461280dd06761a7c18f84f5030a270a028c75d13d22fcc1128051078a0cea188c4ed0c2e0fc4398812500f616240b98a7914c2173c5e74079858201e2183c307210d0b068a6831080f3004c5948079055e15d400982c103762c4c83f802f168501e615783f1024a05cc03c914d066901e6009832f0f7a01e4594432f802620fc8438a1081f703e407d407585de2ebc03a42af85de01d465182ef00ea2ebc1f9407585de172430b808100ea18e415788330b3e2fca157c07503f3004c589407585de172404081f900ea074e0098617168618e4419906f24b2167c60d407580ea16e40e941f983f201d40e982af0c2e0bbc2e480810c7216e4419906f27910abe0fc82ef07fa02020fcc07503a6004c17785c90b72119a0e9c08105de172400986170c7220cc83781d303f22f6c9298b1483f3) (ReplayFast.packedGroup 6 0xcec55b4085888e2ffc04884ac806f021401b810d085200bc4f18c1301e62fb41f082f506922062086c037010a317c157801319e600145a18bf107c20bcc1e1822a806f021401b8429016700bc1024037800a021401b80d906860a5c2ef820d167a06a406980b304c2116474940b38b4641cc0d485df01a6086c6688137021a181463691770e96042c42480b312690d0e656823b800a2cf4106c1e52182318201bc085055e33cc0178013041a08ec231803708ae048c1a18b0c88af2f541a1c2f30d3e4a7c874423b802610c41a1823b04522c321a1c22917a9083622b8343002608348b18469162508360098469041a2c5a234c3e127fd083610683e117e5115e00984630862115c90988850f8e49141148b1288af08a45f94085810a2b8a067c0cf290510d619d8aac810b10d422b85df105a10cc83985a308aa00f40d480d325ae086c6b88137021a0214188826108ba3d9222bc4350866115c22c8433000a06a42ef80d3105a451222bc5a320e600f40d492d7043635c409b810d010a0c441308a2688a300147b78ab2886b32b4219cae5130e2a14215c75901f2337c0024427977a00bc27743fd999a4de201bc671006e03aa1f8cb3f055e2a1a03acb47168201d454443d1a24e0eb21e2c55316690afe59382bf18550e9e01780d8871310cc21c8b1e86030c0454a437384c22b021b0c31108762b0219acae7157e2ad426d89fe80af28042e892a100ad0cce4fa898315922ae42e8805721c24caa194c4410c3d0c46219844115950c065708adf157608644fd42f78aa62b4a17acc290866304a04bc09702ae05842ad8ba28383070454a42e18a061412160cce3196a15e467440cd83ee006406642ab969a2ba45ab916316a90a8e29790d0852f0d244f0428d814a287a139cae7150e27fc01a8abe84572d1c1068c1a8403080454489ed04562a1a100c201157e2b9c01a89fe840309cc100800484e72b0421f8d8c84bf27b4115ca7f04330ab422087eb242508360f287e722b6165c4774201834a0ca487a41e190661f8c42341cb8882281a0e2ca15164a4b2c58b41c1953627bc53d80351519056e55f898915ce2e544ff4159971a2bdc5b08a9522c62e2a09fcc67051902e600e80b881d717640a2813e81730044004801900e5011e07580b9008d054697c825f25ed03ae2418b588173189488792f526860b1c00580eb01721a0403141458f3251dc7c6858b00164d0c88740478bb2189488780470b1e062c8168fed0171011e0a2848b008e018a0a2c0eb01721a0c031413f8bb21e6406a858f221e062c50d902c822b00bc15781070026367c08a810f012317646cf8d4d035a10a42309233015a1d1430080912575043e0878840822b367c0d68429015a18043018631191a108408a84cc8273044405687450bea1804301875507ba108433d888282230dcc8ce41078116048c53b81e5060e2fca057d38b06260c5c16382c9048a19844348748815b1d1410c403799ea06342ec80f30b1a12d41d983af0bf611b4126803713a601ca045c2af0056013c03ec18d0bb21cc40af807b25fe170c6b6407b87660b841d7404f855e00bc015804d831a03cc3988cf323720ecc1d7845b08c20c0497a402b802600ac11381e100f6013c07981e50c2e43ac5578961086220d423187b7213a0d5c045806f055601340b983b300fa1c540e5820105da3a0a045c0f30c2e2abc41a87b71aa613840e08eda80fb10fc115407b809e004c015822703c20794017807b00fa01bc15787310bae004c11380f30c2e118c1a7804d015a05cc1cb90d70baa1abc97a407b83ca01ec03ec43121d501ee07981e50c2e118c0188aaf106641bc03d80770246044203dc0f31aa501ce9c5913e80db213c0a6847119f1019e2e8819f0f0e2aba031c30d062e0b24373404d8ba2067c9ec8aae806f0e746ae858e8057018c01b835503c2080c1578731021600bc2eb80f303ca15b430b859106ba00ac20d910f0c0e1dac1d783ad030e092c9e9841f0c0607dc37e92e70daa01b43aa82b50b7e1ecc29f804d00ce2bd2036c7310bae434c08581e50ada185c35e91e90bc6019e0338333024618ec3df838880cf13b430b807a80571cc408585d701e60dbc1b6802b00ce0ac4159808b25ce1aec1b0885327a60b3421040678e62175c1ce824b2796163c24691e901420ad2015c02b0e62175c03380690dae1d52034c74d0d3609cc034806b1121019e39885d7073a092c15182a12796163c3aa934d0b7e013626c85410c2e18ec419906f009900de01b806388620794875804f824629da01bc2af0e62175c079802f006e0d4c17a81e1005e00dc1a980f3055e1cc42eb82e1076605cc031818f06da0dbc2b685e1235a042c009846104fa1d34027925706fa105c306806d1692019c3238d451941019e00985d7030215b48d686610d7e0b3403380af224501b6327872305a600440dc406781e61ad45a48ca0809f175c2b691ad02e6018c13e874d00264bd4869867b009e019c35f89d70d2d019e2b684c3015e257a031c0131526087a027c5d721a611b40b9856d00261a9c3a680630b121afc62586970f02109c0cd805d169629242e7932b246e20dc065880f02b215040278873092a28aa031c46d091a4cb485986b502b2417c4a34037855e1cc4085802f0bae078407981e50ada004c30b8463006e)))) (q (q (q (ReplayFast.packedGroup 6 0x516c83c8ae511a62b1c7f789fd087600dc07e815328b220dc56a85a50f6203ac559824306d204343a78d83219e0adc0fe86cf106200ec3c9410d8e8a35b41d98b77159903ae4fe85d12582379417781c91cde1e0a06ac20d15b902960868a848063015c0128031089a32b409882ef15ba40dc032c8350d620192018c34f17fe089c56e834f0852111c3a29079021e06b43a48c4106e201dc3ec8987053200c203bd38b048e09146cc405f84864af202bcadd130e10cc012800500ae0c44572873f2426516444289fd107601549fb8acc80af32b401b88332162439c57240558146168a018d33b159900960188025171d011e3fa82ee804b015c0188025008e01dc009844b036a26943a283dd040a2e343a281b50026017c3198b9d05de368c654805516a211345b54077808e015c0188025044e06b403b8447026501de03b8b890c460abc08a80ad15fa18c407e8af280ef269408a898c80af00c45c7803100ae06ec0128227008e004c5c4405780620094023805f0062015c57c405f8442004c51040578c4600c410381e502b22a4c2dd8b90808f2a5c018c02508be011c052844b036a00c400980250c6602b414b82ef01aa056c114817b00ee118422581b50e8a0f74a2d82210c66017c63a80571a8230243b187531abe0a4c6bc40d5802617c406c40cd8bb60662052c031008e00940668013052e317c009822102b608a403b80a5182a01545fb40a587ca015c633821901490336012804700621184002822100261124292829707f6029653986f904a63052030cc6316f62cfa023c025044e00c40238061014a266c14b88da814b111c85780d880c3011c01282270bbe00c423080d9047a0a5c002845b00c22fa2023c025044e177c018802f055e013402381ad088e044409c80ad0bea22f42308c72808f00941138461006200bc157802508b601342b685df004a03ac0668c73008e04fc0bb88290bba18943a790d701aa16240e688f880bf017c4338295014a45ec994425387ca172a11fc43b0c3d08a6009822114a60154539415b93ca01544e440b380260362048c389164e0e248a5405788c235ca01bd32b0ba227f2018c031004a015c5728add15c6089c2258633036a261c05682ef0e8a0f7481b88350d62024441689fd158e01dc21d8461006e09e46ba4091889a01964fe823f1565015e012803115ca11844168221150a1d142ef81ad088a116c1ee80379a1634246044017888e044400b836705521514177403180620c04032800500ae00da032c9ff0ba2056a02bc21913f900de4c58ae70c2a015a018c02504422b944c38a8508562b8a012c02500ca00c45ff8229016608a4079802500ca00c45ff803713de2a645478a8b152a1d743d485d1174a0bbc38a809108aa42f403c4229804a01940188bff08c6112c0488133805e2e22045c19f02661f0a032c065004a00dc0458633089606d485f80130436181410282f50e8a0f7414e8c0881170194045802f040a266c14b8954811700dc0328025011608a46328a7500ee2d0c223828c845300dc0128065011610a408786230452094c03b82d51b1201dc223828d16250b562238111002e42ac1df82a905de066c38a8397103d0a3622280f91aaa0a347074253888e284408a8a6e8453044c03b8b45088e079408a819f01f2036410480170f860bbc099c7b113e1044e53981071429022e22382290116278c4cb91bd13d5022e223822902260f9c4f08995011626ea089d3fd17fd01961798253004a0b544c38ae3089606d43a283dd043642fc3048d7115ba01dc2e886150c7220fc3d0806526b203d441683d3022604cc25092a685ab0ca456e82d515c50ca64c1897f131226145bf898a85e7094c012898715c62b7485382d58ba24cac14cc83315ca167c5424253806e27f2114c97712f604544b94025806e0094018822914422d845c58a95171a0a645b5934b0d5203cc1298edb1d320ee416a429980622a5417a844902b108a601280370452004c54982990ba244ec57e8afb05574b6457542998026280c0838a248453009401b89ef15322a341bd8a9a804b00141558299004a00dc11482f285eb0814231422987ca08a41948edc85e729cc5388a5305aa41fc31181eb229e0d6451c887f0f6e42748cb8715226e0eba155c025006e0c0214cc025006e29bc1f282291dba01842928ffe84530a5c1f284591d79018622092031681009601b8061005e27f41f2802f06660d84416802480c300dc03082af0ada175c06983e507f9034e0098a11020e29d2030c061089214944fe83e50ba23a5c0ad821906e5018603085d102b60864572406192e227fc4f6842b140100de01b803100c21e7485c8bff02e602440178b8b15ee2e344228b6a81232a5454c8a8f15362dfc53d4061806e01840798429134e41cc0b98085005e2d845b58b8b171a2d44311835e810b03cc4d388bf118225a2030c0370062177c2318061084e06a40698a97005e2d845b58b8b134a2e3416a8da309f21de2030c0370062118c656815904522a5c1578cf3055500de04880370f3a043c042802f01b20a5c0304091806e1e74048842915ba08ae571820d8c2a04de5428ae5021b4944563409195ba00dc3ce810f010a20b40488061847a0a6466490b9230200f43a281ad0bbe302461b8061098a0e740bb409195c610d430a8a8524a2) (ReplayFast.packedGroup 6 0x118c2238a9d019a01040ab8161050615645d1941b05010106012835308c6111c04b808d019a039454e8323016e050c02d899d0ff602ac271800b007e010428b81b901ce05dc2fb87532905033603b81c0816f00941a9846301ca111c54e815d0152156438340b581b22a0a054c02506a64baa04bc02506a603948b384630bbe48644ee81d703b6309486881a7058e105420980a922162bb418b8507045d0236012835301ca459c231844705de10c42ed8097272e4ccc2ae8a9d011a027c117815d10a603d405b80b51f7a4e941b681710de60ebc0cd87150e9e433423980cd041e0fc403a861b0eb21ddc43f86b123322f342bd40cd8f820334358919915be079c53840cd8c361f043e486b1110e46642bd85970b9a469453940b5816a08f48b381190e0e006416384e703720c4c37190df019a17dc2d986a521f1033686f85db019e033464d40b78aba08bc0729167011a214c86880b705921054011899d023215cc15e879904a1074e043855b0a6d013e630804f168907365658a0128fe2a220e4c0d5075a33e41ac830d057244720e2ca85158e10e45774199961a041c5e940c981921eec4f041898d6e0ad20b6cab700262fba0afc0d913f504e660a8013158104ce5398013140103ee2ab882e819320ac06440df8f7e4f02064cc390aa2310a05ac72f049e11fc37286b90d1901ce16380c88063193411882350cb64e2c3738459061d009601880b5004a0d3c03980df01f600bc62f40df816a00c40cc8025069e037c03980f30062089c23184310391037e012834f006202d403982430fb2057c157816d1852304c631914f110a1f1c92280df167d03ee07d8bfe816b00c4571407380e600c409c40738062317c0998447004a0d3c5ff8073044e51d4018801311ae02d40c44073804a0d3c0998447085200c4656810f00e6317c0c4c031029d04ce0188189026600c40e284310892072662f803115c6034e069913b168507162148031004a0d3c231822703672b8c0ccc01318bd0626018813902db00c40128cad02da10c422d8c5f15c6001430b89e71686074c0d285cf248630ec83786bd01461b8441985410c7505b662f8ae3000a185c4f38b4303a6069421f85cf248641bc61d88330d7a18ec6088541111d04ce099802f066a2b220a9cadf10ba29c20a7c2af15c504c64468751026104e6099802f15c504ce06c8ade82631d3c094c2b307763472090cab5055e2fb208ac243069e0ecc06a9323129e4dfc19290030f2504360028ac7150a0fdc5724103a1261454185921c8133181c0fc841a8123023c4d6407190a641841638cbc806300c404c802f00e21d14012834f024204340da844b11921d241d380f304861a8c04881030e2a1d443978c27123a1cec330811501961b3c18641038fa235ec08188168123090c01786230e9e0ecc0b98091184d04360908031013200bc012899b074e090c0868c26824300c404c802f00e200943ce899b074e090c61380a702e61d941d5871506b21fe204cc071004a0d3c5ff809901f716e42268226813301c4012834f17fe00c404c80b3044d02661a7844708521e74087807300ef0abc06c4073835a1d243a2907918820dc403b85df271601cc15b875501321cb46cc407398820dc49c586bb0e9e417c182818b00e502463ae81151fe64592038c025006201c401780fb0122037c1218c27047e04360a980a681bf08841a78243047a168c02a85df0352060c679935f011e04341d08d1d0566191432786530e861f7458286e7004606242fb80df0ac61d82086c1830352177c11e80f30e9e1d340858cfb0efe0b0c97292bc8123009407d8243006201c40178091057e04340b980a681f700c41d38071804a048412180fb085200c4311834f026232b4224814f271604cc3ac807102721c543a7873102520bbc3c98a5d0dba161c0a9c39714dd04e61d9810323a2479c0d94071995a176c35e8d1d0c9e194c3a1833f0e2a1cc417780050882484c43f86b100e229ba099c429004a11240a7806f271632b40f9824312c630545398397034604cc3b583b30206222410e802504860d3c35e85891a3a40542ce41338e2a1cc440f82ee826303ec11d8030824303ec06c803081f710a40188025069e0abc009856d01f608f4121804d0e62089c3b583b308c61034207841107a20c346408121202a169c68e86bd23a103ee01880250262004c08781330462091c09c815301f6056e0838a11038a2c4c1f18b2482a7004c2148623069e1d640a9948907d22c4c6c690fb22c21b7438a839103f6032c18982c921be35b459885cf08cd03ee00982af02b620cc83780fb1689056e3ef919b1036312461e854108fa028c87741398026188c4f4875907d22652099c013055e0d3c09986bd0fb234740838a110e8635b438a8341162504ce2eb80130c4604cc3ac815307d2265459881e90b9e1f7c2aa93b707ae4b6441b87150e6e16845be8b1a826727a417480f927ea01fa098c03102621104002413185d210fc00241158eba07ac12180f3069e1e4c18780cb0572247494987150f6a0eb43f99104814f237405383590e2a0eb2086c09104861d941d5871506b21fe461340af9aee02ba075cabb15c2195c56240d5876605b41d6405795762a0c5708ac507ee2ac2018cadd130e015c012834f006203540da844b0e9251d430a87450f3a)) (q (ReplayFast.packedGroup 6 0x177c61281730862019c0188063010e08bc4208541027a156c07a807100fe01cc2b7406781ca19948b3806701ea01c403980a10a8201fc5a140a1a2ce08bc0b08023013a0b1c1514073a2ce185c3ac8073000a23a4598873f1f7a05ac59b40738c2e0fa2038c21f16890186020804d004a0d4c23184470bbe3094038806115b901c601283530062234c031c18b030a06340118cf9058e0c348688313048e40547f6902d00e10186020804d03160614012835308c6111c2ef8c2508620394332916700ce03d45728061150e235c55f8acf1f7a1cfc0d285cf15ae12542f44061950a00143ac89b8809b01341578c5f004a0d4c2ef8c2508c6111c02682af00c2060c630885105de01040b98431025221fc35880a10062189c0318b2f025222143e3887f0eb218b430e856703ca1e8c26e8bf91082008c67c885300e5028644287c701ca459c03380f5000a2cf40f2936c80cf0394054815680c301dc026cadd15c600941a980410bbe3094231804d03062144177861115ca111c21880610062189c03180b70a824cfc1178fbd1a75018e11e910d0b0216dc0438b2119f2214c186944f049e4252030c02506a6177c6128463009a060c428880d05de18445728447086203943329167019a02dc2a08005045e06940118853058e1d8405a85fb23f1013656e8ae305de17243088567004a0d4c2318447008205cc2188ae5009a189c03080cd016e0014909923d10fe1ac42be8669095501863e685330bbe027c11680a1221a2c0c0d386b900924c2c031404d804a0d4c02082ef15ca172430887cd0a66159c23184470bbe309421880e5016e15040b0815d013a0a8c4ce8119059201342498005247a0332026c22f03aa467c44f90de808300941a98463086201042eb804d00ce05c401780d9047a0494398884b0b1e0ebc1d9909702fe01840f38c6082ff15b43a289750796132a0b8c067009a00941a9846315ba10c4069cae30c2a0292033c067009b0104012835308c610c4223804d01a62b7406c87310766090c073ca6f18be318409488850f8e0d3496280e681a70104026802506a6118c223843102e205fc01580d283fb29e489d8b46805700ac0edc1f9168905fe0bf810703b607e650885d10859076e0838113164a190c58b417f94ea44ec58a86431645025e083811306822c5a026c02506a6175c026921913ba075c0ed8c25012e027c0d3803100da21c42c7872d02fe018a0b8c02506a6118c223817103df2b944fe81cd950a05ee01a800482e300941a98463088e01042eb804d243227740eb81db184a025c04f8c67034e00c403690d110e22a5c163858f26aa09da06fc2ef004a0d4c231843101be05c40bd8c5f0c3a309c3ea87c114de4b1459e4171804a0d4c231813188622b7406fc2ef005e184406f80a5814a0732020c131008200941a98463086205c40f041e7857e1f543e0887f229e0d320f0c2ef15ba06e60bd8c27167a1fa4537417b85de29cc013807482e30094098804105de0d4c231802f01be10c40e686110149054e2b981b106d230da098c04100cd037e1778611005e2b241f880cfa4a22b9a045cacb14024b0455b4067804a0d4c23190b9089d0106177802506a6118c2188447008200c43138067019e037c045830118be04c40a98129110a1f1c922834c8117009408d802d15a205c404540df804a0d4c231824315b6037c1d9836d081e104406d874f15da4b9c3e84171838205c4572408b805a10f404583f082e3097c0b889f303c22aba0b8c03513f9033e033802506a60104313803108c6111c17784310bbe060ca158851218a075c2d48c250336170403680b115ba318462f862d08621d640948b3d03ca033a094d2130009033e11e843110fe221459987c709ba084444580f5061a0c4c420824f10a64252058c11b005a2b4457280b115c602de17785c90eb207bc95240b18a824cfc11785ab2215019e01283530082189c0188463088e019c02d82ef055e0a7a050c5db01421af415a8129209647fa046c9fd04020f9c1f28aaa80cf00941a984630bbe48644ee81d703b630940d3806d21a20b1c20a841315da442a020c02506a6118c22382ef0862046c072808d0082033c52e80df00ce0fc462f808b85de00b405b4067804a03941a98a9d05de019c1808131011629bc058817b02b20a14716415394e6305424f8b8c826301d45078b1f01cf086457b408b860229bc04592c480cf0bbc30d802506a6046c01681c113fa2abc419906f019a019c58393c080cf019c1f2800481bf090c8488ada819f0104046802506a603948b38463088e10c408d85df0306214490c90c503ae30940cd80a901ea050c117910b10a63ef416387610bf6108c1ac80cf15c600b462f40cf819e033459e40cf819e2b740f282110f92221c630875924261ddc37f8c06819f00b45728005016b1cfc87a888121ca0f1c1308a9681530394420910b10a60b1c9dd4041811a0094072835308c6111c1778431012e297405a80410152055a05ac0b5019b0abc5424041804a0bbc1a9808d012e2974231844708620104054c0a90242054c15780b78c222b9c9368abe815303d405440ab940203dc4f940a985de186c02d82af13fa037c557404180820094072835302ba1564012835308c61c1c223805b055e02a415081311565016e06c8adc8083025c01280e506a6) (ReplayFast.packedGroup 6 0x3948b38225009e090c3c98203061a1b8c1638041075a0eac398804c809f0094112806902b2013c3ac806d04322c7a036c1e500d901a60348a0e80db17940024069948e458c5394067802e00dc01280e50056089401782af0ada175c092873109e2189441481bf098e05cc034806700da29d42e8809719ca026a034c23d004a0d4c8b382430f261dac9e9830d09fe353a033c025044a041c0418b4515262e5c0e5401795ba0094015822500ca2b8c30a8025005600dc1a980e522ce08941ae89fd0ba24cac41a86b1002e090c3c9830d0dc60b1c02083ad0a8a04b2020c24306de0db49738350802f174400b81cd15c900de01b83a715ba00940158037074e08940324037808203640208037004a0d4c07291670056089415784f10c4a019c03785d1210e20dc3d8806900e605e40e38097088e01e439380af16be1d24133819b2342062204bc06d237a2c8a034c02b004a089402082af0c4a00dc033806f09e203941a98097088e01e438a872700d21b740574097804a0894083808d8ba2119a037ca75055e041c0898a0b0eb2173c5d283d90e2a111c03c406788fa15746a3404195ba00940158037044a01044fe8ae30ba2189427885d7004a0d4c07291670c2a4cac41a909d00ce111c03c87150e9e1c9c29680af0dba2d7c3b487490eae02e44344067950a174499588370f6220cc837817b15822adc0b1843f23922b649e0806f0ab22012020c025005608941778041206d00de012802b044a00dc1d38add00cb012430a8ae2809301242e88639106641bc0e2404993ea27b49288a00806f00dc02488290c4a0094015822509e2175c2b6835301ca459c0328745088e044403c8715117a0c5c13286dd00ce0364012822506a601a453a8073011a2e4c8de8afa811b0cbc03fc19b269101ce5fa91bd162901a630b8025044a041c04b87590ed221dc41d90871a5e4caa032c03701b200dc0248025005608940328a75210e20cc837806915264b1457d406d98362d1c21f81fc80cb00dc024802500560894083815b00ca17440368069804a0d4c0729167044a116c034406d95260aaa034c5d70ada01a43a78145027e05da034c8290c4a13c42eb856d21b2131c97b81510f3205a4300873520bd01960128225142100de0248625004a00ac112835301ca0194223811100f21c5445e83170dba2b8c56e861515ca1d643b48877107600da033c47d0e790196180808d03810126012802b044a01dc1778041206e2ac454a89fb15be2a0c38f83e702fa4452020c2ef00ca2b8a018c1e700d100ae033823d00920104012835308c600ac22787450062090c8c880df0ada175c0c3873112ea1e9408583ad0d6e0dac1e483cd056211bc03691230cc20b2c186405d81ca4af4038815d26460b8439884c6806300941a984630056113c0338049008205cc218803101be1cc4085805d005e212c62f8069184e211459e406994e618bc5a0405d95ba25d40c781870bae08f4034805d0022007406d84cf017e0304a278cc10c1e029456480cf150d01a61d8860f026d01763a28c7f0d6a218c43486590e0a074a018c02506a6118c015844f00ce08f40248041086203948b3803103c200bc09840318e8a15b42eb818f0e6213c4312882912ea131c2c486bf1a7e193c328869902c2055c3b381b709fa1e2a015c067047a0124020802506a6118c223805d006200ac1018243009a175c0c3807e809b4c840c98889256615cc039402b80560134012835308c6111c024843101cd00ae012835300ba00c40268463088e019c11e8049008205cc21882af0bae061c398802b048601a2015c02b01410176026802506a6118c2238067047a0124020843101ca02a4073820304860c3420683ad0ea21d3c39887d1056634740c9805d0ae61f72054c02501ca01341a98463088e019c024804102e610c415787312136020c050ca7522762c8c04dd12d15f5020e08381da80ff1cc4034c76b07a2103480a830d1a3a036c3a6806903022f9a039c23d04861dac3a8874f1419019e024802506a6118c2188067074e034c56e4071992e0c5a033c04d01b20134012835308c6111c024843100ce29d4843913b106e2c540418b2280cf041c0fc815a809b2b74024802506a6118c22381ee809301040338185031a15b42ba804d0bbe0094612835308c60b642278745240a06b491988e319da01b4a08815d00e213b431288290ab20124383832f05c2131c6c18c370e1234b423d8ce680e300941a9855f0c6230dc04d876324c5019e0128353009a019c01780d910a2060c11e82ef0bbe01042318431089e1d149029233107a238c6308c5f0c3a05cc0388c39188611d440e882510421fcc3de8875066e309a038cc25004601b40d6880d047a139c03892bd02861d8c08185f7186d01c63ac8d3b0a82156461c8b3d01fe313a033cadd00ce01340208ae514b62b8c0128851030608f417785df184a0d4c2318431089e20343a29205035a48cc41e88e300de01b401180710a8234ec95e8fbd0ec630dc06185430bee4872038c23d107a06b490287450bbe20342e48611184a05cc5ae92a5106620d441b85a10fe61ac440792a90e2a1d5435382fd097e0f6c5618a81073a0722033c04d004a0d4c2318021089d018e5728a5b15c6018664c8ab2809b0104026818d00c203640c58185031a00941a98463088e))) (q (q (ReplayFast.packedGroup 6 0x175c2b68615002e2d145898b0900961c543aa8305093a1a6c0b9804d1662013c41a87b7213a43ec36f803127f62d8c4ca404f805e111c3a281ad07ba175c3aa869b0fbe06bc4ca8b3527f600c2026c1ad0e8a005c4718d6d06ae0ce457c404b802e2c24017844718820d640d685d70e8a15b430a9161009621dc11c883b15f24fec4ca80fd26762cdc8bb8b30809718548b0887710ea20ec3f0839502e6444c1128639233626542e783c51a7a2cc2023c1ad276a466c2e78c3d11c639bc9f189e8808328445898b09210e0d0441a8715025e33f201ec1e5004a185401e9087060e20d45f987b7213a04bc0ff916117ae2f8201ec1e5005e111c01286150c5229dc3ac937714c6189403c871502ca45840d58ba512f221bc06585930b9e17cc52f84dd0fad00de5428037004a175c30a8ae5088a20445728445002e2a9c3a28755007a261c09b8347088e146a01ecab3002e2a9c0d6822527f60bf483b8a9707ba08e41a2845908aa3c9201bca850c2a27f45728137155e111422388330a362a8c837832b278100c64148c7680534edc57240258bae1d142b6873112ea042c0128633089606d43be945b07ba17141b4806b015a09ec45d83b3031e3542012c1bf005e2e140324019802601cc51e40178032005c1028add003300a400c8017085203cc01283530c66088c225839b036a42fca33947525ae35c431e800f28b618140b784d325ce1d146b6824508c900a600b8429005200bc03240298032005c21480f3004a089447190b900421154620880704b500660148c5f0052005c10280290032005c21480f3004a2b8455d8ac51562233446784db229e27ec43f8037213a011a014c017004a006408d809501e62acc00280250032046c04a8031007a00a426d89fc805300941a9802916e600646b580170236025411188d9049100a600b8429004a006408d8095062200f41ad80310082136c8a789ef110209841f08028808300940278018807b005c0128019023602542148ac68063005c01280190236025421480f3158e41cc2d1853506ea319c22880848033006400b842901e6081402b4019802e10a401780f31566005c214802f0219005e012801700c6005c0128353093600642248031007a10c4225804d00963184094887f00822b74026c061002e00941a98223093600642248031007a10c4225811b012a017402689fd000a17443ac86150e7e08649528541152e017c0ae404d804a005c24d835300321124018803d08960132030c017004a0184031cc5f023602545714061804a005c24d8449089610c41a98019006200f4026806100c604a443f80670083212c020406780c22b72031cc6100c3009400b849b0892112c1a98019006200f407080db009a046c04a805d13fa00142e887590c2a009424d811b012a00f41a982231ad610c422492130e7e086443f92a50d6215045638a970486018439883b301aa448c973810480c3090c012849b1ad6112c22482ef0ace1f4c24981150a8a1d2c3a893b1063901760128017009f046c04a8ae4809b0e9c0268ae4807b00946b585a3007a32949818cd680631934118865b14f9006600b81b3002e00941a982230936039401e843108961124018804b0032049402e82430602188c0274019804a005c24d844908960d4c072803d0062012c21882ef0032186c1218301009f29bc630812910fe22043ea90e517ee0ab45b5404b82be0e9c075403d804a0d4c8b3849b1ad611248398ca5271a14d4a088cd6806300941a980e522ce005c111849b1ad6112c224811b012a00c401b804b024a00f402e404b804a005c24d8d6b06a603948b38031006e18942eb811b012a112c2248377009601364fe8ac71566136c002404b826604e40b688b9159500de8398185194900c601280170936046c04a835301ca459c225844905de00c401b8019007b090c57289fd000a086454b403781161d644fe8ab302fa0182018c025002e126c08d80951ad61124839938d02e6018a015c00504322e2200bc03718be00f401b8017004a00ac0188225074e2cf4425802506a6266c53792c50f823184020c7d5184d00f601b8c5f006e2cf4018803d00560094112803714de067c6308759075201b46278025088e0d9c34791892236181c681922a807b00c406c8037806e2d0c01e8031005600941128037237a29d201ecc65006f00c4157802f004a00ac1128107006e00f40df808c807b00c401b9087106a42743db8833005e00940158225020e0abc00b835306ba00f422380410eb22c4c59a834102f24ac42a5871503f62cdc36e8789019618c40578af900fe02b2020c107168900f684388370f6217440ad811f22e6066201bc031004a00ac1128107142100c656e8ae3004a00ac11289fd15ca2a142e8932b106641bc2228aa327820cac46d401780ce317c0158037002e019c01e8031004a266c11e8225008215b4092897502e6116c61388dd014e0d6413d83d48083266c0dc82ee806300944cd8623044a0d4c034804f0062090c1cb401980e200649918796807b019c62f80170c460094015803706ba019c1a980e522ce0894020844725160d9c0df90ab0d1e0bbc0db81b1058e008c126811d075a0eac36e87150e9e05cc01e804b25c2026452e85590a8a161c40e875920de29cc03a82d718a10106012802b006e0d74033801706a6) (ReplayFast.packedGroup 6 0x20c32d82310c9a003403a80791e660b8c3748cfe801b003c11a82370836197c32d8231003e003400d82330c9a01fc50c826912460edc1de40858c9a4daa041c0170092196c11a82310c9a1164374856a80ff08d411b8233264d01e603a8073046a08dc20d823107ea286203ac073046a08c411b8f951e320e047cd407397d601be559801316262fc45598019000a458c5f9406d801e08d4421406b846601a41354015802a022400881d680d3089400b83551542027400880690b4e34ac9ed4011801e00440034069856a4f7415840558442003c0d48cad002e0124839817300d203cc67982ef0b9201b49c680c5158e0aec572806b130e01541a383571f1101b646c810b11aa1c542bf4069803201a4559406b801e32b400c88d1158e001456684370e7e173c0348ab3271a2b8c4c38555005101a6656801703520314563804920e600141bf835b06ea10bca07401d88ba01b2007c017003a196432580690dd64c7c035800e80db005c024845f053501a603480870cb2194c2ac821480d708bc03481471081003e16980170092003c3258063059e03cc12e406991a6043c009895c80c722b4189804880bf017c024405d862a3d74024405989ca423c28a404d835a44aa024cbc1178e2a9c0098b09178a048c553403d87c64b3a01bc1b50896086a014c6151a4d00962ef93fa803300640178036803300a4223804900321644012835d0ee1009600c8367004a0eb45718731055d00660128ae3005200940ec803d003229d48438179106a1edc2708b428093009401e8ae3055e012400b804d0bae1fb2024c0250052076401e804915c6005c5e2844708ba118402680590d0e3ba202cc01904723a0a024c03d009201363a28447002e0d9c92a868f231219d40df89110ffa054c12c836280931d1400b80250092095c45985d7029d012601e8017004a00a40ec804d08be2b8c5e2801900922bec2438a24809308e40248f38809b009400b8bc5009a0164157404d956a013454c4059888e009401481d9002e2f1402c8b1516aa28f40f28d39210e1d3c41a80790f6e189447040598c2e013457d8a2503ca3f2a026c2391d0201261f38a74807b00a40d682250cce00a4012803d002e2f1400b822500b221b40d684470e8a460425680ad07ba05540a585f50bfe322c43387f708ba2e0201ec029044a111c231801700b221b40d68025178a1d146208067081215b4223846318b6100c00b804d193a04d44324029888e00a41b380f30d1e005c8c491d5007a089c1df84630e2a428c1d581730d6604b201ec0170052475401284470d1e46249f78367223603cc68186070a7e01f415782ef15ce262456b861101f900a60148037804a2b8a014c025002e2f1401b8029004a004c11382af002e3b6c2eb8bf1007a012c03186250a4236b201ecccf0ada43a434f8e8311fe16141c091db1da2017418f403788ba005c0128bc5002600a411382af0e8a175c0248037232622cc025806327b60974312858f007e14843a784d71a6e369c6d98db109aa04aa01bc2270bae15b400b80370b7a043c01e85bd088e1d1483c85d728ea005c03c874f0a5a21a442983a31345012615785d70026089c2238017004a2f142b68527006e16f45c78d390e9e01e401ec5fb0c4a359c51740378e8a089c223945b0806316c0268409193a00da014c025002e2f1422381ad055e1d141ee8029007a11841578017004a2f1401487450bb2012403487d90f364c62034c3f318ca079430b89e7145a30ea024cbc50fda2fc45c782391e4a0d2c4f3403d888e176400b846324660a941ab4029888e06b43a283dd1882316c204845f0e8a17642b68017246622a40d6803d08ba3272012c029002e00941578aa68053012422581b50052088c00b81d9085e4ce40f8806b0e721bc409d874507ba1244034406b802e00a4457804980d6015c01282af0c2a0122035c447004a0bbc2e48615002e40dc41a86b100d60d9c3479189022e42342a2406580ca2ada02bc025055e00a40368225002e10bc0d682ef0b921d142ef8667218a46040b9806f08b2015c3aa87150afe2b9202bcc8700ae01c66258679167501be0d690c50bbe1d1462083dd1b060bf4871406d805208940128b86805300941578017154e00941578029002e10bc4c38ae5158e10ec1a3849680d30f4c10d4065a06e4134034402980ca009417782af002e475401440658c2a01b4113802505de17240359037106a1ac419082af00c901b6012806b055e18542dc813680d7009417782af005340dc41a909d15661c7c0144069a76e1c7c5594067888e117c2564063863203ba030d02f05a5017e6c287db0ad5017620c8417135d015e58e856a809f420418d404d88be316c453404ba3261fba023c1ed063d00f600b803d085d01063129380807b117462d8403114e00de3d78c8110c9009600b8025006e18cc009844b0f3a06d455389fd15ca17443ac828f015a112c3a281b507ba1e7431985d7002e1d5403c88bb093a0a9c2fd8625217a519c6b386ed08be361201bc025002e00dc0238041007a07940918b9b060e28ca020c047004a00dc0178447002e0102023c037002e012c0238123178d011e01784470e8a013438a830502e613843db88350246011a026c7450246011c41a87b7127a1eac0b9817513d1012e0128037005e111c3a281ad07ba)) (q (ReplayFast.packedGroup 6 0x17042d8917880870dfc06c401f802e14aa008c01b002e2274024400b801e16f42db860d1ab2031c02e400381e6005c02483df08ba117c22a8003002243543a786cf011a010c00583090e1a007c00c90a701b20162005c043002e004486a86cf07be1d3c001845508be117400080f30016006406c93cb21720184177400b802e215402480f3003e3f640058379008e0f02021c017002243543678003000203cc021919306121344003404388be005c021404b8bbe1d52023c8790106022a021c1ed0091004600b80110006117c000804901e6011c0218006808f003c00b842f0022000c22a845f08ba312c1ef8001009203cc00686dd0096011c8c98fd90d0a0c24043800b20be13449ea82ef00c200643088379084a21e404581f302fa09cc05589ec80c32b8456f827f13f5011e0258017085e0044001845508be1174024870d008e0064853805995c211145414047801e005c024845d00061154008870d08be312c1ef800101e6003400f8681238a4f5482f86cd0c4a347404b80471525007e348801f00fe0e441c7902d00ea0184721404b802e0044001845f0002012407980430141011e13a826d02ed010e31285d70096011a01ccae515ba2a1400c89b08023115422f8017000203cc36e82f90d9e47143748829085e101405082ef000e0cc40ca8cad095a2a14572800515ba2b8c30880f6800f0bbc05080f3024201945584003995603cc95180010a22142c22f845d002e001c8e290d50dd2198c001800109da005c02480111d8639f47628ebd0072398c7fb838d013100e61c980991d8d004600084ed002e0124079801100860b6c75880391f460e4c039403985b60a2c01c8e591cb60e4c04c403980720e3404c82410dde3ee2021c017009203cc74080731c560e4455e40118022392c7ab8f3d072201ca008c2db1f3a395c1c680728007005c00386e921aa471407992a300021444280850b0a26115422f845d09da312c024866b085e0044300860b081220a498589a9032a1c3c0b492d1095a199c2ef82710eaa077c0bb85bf0bde14e43698a930086016416d80031f5501667a98f0d067a3852001c2db00723eb47d780031f65010e4a08f271fca3f9c7f18099103100460078017085e19ac02180f325460004289845f08ba00340518010800f03cc95180010a22142c289845f08ba13b400b8c4b07be191c36486cb00b210bc03b866d0e9e4f54a03800719b234446878d151a2600e40014077801e1b2c000851308be005c22e80f325460164217800d014601dc021866b00234c54640801110a501de07992a30a221344177809b1902101c198807708aa117c0798ab100322aac28d8ebb076e4ffa04dcd0d1a2e32da02cc017085e03cc95180010a22117c22e80170092026c05180590ada22c433582ef05b60b0202cc00f0d96000428985110a16005c079800d00b202f420381f5014a010c0c89314814b03cc951833100e5028e00b8c9d00910286157820481371b2c32380010a22144c22a845f002e312c1ef80f30cda4f54a0380070c06109417f801900b5026633b8039052612c4969943c800f003c0218625001a336c98a80bd000d025e9718217042640e2041c3910716020a045c8ab0d5501d681683791ca6396c005838f1fb23902030c2dd1b25002636f8b428003117405380a108be025c00b80f3012a464c024800900ea1434817851d0c920184295845300320014816845501360004052808b01462c0a045c0c90aca24fc1758dfd1be20edc6f54061802e028422f8049000201d404a81bb01e623fc00b806080eb0264177800908ba029c050845f012e005c07980952326022c024842f0a56006400280a908a6075c0518aa101de03242b28075080a10042a440a982fa0f8c1968ccb0151026622e80a70142117c04b801701e602548c98049015a10bc2958019000a0f8c0008ccb080a0264767838b1dcd02b62c785d908a501d6056881500ea15e442b40ad85be0b9443d4009802e117c079809504aa002412b8647014212a402440a7812a005c07980a70a1e117c00b804900020282054ce5f05d6366a053c00f08be028404a801701e613dc6598719007e0024162800d00161d6c0248453012e14ac00c800507c6022c22e87f108aa068c9488ae5006a1d3c15a87b325c61b7c13940a188be022c0508ee2814b005c6a284f48143005c024842f08ba117c04b8095011603cc05084f719661b0c71f840507063b5a050c017009210bc22e845f012e022c7828391070a38fc76b809b080a1b0a04dc095002e1c0407980ef01e228a486e877b079e01aa04cc6ab05d6397a04ac095012f03cc0394095812a117404580170092025c0778225114e0bec4fb81d6812b117404580170092117c14d80170092022c046845d01360254202809908be03cc86e8e2b070639fa04dc08b08ba117c00b88a70091026622e808d0116005c02483eb012a117c7404095880a025204bc08b0039025604a82fb012e026417683ed1bb502667e183811fa1025e17387ca812b179c1c3408d802e10ba045c0170dd9021e079830920323f62041cde71f7d01fe5488a9e80f301e449585470a9a310a03ccc4f0e06154c61f407599e2374a00fc36525863cba00dc30f0ad60122006c00d08be117400b8049046a08c4453865b0c9a005c374400d802e01240398235046e) (q (ReplayFast.packedGroup 6 0x2e6c292b70d9e471444683b300e5002600b80492172232c0eb8005001600dc0a4869f063e01bc62586cf00120eca008c00f0006004423088cb0016075a008c00f0006005c2ef8029002207740d68005003a01f4012c2ef006e008e15785c90c2249b4572401d8bbe07740d680050b8622cc0018063000e005c01482072326095c00e874f07fe4b8415a910f0c0e340c9f793b9074a00c4012401d802e0074024401188c6005c02485df03a2002c3a58011232600762c780268023005c024807d05de008c84992ff2101002e00b8c87007e177c459804b04ba09641cf808f0016107a001c0170bbe03cc001845f1196075c00e803f0da1003e00380170092177c014800f01e6000c22e845f08aa42e486288cb03ae00142de89c520e2359c05d803109f5003e003801701de01242ef8029001e118422d80110bba00ec02282ef03ba16dc2de81ad000a00c498e8c8103c601068c2803795ba31848b18c5e8063081c01c8443055e3182008c48501d2002c05d8420801f005c00380ef0bbe431446585a903ae16f42e090710bde00ec6b381f709ce02f405d842319021424210853900221c1c45989c50d821b6c0078258805300a40168b45005200b400b8049000e265459e8019000a0abc2ec861716861d644ab8b35006205cc5b18441291100c631290d71a7a1c540288b30805b06a400980170092001c1108cad13c2309c6308205018a10ec1a382bb28fa3e92014ca8500aa2b72013c02305dd0096690856100f2406a011c8c512260bac73990210af2409200fcc61003e001c56e8c5f088a188c537862f004e014c20e80728043111483792c514dd007e56e801598c2001c00f801514dd007e1028355003e070c59e401f967a006e00b804906aa088c17a84310892317c3ac812910fe441c6838c26802b317c0158205167a005c111844b036a00dc85f81c3028e04ec148874518961c72007c00f067d002e00788528013003c8674007844a001c1aa8017009200240de8463001614d4227400b804a001a004c00f000e02741129043034e177c04891810b5e0d54a178aa1002e01a410185a701e6092c4298023073a32cc9e9833f059a108a003c007152e089400d800919e60362004c00f000e006c01082250bb200240938b8f002e012402b800717222e0c57c4009800e2a5c005800f002e089400380150ada17646128021142e214c00486ed0082189400f870918d5002650b8021044a1764612800880430674006401f801e18942ee82250bb2309400b885300120e8c6468cd2801311540044015801e001c1128017002a021400f84270342002c02a8a94803f001c00f4015800e005400fc019171100560078017085e001c112842703520314008823110da226c4289129001216b40448ba08013002400a8007003e002c0078225002e01242ec80dd0c4a3614027886c803f089400b80490236007c040807d10da2d3c2b5401f800e2e22004c00906aa006e003800b002b001c54b400b855e2e22004c00f00120d540038225002e01241f78bb922ae17640c6866f013e05540a5842700f617040d388530e66008c64185ab07561c4402e837d0a8618940054009801e0d54112801710da00540a581d7003617640d08185246600240118853017600448fd401b844a052c0eb8197034e410a00ac225002e01241aa886d0291002600384270032036454a4007844a005c13a801b000e177c8c08c250b5e075c135816711661ab2003c225000e002400a830304ea005c01040158012005c0384009802e012400d80070296002411281488013003c00384590282024c04f815504ea089400b8049023608c484089d1198e321c08080150c8a1a2425a8c710bbe22cc0c190e3113e16fc2518543005200b400f800915ca1114058402da0523e0414390168053005c016852b1df900866258c7104f9006e22e8006802b052c5df4007801e005413a8017044a21b442882590cfe006c141809f21021a2425a86850c8e08c400384630862008444f80310a821c940a687e500c60b4c2ef88b30b7e1cdc6b282ef000a011c15785c915c600a4572404795ba2cf46308c39189e07940d286ff24dd00c60078225000e09d400b801510da214412c867f00360a0c04f808921021a1411885df030622cc88585bf0b56011c2a18030808f003c4ed4031821231f2010c01504ea005c112886d10a2096433f801b0506027c3428647000e118c1688063118603b200dc01504ea005c112886d10a2096432288b52302226a00ac225000e005c02480150036361405d82d30c8e193c05d823504ea177c612826f02ee1afc59d910d045a075c0238802802b09d41128017189600540bb82f104d9005600786ed1896435403886790d7e177c32d81df0aba47cc07181a7124a008a003c45504ea005c1fc80071a3e05dc11280f3012a0054035800f0bbe005c21780f3001a06b4264874500ce100c6774007801e03cc1128275002e0fe404a800d0006005421780490e9e008486293cb034e001c5bc82390099008600782250e9e09d400b83f9004203cc04a800d000600546428c6f009201642b684c7006203742ee81850d2e0b3c03681ce80b3005c2178cad04ea0fe402480a105de001c11c803915c61c7c7aa404d859e10144a0859b0511008613a801707f20254079804d0d361d3c0188020808f) (ReplayFast.packedGroup 5 0x4001800500122a12002c001003200140018ae50e7e110c00589fd000e261c57187590c2a0f5c9f5852919be173c17b8ad501ea411c566400b8006000400c8005006a2b92004cae315ca01544fe85d100321a82001c001003200140018009001649c453b400b806a458c53a4009800600340398001001200ba001c0010026000c0008019000a004c5a2873f210e20cc41a90b10f6e002c0b99131239d002e0009087002600640028b450e7e185c00584410731002e0008013001a01cc157800b01ae049459a400d8002004c00c8005001a00a42bb8a10801b003400082af00320014005803d001e319453b80070bb227a43d581e90f6e312441a8d3d267630f2007c03d03ca185c00591d722c61ed453a9351000e279a006c001003200140b988fd00260034001c003142100360008019000a002c01e821f001a110c0038a768017005c024400198be003c0028add0c460004613875d03d6002c1038c6100224ce4a33801501ea313c26f8c4280232b7400b800118c2309c0248c5f0c4627840198a6c801700046138c5f0eba2b7400b804900162c04537400195ba003c0028001002e475405940018002278456e800b18be005c0248b3d0f56318401087b48003003c002844703b2007c0058b3d002e012462f8add14de000462186ed0a5604bc778901d0f8211848dd83271fb9002e6308c5f002e01240058c27000e2784007800515ba1e7406886c71679002e0078005000e111c656805b01e60d9c34791890c0e446c9f78d030a7e002a007cadd002e0124102800f14de001c01689e1167a0d1c21f8496801f003c01b8b3c801f081400b804918be0ed463084410056125c00d834713c1002e4f08b3d01f231842228c0f189d000e0148207002e0124003800b0012000c0398173001e00640028025001a261c572803915c614a430a92d915aa03dc9f585cf0dba0bdc07d8acc801b06940f2820b09c2110c3da87b718ca27a4837883512ae493410487df1892315407a90471879002e00380170092081c005807d004a001400c8add18c22784613840b18bd002e03983a70456003a001c0290bbe0024039800f00320014012800b001a000a005c073000e005c02485fb0c02182c1d283a30016117422f82628017005c024869f08c2002c974805e801f010c56e4009802e16e403e80250009000e01480170092177c00780030012116c22c84471196075c0058005116600fc01b825d19e6008c1774009801e000c01480170092177c00484610016004417c83df0d0a108420d81e303ea00742dc807d000a0bbc0188040803b09741bc803f22bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31692 : (runProg 6 (evenMask 217) (s31692,get4 s31692 0) p31692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h78 h87 h92 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s31692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7697 u30 30),(R u1 Z3 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4920 u78 78) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1494,(R Z5679 u127 127),Z1494,Z1494⟩,⟨(R u109 Z2320 109),Z7025,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z164,Z3883,Z164,Z164⟩,⟨Z995,(R Z5064 u78 78),Z995,Z995⟩,⟨Z1771,Z6008,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,(R Z4350 u112 112),Z328,Z328⟩,⟨Z1133,Z5210,Z1133,Z1133⟩,⟨Z1979,Z6436,Z1979,Z1979⟩,⟨(R Z2808 u56 56),(R Z7388 u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z483,(R Z4752 u78 78),Z483,Z483⟩,⟨Z1309,(R Z5402 u127 127),Z1309,Z1309⟩,⟨Z2197,(R Z6843 u92 92),Z2197,Z2197⟩,⟨Z3322,Z7553,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7778 u30 30),(R u65 Z32 65)⟩,⟨(R u96 Z809 96),(R Z4947 u112 112),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1516,(R (R Z5728 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u45 Z2338 45),Z7125,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z186,(R Z4044 u126 126),Z186,Z186⟩,⟨Z1018,(R Z5093 u78 78),Z1018,Z1018⟩,⟨(R u107 Z1827 107),Z6096,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z7316 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,(R Z4468 u127 127),Z357,Z357⟩,⟨(R u23 Z1153 23),(R (R Z5254 u56 56) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1996,(R Z6572 u30 30),Z1996,Z1996⟩,⟨(R Z2968 u60 60),Z7423,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4792,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1343,(R (R Z5450 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u43 Z2222 43),(R Z6917 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3399,(R Z7594 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z4993,Z907,Z907⟩,⟨(R u23 Z1590 23),(R (R Z5824 u56 56) u120 120),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2496 49),Z7189,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4128 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1051,(R (R Z5137 u78 78) u127 127),Z1051,Z1051⟩,⟨Z1863,(R Z6236 u16 16),Z1863,Z1863⟩,⟨Z2681,(R Z7335 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z385,(R Z4604 u112 112),Z385,Z385⟩,⟨(R u23 Z1174 23),(R (R Z5306 u112 112) u127 127),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2049,Z6752,Z2049,Z2049⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7448 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z579,Z4838,Z579,Z579⟩,⟨Z1382,(R (R (R Z5499 u56 56) u112 112) u120 120),Z1382,Z1382⟩,⟨(R u107 Z2239 107),(R Z6937 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3462,Z7637,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z941 23),(R Z5028 u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u128 (R u96 Z1671 96) 128),(R (R (R (R Z5865 u56 56) u112 112) u120 120) u127 127),(R u128 (R u96 Z1671 96) 128),(R u128 (R u96 Z1671 96) 128)⟩,⟨(R u113 Z2521 113),(R Z7229 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z4220,Z285,Z285⟩,⟨Z1101,(R (R (R Z5186 u78 78) u112 112) u127 127),Z1101,Z1101⟩,⟨Z1913,Z6320,Z1913,Z1913⟩,⟨(R Z2757 u56 56),(R (R Z7357 u16 16) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z405,(R (R Z4704 u112 112) u126 126),Z405,Z405⟩,⟨Z1276,(R Z5358 u112 112),Z1276,Z1276⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z6783 u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u45 Z3125 45),(R Z7502 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z617 u92 92),(R (R (R Z4894 u56 56) u112 112) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1415,(R (R Z5628 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u45 Z2299 45),Z6975,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3566,(R Z7658 u30 30),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7728,(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4926,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1499,(R (R Z5689 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u109 Z2326 109),(R Z7055 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3906,Z172,Z172⟩,⟨Z999,(R (R Z5072 u78 78) u127 127),Z999,Z999⟩,⟨Z1776,Z6036,Z1776,Z1776⟩,⟨(R u113 Z2557 113),(R Z7302 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z4424,Z335,Z335⟩,⟨Z1139,(R (R Z5218 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1984,Z6462,Z1984,Z1984⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7401 u92 92),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z499,(R (R Z4766 u78 78) u126 126),Z499,Z499⟩,⟨Z1316,(R (R (R Z5408 u56 56) u112 112) u120 120),Z1316,Z1316⟩,⟨Z2202,Z6869,Z2202,Z2202⟩,⟨Z3327,(R Z7569 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7833,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4957,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1547 96),(R (R Z5745 u112 112) u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7149,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z190,Z4056,Z190,Z190⟩,⟨Z1025,(R (R Z5101 u78 78) u127 127),Z1025,Z1025⟩,⟨Z1837,Z6120,Z1837,Z1837⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7321 u16 16),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z366,(R Z4496 u112 112),Z366,Z366⟩,⟨(R u23 Z1157 23),(R (R Z5264 u56 56) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2018,Z6620,Z2018,Z2018⟩,⟨(R u124 Z2976 124),Z7428,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4798 u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1353,(R Z5463 u127 127),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R Z6921 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3418,(R Z7602 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R (R Z4998 u56 56) u120 120),Z923,Z923⟩,⟨(R u96 Z1601 96),(R (R (R Z5834 u56 56) u120 120) u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2508 113),(R Z7193 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,(R Z4166 u78 78),Z244,Z244⟩,⟨Z1077,(R (R Z5146 u78 78) u126 126),Z1077,Z1077⟩,⟨Z1876,(R Z6246 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2708 113),(R Z7339 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z390,(R (R Z4636 u56 56) u120 120),Z390,Z390⟩,⟨(R u23 Z1207 23),Z5321,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2054,(R Z6765 u16 16),Z2054,Z2054⟩,⟨(R u107 Z3045 107),(R Z7455 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4854 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1397,Z5587,Z1397,Z1397⟩,⟨(R u43 Z2243 43),Z6959,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3467,(R (R Z7643 u30 30) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z982,(R (R Z5043 u56 56) u120 120),Z982,Z982⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5965 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),Z7246,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4240 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1108,Z5195,Z1108,Z1108⟩,⟨(R u109 Z1931 109),Z6342,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7362 u16 16) u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4718 u56 56) u120 120) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1283,Z5366,Z1283,Z1283⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z3179 u64 64),Z7507,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4900 u56 56) u120 120) u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1434 u32 32),(R Z5642 u127 127),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2307 45),(R Z6983 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3578,Z7663,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R (R Z7737 u30 30) u92 92),(R u65 Z24 65)⟩,⟨Z750,(R (R Z4933 u56 56) u120 120),Z750,Z750⟩,⟨Z1505,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1505,Z1505⟩,⟨(R u45 Z2330 45),(R Z7065 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z176,Z4000,Z176,Z176⟩,⟨Z1003,(R Z5080 u78 78),Z1003,Z1003⟩,⟨Z1782,Z6052,Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z7307 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z348,Z4448,Z348,Z348⟩,⟨Z1144,(R Z5242 u112 112),Z1144,Z1144⟩,⟨Z1988,Z6472,Z1988,Z1988⟩,⟨(R u113 Z2937 113),Z7406,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4772,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1323,(R (R (R Z5414 u56 56) u120 120) u127 127),Z1323,Z1323⟩,⟨Z2206,(R Z6901 u16 16),Z2206,Z2206⟩,⟨Z3352,Z7576,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4962 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1572,(R (R Z5752 u126 126) u127 127),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7176 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z4088,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1036 u92 92),(R (R Z5122 u78 78) u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1849,Z6148,Z1849,Z1849⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7326 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4500 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1161 23),(R (R Z5281 u56 56) u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2032,Z6676,Z2032,Z2032⟩,⟨(R u124 Z2988 124),(R Z7434 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4808 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1357 u92 92),(R Z5480 u127 127),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2230 107),(R Z6926 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3434,Z7608,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z928,Z5004,Z928,Z928⟩,⟨(R u96 Z1653 96),(R (R Z5846 u112 112) u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2512 113),Z7216,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,(R (R (R Z4174 u56 56) u78 78) u120 120),Z261,Z261⟩,⟨(R Z1090 u87 87),(R Z5166 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1884,(R Z6276 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z394,(R Z4676 u112 112),Z394,Z394⟩,⟨Z1239,(R Z5347 u112 112),Z1239,Z1239⟩,⟨Z2062,(R (R Z6769 u16 16) u92 92),Z2062,Z2062⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7464,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z596,Z4870,Z596,Z596⟩,⟨Z1403,(R (R Z5594 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u43 Z2249 43),Z6963,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3496,(R Z7648 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,⟨Z986,(R (R Z5049 u112 112) u126 126),Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5976,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7257 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4266,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1124,Z5200,Z1124,Z1124⟩,⟨Z1949,(R Z6368 u30 30),Z1949,Z1949⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7366 u16 16) u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z455,(R Z4733 u78 78),Z455,Z455⟩,⟨Z1292,(R Z5372 u127 127),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6812,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7513 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4906 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R (R Z5648 u56 56) u120 120) u126 126),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u45 Z2311 45),(R Z6995 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3585,Z7673,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7756 u92 92),(R u65 Z28 65)⟩,⟨Z774,Z4940,Z774,Z774⟩,⟨Z1510,(R (R (R Z5704 u56 56) u120 120) u127 127),Z1510,Z1510⟩,⟨(R u45 Z2334 45),Z7092,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z181,Z4008,Z181,Z181⟩,⟨Z1007,(R (R Z5086 u78 78) u126 126),Z1007,Z1007⟩,⟨Z1807,Z6072,Z1807,Z1807⟩,⟨(R u113 Z2604 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4455 u56 56) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1149 23),Z5247,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1992,(R Z6500 u30 30),Z1992,Z1992⟩,⟨Z2953,(R Z7414 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R Z511 u78 78),(R Z4783 u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1339,(R (R Z5439 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u43 Z2214 43),Z6906,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3378,Z7586,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,(R Z4986 u112 112),Z894,Z894⟩,⟨(R u23 Z1586 23),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7180 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4116 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,(R Z5127 u78 78),Z1042,Z1042⟩,⟨Z1856,Z6220,Z1856,Z1856⟩,⟨(R u124 Z2668 124),(R Z7330 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z381,(R (R Z4538 u56 56) u120 120),Z381,Z381⟩,⟨(R u23 Z1165 23),(R (R Z5299 u56 56) u120 120),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2044,Z6725,Z2044,Z2044⟩,⟨(R u43 Z3011 43),(R (R Z7444 u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z559,(R Z4833 u112 112),Z559,Z559⟩,⟨Z1362,(R Z5489 u112 112),Z1362,Z1362⟩,⟨(R u107 Z2235 107),Z6933,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3454,Z7625,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,(R Z5011 u127 127),Z932,Z932⟩,⟨(R u128 (R u96 Z1660 96) 128),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u128 (R u96 Z1660 96) 128),(R u128 (R u96 Z1660 96) 128)⟩,⟨(R u113 Z2516 113),Z7222,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z272,(R (R Z4186 u78 78) u127 127),Z272,Z272⟩,⟨Z1095,(R (R Z5177 u78 78) u127 127),Z1095,Z1095⟩,⟨Z1888,Z6304,Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R Z7350 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z401,(R (R (R Z4693 u56 56) u112 112) u120 120),Z401,Z401⟩,⟨Z1254,Z5352,Z1254,Z1254⟩,⟨Z2079,(R Z6774 u16 16),Z2079,Z2079⟩,⟨(R u45 Z3108 45),Z7484,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z613,(R (R Z4879 u56 56) u120 120),Z613,Z613⟩,⟨(R Z1409 u92 92),(R (R Z5604 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2272 107),Z6971,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3546,(R Z7653 u30 30),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,⟨Z991,(R (R Z5056 u126 126) u127 127),Z991,Z991⟩,⟨Z1755,(R Z5992 u92 92),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z7293 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4308 u126 126),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1128,(R (R Z5204 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1965,(R Z6416 u30 30),Z1965,Z1965⟩,⟨Z2804,(R Z7374 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z471,(R (R Z4747 u56 56) u120 120),Z471,Z471⟩,⟨Z1304,(R Z5396 u127 127),Z1304,Z1304⟩,⟨Z2175,Z6824,Z2175,Z2175⟩,⟨(R Z3236 u64 64),(R Z7526 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4915 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1490 u30 30),(R (R Z5659 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2315 109),(R Z7005 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3596,Z7685,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7701 u30 30),(R u1 Z9 1)⟩,⟨(R Z696 u30 30),Z4921,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1495,(R (R Z5683 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u109 Z2321 109),(R Z7037 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z165,Z3884,Z165,Z165⟩,⟨Z996,(R (R Z5068 u78 78) u112 112),Z996,Z996⟩,⟨Z1772,Z6012,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z330,(R (R Z4354 u56 56) u120 120),Z330,Z330⟩,⟨Z1134,Z5211,Z1134,Z1134⟩,⟨Z1981,Z6440,Z1981,Z1981⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7390 u16 16),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z488,(R Z4757 u78 78),Z488,Z488⟩,⟨Z1310,(R (R Z5404 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2199,(R Z6850 u30 30),Z2199,Z2199⟩,⟨Z3324,Z7554,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7783 u30 30),(R u65 Z34 65)⟩,⟨(R u96 Z811 96),(R (R Z4948 u56 56) u120 120),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1517,(R (R Z5734 u56 56) u120 120),Z1517,Z1517⟩,⟨(R u45 Z2339 45),(R (R Z7128 u30 30) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z187,(R Z4046 u127 127),Z187,Z187⟩,⟨Z1019,(R Z5095 u78 78),Z1019,Z1019⟩,⟨(R u107 Z1828 107),(R Z6108 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z7317 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4470,Z359,Z359⟩,⟨(R u23 Z1154 23),(R Z5256 u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2000,(R Z6584 u30 30),Z2000,Z2000⟩,⟨(R Z2970 u60 60),(R Z7424 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u43 Z522 43),Z4793,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1350,(R Z5453 u127 127),Z1350,Z1350⟩,⟨(R u43 Z2223 43),(R Z6918 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3401,(R Z7595 u92 92),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,Z4994,Z920,Z920⟩,⟨Z1591,(R (R (R Z5828 u56 56) u112 112) u120 120),Z1591,Z1591⟩,⟨(R u49 Z2505 49),Z7190,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4142 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1057 23),(R Z5139 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1866,(R Z6240 u16 16),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R Z7336 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,(R (R Z4606 u56 56) u120 120),Z386,Z386⟩,⟨Z1201,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1201,Z1201⟩,⟨Z2050,(R Z6755 u30 30),Z2050,Z2050⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7449 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4844 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1383,(R (R Z5502 u112 112) u127 127),Z1383,Z1383⟩,⟨(R u107 Z2240 107),Z6938,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3463,Z7639,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z960,(R (R Z5032 u56 56) u120 120),Z960,Z960⟩,⟨(R u96 (R Z1672 u92 92) 96),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u96 (R Z1672 u92 92) 96),(R u96 (R Z1672 u92 92) 96)⟩,⟨Z2522,Z7236,Z2522,Z2522⟩⟩,⟨⟨Z286,(R Z4236 u112 112),Z286,Z286⟩,⟨Z1102,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z6322,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,(R (R Z7358 u16 16) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z406,(R (R Z4708 u112 112) u127 127),Z406,Z406⟩,⟨Z1278,(R (R Z5359 u56 56) u120 120),Z1278,Z1278⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6784 u30 30),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u109 Z3150 109),(R Z7503 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z618,(R (R Z4896 u112 112) u126 126),Z618,Z618⟩,⟨Z1416,(R Z5630 u126 126),Z1416,Z1416⟩,⟨(R u45 Z2300 45),Z6978,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3572,Z7660,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7733 u30 30) u92 92),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z4928,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1501,(R Z5692 u127 127),Z1501,Z1501⟩,⟨(R u109 Z2327 109),(R Z7056 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z173,Z3976,Z173,Z173⟩,⟨Z1000,(R Z5075 u78 78),Z1000,Z1000⟩,⟨Z1777,(R Z6040 u16 16),Z1777,Z1777⟩,⟨(R u113 Z2558 113),(R Z7303 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z4434,Z341,Z341⟩,⟨Z1140,(R Z5221 u127 127),Z1140,Z1140⟩,⟨Z1985,Z6464,Z1985,Z1985⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7402 u30 30),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z500,(R (R Z4767 u78 78) u127 127),Z500,Z500⟩,⟨Z1317,(R (R Z5410 u112 112) u126 126),Z1317,Z1317⟩,⟨Z2203,Z6870,Z2203,Z2203⟩,⟨Z3328,Z7570,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4959,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1550,(R (R Z5746 u112 112) u127 127),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z191,Z4064,Z191,Z191⟩,⟨Z1027,(R Z5115 u78 78),Z1027,Z1027⟩,⟨Z1838,Z6124,Z1838,Z1838⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7322 u16 16) u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z372,(R (R Z4497 u56 56) u120 120),Z372,Z372⟩,⟨(R u23 Z1158 23),(R Z5266 u126 126),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2020,Z6640,Z2020,Z2020⟩,⟨Z2982,Z7429,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z547 107),Z4801,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1354 u92 92),Z5474,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2227 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3420,Z7605,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,(R Z5000 u126 126),Z924,Z924⟩,⟨(R u96 Z1604 96),(R (R Z5839 u56 56) u120 120),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2509 113),Z7195,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,(R Z4168 u78 78),Z247,Z247⟩,⟨Z1078,(R (R Z5147 u78 78) u127 127),Z1078,Z1078⟩,⟨Z1877,(R Z6248 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2712 113),(R Z7340 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z391,(R Z4646 u127 127),Z391,Z391⟩,⟨Z1213,(R (R Z5323 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2056,(R Z6766 u16 16),Z2056,Z2056⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7457 u30 30),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4855 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1398,Z5590,Z1398,Z1398⟩,⟨(R u43 Z2244 43),Z6960,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3489,(R Z7644 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z983 u87 87),(R Z5045 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5967 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7248 u30 30) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4246 u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1111,Z5196,Z1111,Z1111⟩,⟨Z1939,Z6352,Z1939,Z1939⟩,⟨(R Z2783 u120 120),(R (R Z7363 u16 16) u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4720 u56 56) u120 120) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1284,(R Z5368 u112 112),Z1284,Z1284⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6797 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7508,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4903 u126 126) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R (R Z5643 u56 56) u112 112) u120 120),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2308 45),Z6986,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3579,Z7664,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R (R Z7739 u30 30) u92 92),(R u65 Z25 65)⟩,⟨Z761,(R Z4935 u126 126),Z761,Z761⟩,⟨Z1506,(R (R Z5700 u112 112) u126 126),Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R Z7073 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z4002,Z178,Z178⟩,⟨Z1004,(R Z5081 u78 78),Z1004,Z1004⟩,⟨Z1784,Z6056,Z1784,Z1784⟩,⟨(R u49 Z2587 49),(R Z7308 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4452 u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1145,(R (R Z5243 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1989,Z6476,Z1989,Z1989⟩,⟨Z2942,Z7411,Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),(R Z4779 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,(R (R Z5417 u126 126) u127 127),Z1327,Z1327⟩,⟨(R u43 Z2210 43),Z6902,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3357,(R Z7578 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4965 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1583 23),(R (R Z5792 u56 56) u120 120),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7177 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1037 u92 92),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1850,Z6160,Z1850,Z1850⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7327 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4508 u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1162 23),(R Z5287 u112 112),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2038,Z6696,Z2038,Z2038⟩,⟨Z2992,(R Z7435 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4809 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1359 u92 92),(R Z5483 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2232 107),(R Z6927 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3439,Z7609,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,(R Z5007 u112 112),Z929,Z929⟩,⟨(R u96 Z1654 96),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2513 113),(R Z7217 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,(R (R (R Z4176 u56 56) u78 78) u120 120),Z262,Z262⟩,⟨(R Z1091 u87 87),(R (R (R Z5168 u56 56) u78 78) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1885,(R Z6284 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R Z7347 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z395,(R (R Z4678 u56 56) u120 120),Z395,Z395⟩,⟨(R u96 Z1241 96),(R (R Z5348 u56 56) u120 120),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2064,(R (R Z6770 u16 16) u30 30),Z2064,Z2064⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7465,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z602,(R (R Z4872 u56 56) u120 120),Z602,Z602⟩,⟨Z1404,(R Z5596 u126 126),Z1404,Z1404⟩,⟨(R u43 Z2251 43),Z6964,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3498,(R Z7649 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z150,Z3875,Z150,Z150⟩,⟨(R Z988 u87 87),(R (R Z5050 u112 112) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,Z5980,Z1731,Z1731⟩,⟨(R u49 Z2530 49),(R Z7261 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4270,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1125,Z5201,Z1125,Z1125⟩,⟨Z1955,Z6372,Z1955,Z1955⟩,⟨Z2787,(R (R Z7367 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4734,Z459,Z459⟩,⟨Z1293,Z5384,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6819 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3232 u64 64),Z7519,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4909 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,(R (R (R Z5649 u56 56) u120 120) u127 127),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z6997 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3589,Z7675,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R Z7770 u30 30),(R u65 Z29 65)⟩,⟨Z775,Z4943,Z775,Z775⟩,⟨Z1513,(R (R Z5707 u126 126) u127 127),Z1513,Z1513⟩,⟨(R u45 Z2335 45),(R Z7098 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z182,(R Z4030 u112 112),Z182,Z182⟩,⟨Z1008,(R (R Z5087 u78 78) u127 127),Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z6076,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z7312 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,(R (R Z4456 u56 56) u120 120),Z353,Z353⟩,⟨(R u23 Z1150 23),Z5250,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1993,(R (R Z6536 u30 30) u92 92),Z1993,Z1993⟩,⟨Z2963,Z7415,Z2963,Z2963⟩⟩,⟨⟨Z512,Z4787,Z512,Z512⟩,⟨Z1340,(R Z5442 u127 127),Z1340,Z1340⟩,⟨(R u43 Z2216 43),(R Z6907 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3392,(R (R Z7588 u30 30) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,(R (R Z4987 u56 56) u120 120),Z904,Z904⟩,⟨(R u23 Z1587 23),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7182 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4120 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1044 23),(R (R Z5133 u78 78) u112 112),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1858,(R Z6233 u16 16),Z1858,Z1858⟩,⟨(R u124 Z2669 124),(R Z7332 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z382,(R (R Z4540 u56 56) u120 120),Z382,Z382⟩,⟨(R u23 Z1166 23),(R Z5302 u127 127),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2046,(R Z6732 u16 16),Z2046,Z2046⟩,⟨(R u43 Z3015 43),(R Z7445 u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z565,(R (R Z4834 u56 56) u120 120),Z565,Z565⟩,⟨Z1365,(R Z5494 u112 112),Z1365,Z1365⟩,⟨(R u107 Z2236 107),Z6934,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3456,Z7628,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z933,Z5023,Z933,Z933⟩,⟨(R u128 (R u96 Z1661 96) 128),(R (R (R Z5859 u56 56) u120 120) u127 127),(R u128 (R u96 Z1661 96) 128),(R u128 (R u96 Z1661 96) 128)⟩,⟨(R u113 Z2517 113),Z7225,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,(R (R Z4188 u78 78) u127 127),Z276,Z276⟩,⟨Z1096,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1096,Z1096⟩,⟨Z1889,(R Z6312 u92 92),Z1889,Z1889⟩,⟨Z2731,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z402,(R (R (R Z4694 u56 56) u112 112) u120 120),Z402,Z402⟩,⟨Z1255,Z5355,Z1255,Z1255⟩,⟨Z2082,(R Z6775 u16 16),Z2082,Z2082⟩,⟨(R u45 Z3113 45),(R Z7492 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4881 u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1410 u92 92),(R Z5606 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6972 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3553,(R Z7654 u30 30),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨Z992,(R Z5057 u78 78),Z992,Z992⟩,⟨Z1756,(R Z5996 u30 30),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z7294 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,(R Z4310 u127 127),Z309,Z309⟩,⟨Z1129,(R Z5206 u126 126),Z1129,Z1129⟩,⟨Z1967,Z6420,Z1967,Z1967⟩,⟨(R u23 Z2805 23),(R Z7379 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z472,(R Z4749 u126 126),Z472,Z472⟩,⟨Z1305,(R Z5398 u112 112),Z1305,Z1305⟩,⟨Z2176,Z6833,Z2176,Z2176⟩,⟨Z3237,(R Z7531 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4916 u78 78) u112 112),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1491 u30 30),(R Z5661 u126 126),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2316 109),(R Z7007 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3613,(R (R Z7688 u30 30) u92 92),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7702 u30 30),(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4924,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1497,(R Z5686 u127 127),Z1497,Z1497⟩,⟨(R u109 Z2324 109),(R Z7053 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3885,Z166,Z166⟩,⟨Z997,(R (R (R Z5069 u56 56) u78 78) u120 120),Z997,Z997⟩,⟨Z1774,Z6016,Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R Z7300 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,(R (R Z4356 u56 56) u120 120),Z331,Z331⟩,⟨Z1137,Z5215,Z1137,Z1137⟩,⟨Z1982,(R Z6456 u92 92),Z1982,Z1982⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7393 u16 16),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z489,(R (R Z4763 u78 78) u112 112),Z489,Z489⟩,⟨Z1311,(R Z5406 u126 126),Z1311,Z1311⟩,⟨Z2200,Z6857,Z2200,Z2200⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3715,(R Z7792 u30 30),Z35⟩,⟨(R u96 Z820 96),(R Z4950 u126 126),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1518,(R (R Z5739 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u109 Z2360 109),(R Z7134 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z188,(R Z4048 u127 127),Z188,Z188⟩,⟨Z1021,(R (R Z5097 u78 78) u112 112),Z1021,Z1021⟩,⟨(R u107 Z1830 107),Z6112,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z7318 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z360,Z4490,Z360,Z360⟩,⟨(R u23 Z1155 23),(R Z5257 u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2002,(R Z6588 u30 30),Z2002,Z2002⟩,⟨Z2971,(R Z7425 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R u43 Z531 43),(R Z4794 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1351,(R Z5459 u112 112),Z1351,Z1351⟩,⟨(R u43 Z2224 43),(R Z6919 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3412,(R Z7597 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z4996,Z921,Z921⟩,⟨(R u23 Z1592 23),(R (R Z5830 u112 112) u126 126),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2506 113),Z7191,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4144 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1067,(R (R Z5143 u78 78) u112 112),Z1067,Z1067⟩,⟨Z1873,(R Z6242 u16 16),Z1873,Z1873⟩,⟨(R u49 Z2687 49),(R Z7337 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z388,(R (R Z4608 u56 56) u120 120),Z388,Z388⟩,⟨(R u23 Z1202 23),(R (R (R Z5309 u56 56) u120 120) u127 127),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2051,Z6758,Z2051,Z2051⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7451 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4845 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1385,Z1385⟩,⟨(R u107 Z2241 107),Z6942,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3464,Z7640,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,(R Z5035 u127 127),Z970,Z970⟩,⟨Z1678,(R (R (R (R Z5871 u56 56) u120 120) u126 126) u127 127),Z1678,Z1678⟩,⟨(R u49 Z2523 49),(R Z7238 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,(R (R Z4237 u56 56) u120 120),Z289,Z289⟩,⟨Z1105,(R (R (R (R Z5189 u56 56) u78 78) u120 120) u127 127),Z1105,Z1105⟩,⟨(R u109 Z1924 109),Z6332,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,(R (R Z7359 u16 16) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,(R Z5361 u126 126),Z1279,Z1279⟩,⟨(R (R Z2101 u112 112) u120 120),Z6787,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u109 Z3151 109),Z7504,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4897 u112 112) u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1421,(R (R Z5634 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u45 Z2301 45),Z6980,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3574,Z7661,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R (R Z7735 u30 30) u92 92),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),Z4931,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(R (R Z5694 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u109 Z2328 109),(R (R Z7059 u16 16) u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z174,(R Z3980 u78 78),Z174,Z174⟩,⟨Z1001,(R Z5076 u78 78),Z1001,Z1001⟩,⟨Z1780,Z6044,Z1780,Z1780⟩,⟨Z2574,(R Z7304 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z344,Z4436,Z344,Z344⟩,⟨Z1142,Z5235,Z1142,Z1142⟩,⟨Z1986,Z6466,Z1986,Z1986⟩,⟨(R u49 Z2902 49),Z7403,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z501,Z4768,Z501,Z501⟩,⟨Z1321,(R (R Z5411 u112 112) u127 127),Z1321,Z1321⟩,⟨Z2204,Z6871,Z2204,Z2204⟩,⟨Z3339,Z7571,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4960,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1556 96),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7174 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z192,Z4072,Z192,Z192⟩,⟨Z1028,(R Z5116 u78 78),Z1028,Z1028⟩,⟨Z1840,(R Z6136 u30 30),Z1840,Z1840⟩,⟨(R Z2651 u56 56),(R (R Z7323 u16 16) u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4498 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1159 23),(R Z5267 u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2021,Z6644,Z2021,Z2021⟩,⟨(R u124 Z2986 124),Z7430,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4804,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1355 u92 92),(R Z5476 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2228 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3432,Z7606,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R Z5001 u127 127),Z926,Z926⟩,⟨Z1610,(R Z5842 u127 127),Z1610,Z1610⟩,⟨(R u113 Z2510 113),Z7200,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z249,(R (R Z4170 u78 78) u112 112),Z249,Z249⟩,⟨Z1088,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1088,Z1088⟩,⟨Z1879,(R (R Z6256 u16 16) u92 92),Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z7341 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,(R Z4648 u127 127),Z392,Z392⟩,⟨(R (R Z1227 u32 32) u56 56),Z5340,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2058,(R Z6767 u16 16),Z2058,Z2058⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7458 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z592,(R Z4857 u126 126),Z592,Z592⟩,⟨Z1399,Z5592,Z1399,Z1399⟩,⟨(R u43 Z2246 43),(R Z6961 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3493,(R Z7646 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨(R Z984 u87 87),(R Z5046 u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5968 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7253 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z296,(R Z4248 u126 126),Z296,Z296⟩,⟨Z1114,Z5197,Z1114,Z1114⟩,⟨Z1943,Z6356,Z1943,Z1943⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7364 u16 16) u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4730 u126 126) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1286,(R (R Z5369 u56 56) u120 120),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6800,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7509,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4904 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1437 u60 60),(R (R Z5645 u112 112) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2309 45),Z6988,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3581,Z7665,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R Z7754 u92 92),(R u65 Z26 65)⟩,⟨Z772,(R Z4936 u127 127),Z772,Z772⟩,⟨Z1507,(R (R Z5701 u112 112) u127 127),Z1507,Z1507⟩,⟨(R u45 Z2332 45),Z7074,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z179,Z4004,Z179,Z179⟩,⟨Z1005,(R (R Z5083 u78 78) u112 112),Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R Z6068 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R Z7309 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4453 u56 56) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1146,(R Z5245 u126 126),Z1146,Z1146⟩,⟨Z1990,Z6484,Z1990,Z1990⟩,⟨Z2946,Z7412,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4780 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1332 u30 30),Z5435,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2212 43),Z6904,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3359,(R Z7579 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4982,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,(R (R Z5798 u56 56) u120 120),Z1584,Z1584⟩,⟨(R Z2456 u64 64),(R (R Z7178 u16 16) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z218,(R Z4104 u112 112),Z218,Z218⟩,⟨(R Z1040 u92 92),(R (R Z5125 u78 78) u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1851,Z6174,Z1851,Z1851⟩,⟨(R u124 Z2662 124),(R Z7328 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4536 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1163 23),(R (R Z5288 u56 56) u120 120),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2041,Z6714,Z2041,Z2041⟩,⟨(R Z2997 u126 126),Z7440,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4826,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1360,(R (R Z5484 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z6928 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3451,Z7610,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,(R (R Z5008 u56 56) u120 120),Z930,Z930⟩,⟨(R u128 (R u96 Z1655 96) 128),(R (R (R Z5849 u56 56) u120 120) u127 127),(R u128 (R u96 Z1655 96) 128),(R u128 (R u96 Z1655 96) 128)⟩,⟨(R u113 Z2514 113),(R Z7218 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,(R (R Z4182 u78 78) u126 126),Z263,Z263⟩,⟨Z1093,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1093,Z1093⟩,⟨Z1886,Z6296,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R Z7348 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z398,(R (R Z4680 u56 56) u120 120),Z398,Z398⟩,⟨(R u96 Z1244 96),(R Z5350 u126 126),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2067,(R Z6771 u16 16),Z2067,Z2067⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7466,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z606,(R Z4875 u127 127),Z606,Z606⟩,⟨(R Z1407 u92 92),(R Z5597 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2270 107),Z6967,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3517,(R Z7650 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z152,Z3876,Z152,Z152⟩,⟨Z989,(R (R (R Z5052 u56 56) u120 120) u126 126),Z989,Z989⟩,⟨Z1742,Z5982,Z1742,Z1742⟩,⟨(R u49 Z2531 49),(R Z7262 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,(R (R Z4300 u56 56) u120 120),Z300,Z300⟩,⟨Z1126,Z5202,Z1126,Z1126⟩,⟨Z1959,Z6404,Z1959,Z1959⟩,⟨Z2801,(R (R Z7368 u16 16) u30 30),Z2801,Z2801⟩⟩,⟨⟨Z460,Z4745,Z460,Z460⟩,⟨Z1301,(R (R Z5393 u56 56) u120 120),Z1301,Z1301⟩,⟨Z2155,Z6821,Z2155,Z2155⟩,⟨(R Z3234 u64 64),(R (R Z7522 u30 30) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4910 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R (R Z5652 u126 126) u127 127),Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R Z7002 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3591,Z7676,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,(R Z7772 u30 30),(R u65 Z30 65)⟩,⟨Z776,Z4945,Z776,Z776⟩,⟨Z1514,(R (R Z5721 u56 56) u120 120),Z1514,Z1514⟩,⟨(R u45 Z2336 45),(R Z7109 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z184,(R Z4032 u112 112),Z184,Z184⟩,⟨Z1009,(R Z5090 u78 78),Z1009,Z1009⟩,⟨(R u107 Z1818 107),Z6084,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z7314 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,(R Z4464 u126 126),Z354,Z354⟩,⟨(R u23 Z1151 23),Z5251,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1994,(R Z6540 u92 92),Z1994,Z1994⟩,⟨Z2964,Z7419,Z2964,Z2964⟩⟩,⟨⟨(R u43 Z516 43),Z4788,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1341,Z5445,Z1341,Z1341⟩,⟨(R u43 Z2217 43),(R Z6908 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3393,(R Z7590 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,(R Z4989 u126 126),Z905,Z905⟩,⟨Z1588,(R (R (R Z5813 u56 56) u120 120) u127 127),Z1588,Z1588⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7183 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4124 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1045 23),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1859,(R Z6234 u16 16),Z1859,Z1859⟩,⟨(R u124 Z2674 124),(R (R Z7333 u16 16) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z383,(R Z4548 u126 126),Z383,Z383⟩,⟨(R u23 Z1167 23),(R (R (R Z5303 u56 56) u112 112) u120 120),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2047,Z6742,Z2047,Z2047⟩,⟨(R u43 Z3016 43),(R Z7446 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z568,(R Z4836 u126 126),Z568,Z568⟩,⟨Z1371,(R (R Z5495 u56 56) u120 120),Z1371,Z1371⟩,⟨(R u107 Z2237 107),Z6935,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3458,Z7630,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,(R Z5024 u112 112),Z934,Z934⟩,⟨(R u128 (R u96 Z1666 96) 128),(R (R Z5862 u126 126) u127 127),(R u128 (R u96 Z1666 96) 128),(R u128 (R u96 Z1666 96) 128)⟩,⟨(R u113 Z2518 113),Z7227,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,Z4196,Z277,Z277⟩,⟨Z1098,(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),Z1098,Z1098⟩,⟨Z1890,(R Z6314 u30 30),Z1890,Z1890⟩,⟨Z2734,(R (R Z7354 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z403,(R (R (R Z4696 u56 56) u112 112) u120 120),Z403,Z403⟩,⟨Z1270,Z5356,Z1270,Z1270⟩,⟨Z2088,(R Z6777 u16 16),Z2088,Z2088⟩,⟨(R u45 Z3115 45),Z7493,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4885 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1411 u92 92),(R Z5607 u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6973 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3555,(R Z7656 u30 30),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨Z993,(R Z5058 u78 78),Z993,Z993⟩,⟨Z1768,Z6000,Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z7295 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4312 u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1131,(R Z5207 u127 127),Z1131,Z1131⟩,⟨Z1970,Z6428,Z1970,Z1970⟩,⟨(R u23 Z2806 23),(R Z7384 u16 16),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z475,(R Z4750 u127 127),Z475,Z475⟩,⟨Z1306,(R (R Z5399 u56 56) u120 120),Z1306,Z1306⟩,⟨Z2177,(R (R Z6839 u30 30) u92 92),Z2177,Z2177⟩,⟨Z3317,(R Z7536 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1492,(R Z5662 u127 127),Z1492,Z1492⟩,⟨(R u109 Z2317 109),Z7010,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3620,(R Z7693 u92 92),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7703 u30 30),(R u65 Z19 65)⟩,⟨Z724,Z4925,Z724,Z724⟩,⟨Z1498,(R Z5688 u112 112),Z1498,Z1498⟩,⟨(R u109 Z2325 109),(R Z7054 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z167,Z3886,Z167,Z167⟩,⟨Z998,(R (R Z5071 u78 78) u126 126),Z998,Z998⟩,⟨Z1775,Z6032,Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R Z7301 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z333,Z4422,Z333,Z333⟩,⟨Z1138,(R Z5217 u112 112),Z1138,Z1138⟩,⟨Z1983,(R Z6460 u30 30),Z1983,Z1983⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7399,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z495,(R (R (R Z4764 u56 56) u78 78) u120 120),Z495,Z495⟩,⟨Z1315,(R Z5407 u127 127),Z1315,Z1315⟩,⟨Z2201,Z6863,Z2201,Z2201⟩,⟨Z3326,(R Z7568 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7815,(R u1 Z36 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4951 u127 127),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u96 Z1546 96),(R (R (R Z5743 u56 56) u112 112) u120 120),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7142 u30 30),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z189,(R Z4052 u78 78),Z189,Z189⟩,⟨Z1022,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1022,Z1022⟩,⟨Z1833,Z6116,Z1833,Z1833⟩,⟨Z2628,(R Z7320 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z365,Z4492,Z365,Z365⟩,⟨(R u23 Z1156 23),(R Z5263 u112 112),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2017,(R Z6592 u30 30),Z2017,Z2017⟩,⟨(R u124 Z2975 124),Z7426,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4797 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1352,(R (R Z5460 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u43 Z2225 43),(R Z6920 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3417,(R Z7601 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,(R Z4997 u112 112),Z922,Z922⟩,⟨(R u96 Z1599 96),(R (R (R Z5833 u56 56) u120 120) u126 126),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2507 113),(R Z7192 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4156 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1076,Z1076⟩,⟨Z1875,(R Z6244 u16 16),Z1875,Z1875⟩,⟨(R u49 Z2688 49),(R Z7338 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z389,(R Z4616 u126 126),Z389,Z389⟩,⟨(R u23 Z1204 23),(R (R Z5312 u126 126) u127 127),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2053,(R Z6764 u16 16),Z2053,Z2053⟩,⟨(R u107 Z3041 107),(R Z7453 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4848 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1386,(R (R (R Z5505 u56 56) u120 120) u127 127),Z1386,Z1386⟩,⟨Z2242,Z6944,Z2242,Z2242⟩,⟨Z3465,Z7641,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z971,(R (R Z5038 u56 56) u120 120),Z971,Z971⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5956,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z7244,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,(R (R Z4238 u56 56) u120 120),Z292,Z292⟩,⟨Z1107,(R (R (R Z5192 u78 78) u126 126) u127 127),Z1107,Z1107⟩,⟨(R u109 Z1925 109),Z6340,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7360 u16 16) u92 92),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z429,(R (R (R Z4716 u56 56) u120 120) u126 126),Z429,Z429⟩,⟨Z1281,(R Z5362 u127 127),Z1281,Z1281⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6794,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7506,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1427,(R (R Z5639 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u45 Z2305 45),(R Z6982 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3575,Z7662,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R (R Z7736 u30 30) u92 92),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R Z4932 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1504,(R Z5696 u126 126),Z1504,Z1504⟩,⟨Z2329,(R Z7060 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z175,Z3984,Z175,Z175⟩,⟨Z1002,(R Z5077 u78 78),Z1002,Z1002⟩,⟨Z1781,Z6048,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7305 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4442,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1143,Z5236,Z1143,Z1143⟩,⟨Z1987,Z6468,Z1987,Z1987⟩,⟨(R u113 Z2928 113),Z7405,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4771,Z505,Z505⟩,⟨Z1322,(R (R (R Z5413 u56 56) u120 120) u126 126),Z1322,Z1322⟩,⟨Z2205,Z6872,Z2205,Z2205⟩,⟨Z3351,Z7574,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4961 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (R Z5749 u56 56) u120 120) u127 127),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z193,Z4076,Z193,Z193⟩,⟨Z1031,(R Z5118 u78 78),Z1031,Z1031⟩,⟨Z1841,Z6140,Z1841,Z1841⟩,⟨(R Z2652 u60 60),(R Z7325 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4499 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1160 23),(R Z5280 u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2022,Z6664,Z2022,Z2022⟩,⟨(R u124 Z2987 124),Z7432,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4806,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1356 u92 92),(R (R Z5477 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2229 107),(R Z6925 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3433,Z7607,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨Z927,Z5003,Z927,Z927⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (R Z5843 u56 56) u112 112) u120 120),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2511 113),Z7215,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z258,(R (R Z4172 u78 78) u112 112),Z258,Z258⟩,⟨(R Z1089 u87 87),(R (R Z5163 u78 78) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1882,(R (R Z6260 u16 16) u30 30),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z393,(R (R Z4660 u56 56) u120 120),Z393,Z393⟩,⟨(R u96 Z1238 96),Z5341,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2060,(R Z6768 u16 16),Z2060,Z2060⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7459 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z593,(R Z4858 u127 127),Z593,Z593⟩,⟨Z1400,(R Z5593 u112 112),Z1400,Z1400⟩,⟨(R u43 Z2247 43),(R Z6962 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3495,(R Z7647 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R Z985 u87 87),(R (R (R Z5047 u56 56) u112 112) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5972,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7255 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4252 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1122,Z5199,Z1122,Z1122⟩,⟨Z1947,(R Z6364 u92 92),Z1947,Z1947⟩,⟨(R Z2785 u126 126),(R (R Z7365 u16 16) u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4732 u126 126) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,(R Z5371 u126 126),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6801,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7512 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4905 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1438 u32 32) u60 60),(R (R Z5646 u112 112) u127 127),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u45 Z2310 45),(R (R Z6992 u30 30) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3582,Z7669,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7755 u92 92),(R u65 Z27 65)⟩,⟨Z773,Z4939,Z773,Z773⟩,⟨Z1509,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1509,Z1509⟩,⟨(R u45 Z2333 45),(R Z7086 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z180,Z4006,Z180,Z180⟩,⟨Z1006,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1006,Z1006⟩,⟨(R u43 Z1792 43),Z6070,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2603 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4454 u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1147,(R Z5246 u127 127),Z1147,Z1147⟩,⟨Z1991,Z6486,Z1991,Z1991⟩,⟨Z2952,(R Z7413 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z510 u78 78),(R Z4782 u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1338,(R Z5438 u112 112),Z1338,Z1338⟩,⟨(R u43 Z2213 43),Z6905,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3361,Z7585,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4985,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,(R (R Z5803 u56 56) u120 120),Z1585,Z1585⟩,⟨(R Z2457 u16 16),(R (R Z7179 u16 16) u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4108 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1041 u92 92),(R (R Z5126 u78 78) u127 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,Z6186,Z1853,Z1853⟩,⟨(R u124 Z2663 124),(R Z7329 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z380,(R (R Z4537 u56 56) u120 120),Z380,Z380⟩,⟨(R u23 Z1164 23),(R (R Z5294 u56 56) u120 120),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2043,(R Z6715 u16 16),Z2043,Z2043⟩,⟨Z2999,Z7442,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z558 107),Z4827,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1361,(R Z5487 u127 127),Z1361,Z1361⟩,⟨(R u107 Z2234 107),(R Z6930 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3452,Z7614,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,(R Z5010 u126 126),Z931,Z931⟩,⟨(R u96 Z1659 96),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u113 Z2515 113),Z7220,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,(R (R Z4184 u78 78) u126 126),Z267,Z267⟩,⟨(R Z1094 u87 87),(R (R Z5176 u78 78) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1887,Z6300,Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R Z7349 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z400,(R Z4692 u127 127),Z400,Z400⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5351 u127 127),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2076,(R Z6773 u16 16),Z2076,Z2076⟩,⟨Z3105,Z7472,Z3105,Z3105⟩⟩,⟨⟨(R Z612 u92 92),(R Z4878 u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1408 u92 92),(R Z5603 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6969,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3540,(R Z7652 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨Z990,(R (R (R Z5053 u56 56) u120 120) u127 127),Z990,Z990⟩,⟨Z1754,Z5984,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z7263 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z307,(R Z4306 u126 126),Z307,Z307⟩,⟨Z1127,(R Z5203 u112 112),Z1127,Z1127⟩,⟨Z1962,(R Z6414 u30 30),Z1962,Z1962⟩,⟨(R u23 Z2802 23),(R Z7371 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z463,(R Z4746 u112 112),Z463,Z463⟩,⟨Z1302,(R Z5395 u126 126),Z1302,Z1302⟩,⟨Z2170,Z6823,Z2170,Z2170⟩,⟨(R Z3235 u64 64),(R Z7525 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4913 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1489 u30 30),(R Z5658 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2314 109),(R Z7003 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3595,Z7680,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7774 u30 30),(R u65 Z31 65)⟩,⟨Z808,Z4946,Z808,Z808⟩,⟨Z1515,(R Z5724 u127 127),Z1515,Z1515⟩,⟨(R u45 Z2337 45),(R Z7119 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z185,(R (R Z4036 u56 56) u120 120),Z185,Z185⟩,⟨Z1016,(R Z5091 u78 78),Z1016,Z1016⟩,⟨(R u107 Z1819 107),Z6092,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z7315 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z356,(R Z4466 u127 127),Z356,Z356⟩,⟨(R u23 Z1152 23),(R Z5253 u112 112),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1995,(R Z6552 u92 92),Z1995,Z1995⟩,⟨Z2965,Z7421,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z519 43),Z4791,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1342,Z5446,Z1342,Z1342⟩,⟨(R u43 Z2221 43),Z6915,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3395,(R Z7593 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,(R Z4990 u127 127),Z906,Z906⟩,⟨(R u23 Z1589 23),(R (R Z5819 u56 56) u120 120),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2490 49),(R Z7184 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4126 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1050,(R (R Z5136 u78 78) u126 126),Z1050,Z1050⟩,⟨Z1862,(R Z6235 u16 16),Z1862,Z1862⟩,⟨(R Z2677 u120 120),(R (R Z7334 u16 16) u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z384,Z4600,Z384,Z384⟩,⟨(R u23 Z1168 23),(R (R Z5305 u112 112) u126 126),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2048,(R Z6748 u16 16),Z2048,Z2048⟩,⟨(R u43 Z3018 43),(R Z7447 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z573,(R Z4837 u127 127),Z573,Z573⟩,⟨Z1381,(R Z5498 u127 127),Z1381,Z1381⟩,⟨(R u107 Z2238 107),(R Z6936 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3460,(R Z7633 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R (R Z5025 u56 56) u120 120),Z936,Z936⟩,⟨(R u128 (R u96 Z1667 96) 128),(R (R (R (R Z5864 u56 56) u112 112) u120 120) u126 126),(R u128 (R u96 Z1667 96) 128),(R u128 (R u96 Z1667 96) 128)⟩,⟨(R u113 Z2519 113),(R Z7228 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z4204,Z283,Z283⟩,⟨Z1099,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1099,Z1099⟩,⟨(R u45 Z1892 45),(R Z6316 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2754,(R (R Z7356 u16 16) u92 92),Z2754,Z2754⟩⟩,⟨⟨Z404,(R (R Z4702 u112 112) u126 126),Z404,Z404⟩,⟨Z1275,Z5357,Z1275,Z1275⟩,⟨(R (R Z2096 u112 112) u120 120),Z6781,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u45 Z3121 45),Z7498,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4890 u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1412,(R (R Z5621 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6974,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3560,(R Z7657 u30 30),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,⟨Z994,(R Z5061 u78 78),Z994,Z994⟩,⟨Z1769,Z6006,Z1769,Z1769⟩,⟨(R u113 Z2552 113),(R Z7296 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4324,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1132,Z5209,Z1132,Z1132⟩,⟨Z1975,Z6432,Z1975,Z1975⟩,⟨(R u23 Z2807 23),(R Z7386 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z478,(R Z4751 u78 78),Z478,Z478⟩,⟨Z1307,(R Z5401 u126 126),Z1307,Z1307⟩,⟨Z2178,(R Z6842 u92 92),Z2178,Z2178⟩,⟨Z3318,Z7552,Z3318,Z3318⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4919 u78 78) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1493,(R (R Z5676 u56 56) u120 120),Z1493,Z1493⟩,⟨(R u109 Z2319 109),Z7024,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3632,(R Z7695 u92 92),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31692 ok31692)
