import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s17096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600959380553625829434) (lf 57349) (lf 57349)) (node (lf 11289668610479358230546) (lf 8707718976887310499876) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 614427) (lf 3227955)) (node (node (lf 1138699) (lf 1004417077119418404) (lf 1138699) (lf 1138699)) (lf 855786745484361882) (lf 1990819) (lf 3473791)) (node (node (lf 99516071190661) (lf 8707502790911056789516) (lf 99516071190661) (lf 99516071190661)) (lf 119311039013061) (lf 16040911055) (lf 837753097467297816)) (node (node (lf 352291) (lf 1062937482922655764) (lf 352291) (lf 352291)) (lf 62128917192781) (lf 14093884496544902398014) (lf 810734798640676894))) (node (node (node (lf 1597575) (lf 1144027563506122816) (lf 1597575) (lf 1597575)) (node (lf 31339638579221) (lf 1153022671085568042) (lf 31339638579221) (lf 31339638579221)) (lf 6510321741) (lf 3424585)) (node (node (lf 42333143965709) (lf 1062965522885083192) (lf 42333143965709) (lf 42333143965709)) (lf 1423172670513905692) (lf 16443613413) (lf 98960543318068)) (node (node (lf 10671546515) (lf 6789140486433576091660) (lf 10671546515) (lf 10671546515)) (lf 15772246155) (lf 2007157) (lf 83570937298968)) (node (node (lf 1324114368157466630) (lf 936838893184614436) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 696403) (lf 3227907) (lf 13690830892))) (node (node (node (lf 4630814725) (lf 950352989259120652) (lf 4630814725) (lf 4630814725)) (node (lf 7852171285) (lf 7674728344649111994430) (lf 7852171285) (lf 7852171285)) (lf 1827023) (lf 3539297)) (node (node (lf 113810124955787) (lf 1152998479547695112) (lf 113810124955787) (lf 113810124955787)) (lf 1614019) (lf 66528037642313) (lf 113254932381712)) (node (node (lf 7969822190145161560200) (lf 8560117989505461846028) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 130306960629957) (lf 139654554599654) (lf 12482723868)) (node (node (lf 15637880969) (lf 1062947379332612146) (lf 15637880969) (lf 15637880969)) (lf 974919) (lf 3277077) (lf 12080578612))) (node (node (node (lf 13355786375) (lf 116009483894820) (lf 13355786375) (lf 13355786375)) (lf 35737953542169) (lf 876645) (lf 3506545)) (node (node (lf 12013756563) (lf 7231979435594699227144) (lf 12013756563) (lf 12013756563)) (lf 8412670172895966150788) (lf 15772246187) (lf 102258876825616)) (node (node (lf 88521357615255) (lf 1044923084010487822) (lf 88521357615255) (lf 88521357615255)) (lf 113813078204559) (lf 16846250171) (lf 7516717084)) (node (node (lf 7315234853) (lf 140753327358060) (lf 7315234853) (lf 7315234853)) (lf 9076798002143725928598) (lf 3309861) (lf 13690830912)))) (node (node (node (node (lf 155655) (lf 918836586081779770) (lf 155655) (lf 155655)) (node (lf 102816485367955) (lf 8781587017975575740452) (lf 102816485367955) (lf 102816485367955)) (lf 2056413) (lf 3178813)) (node (node (lf 9597722763) (lf 950352991003951142) (lf 9597722763) (lf 9597722763)) (lf 1126002723126591642) (lf 7852597349) (lf 107212584779800)) (node (node (lf 810731505810817156) (lf 738678309214519308) (lf 810731505810817156) (lf 810731505810817156)) (lf 7969930299079227113608) (lf 62129856913489) (lf 109961363914776)) (node (node (lf 1466531) (lf 6789140490831622602772) (lf 1466531) (lf 1466531)) (lf 53331750363153) (lf 141304358985975) (lf 139648580960286))) (node (node (node (lf 1335443) (lf 950336496316022792) (lf 1335443) (lf 1335443)) (node (lf 7852171315) (lf 8560226092389193351210) (lf 7852171315) (lf 7852171315)) (lf 6241755165) (lf 3440975)) (node (node (lf 81000834017453136196747268) (lf 1062965523287736382) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 69823350956091) (lf 16443547813) (lf 112161125400640)) (node (node (lf 10330573011789929414664) (lf 8707601870102859120652) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 59928820162573) (lf 13724904574675183108148) (lf 900803495874592792)) (node (node (lf 1892519) (lf 140748495519780) (lf 1892519) (lf 1892519)) (lf 1728659) (lf 3178761) (lf 917548))) (node (node (node (lf 13221568645) (lf 950367282910494732) (lf 13221568645) (lf 13221568645)) (node (lf 99517816152213) (lf 1153051259730493502) (lf 99517816152213) (lf 99517816152213)) (lf 12986944728738600517712) (lf 3178857)) (node (node (lf 13892837519) (lf 936836692550746120) (lf 13892837519) (lf 13892837519)) (lf 46734412161093) (lf 15638241481) (lf 86864371630096)) (node (node (lf 10671579275) (lf 7674728317161321299980) (lf 10671579275) (lf 10671579275)) (lf 8707854109071898132676) (lf 13872496543863466033208) (lf 13825064988)) (node (node (lf 10994736881380184383522) (lf 1098979474886524984) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 1777875) (lf 3375389) (lf 918833285130879028))) (node (node (node (lf 9739988966106397196292) (lf 116011631378500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1405158271937314840) (lf 106994141370981130044981282) (lf 3252619)) (node (node (lf 15944596496389) (lf 9002893888271801679880) (lf 15944596496389) (lf 15944596496389)) (lf 13490512007) (lf 62129722466349) (lf 123151745286160)) (node (node (lf 8191210140627843104918) (lf 7674584203072756809742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8781650092566125265038) (lf 17248985325) (lf 927853678659469340)) (node (node (lf 1564843) (lf 7674611236765148987428) (lf 1564843) (lf 1564843)) (lf 8120967257) (lf 3227943) (lf 917568)))) (node (node (node (node (lf 1106053) (lf 927851479636181056) (lf 1106053) (lf 1106053)) (node (lf 837768498751226002) (lf 8781713118765142343716) (lf 837768498751226002) (lf 837768498751226002)) (lf 1728715) (lf 3375425)) (node (node (lf 10403045515) (lf 950363986388828202) (lf 10403045515) (lf 10403045515)) (lf 3959857197) (lf 7315693637) (lf 123156241842204)) (node (node (lf 954862087250813060) (lf 882793497290637324) (lf 954862087250813060) (lf 954862087250813060)) (lf 8560262142083443753096) (lf 1657386792527921232) (lf 139648178307096)) (node (node (lf 10773348923200854310916) (lf 9002812830075578630164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 123709085573325) (lf 9445881518900173848766) (lf 1144001175226941470))) (node (node (node (lf 872488965) (lf 950352988990685192) (lf 872488965) (lf 872488965)) (node (lf 3825639461) (lf 1153049059365027882) (lf 3825639461) (lf 3825639461)) (lf 14832804045) (lf 3359063)) (node (node (lf 13691363466) (lf 1062977069569114216) (lf 13691363466) (lf 13691363466)) (lf 12819325087) (lf 7449927719) (lf 918817891967762448)) (node (node (lf 88520954912905) (lf 1153012773467504652) (lf 88520954912905) (lf 88520954912905)) (lf 114912724082829) (lf 16443547861) (lf 927828389891653660)) (node (node (lf 12416508041) (lf 801734202898137130) (lf 12416508041) (lf 12416508041)) (lf 102762974726248130400632852) (lf 3178765) (lf 918836583665713196))) (node (node (node (lf 11074183301) (lf 140751649472524) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025301) (lf 8707908152260916215888) (lf 134702591025301) (lf 134702591025301)) (lf 141302345441489) (lf 3244397)) (node (node (lf 44531361898505) (lf 7674584199774221926408) (lf 44531361898505) (lf 44531361898505)) (lf 117111747322053) (lf 7449960491) (lf 113254932512784)) (node (node (lf 837756402512576650) (lf 8707800028486463782924) (lf 837756402512576650) (lf 837756402512576650)) (lf 8707854109071898083468) (lf 2089211) (lf 17046683676)) (node (node (lf 15772115115) (lf 140750643003460) (lf 15772115115) (lf 15772115115)) (lf 1777815) (lf 3440927) (lf 98963563216948))) (node (node (node (lf 9740205143287027277828) (lf 129756533358700) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 4228341811) (lf 1876131) (lf 3449251)) (node (node (lf 46731190509573) (lf 9002947931467330224136) (lf 46731190509573) (lf 46731190509573)) (lf 1646665) (lf 15906676941) (lf 10200776728)) (node (node (lf 123705863954585) (lf 7674728318260832927758) (lf 123705863954585) (lf 123705863954585)) (lf 44535523155985) (lf 1153058959936815324) (lf 1008919572671741980)) (node (node (lf 1368207) (lf 1153014974101405732) (lf 1368207) (lf 1368207)) (lf 8120901657) (lf 3162411) (lf 116561923440716)))) (node (node (node (node (lf 1597573) (lf 1008918473160097856) (lf 1597573) (lf 1597573)) (node (lf 1089973376418857106) (lf 8707800042780114944038) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1663131) (lf 3195205)) (node (node (lf 7453250302387237781643) (lf 1071972721200316458) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4362510365) (lf 6778560549) (lf 1597484)) (node (node (lf 2080563207) (lf 1071944681640542220) (lf 2080563207) (lf 2080563207)) (lf 15772262603) (lf 16443662515) (lf 927825091357048856)) (node (node (lf 15369412773) (lf 8707908119275567382548) (lf 15369412773) (lf 15369412773)) (lf 114912791199944) (lf 3162371) (lf 1144013269854748716))) (node (node (node (lf 2483134469) (lf 1062965519663857672) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864357) (lf 8707800052675719594040) (lf 64325255864357) (lf 64325255864357)) (lf 778319) (lf 3440993)) (node (node (lf 17043571204107) (lf 720652915320127496) (lf 17043571204107) (lf 17043571204107)) (lf 139650796044446) (lf 16577847527) (lf 102258473926672)) (node (node (lf 7969714099905612644488) (lf 8560054939110678544396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 130306155323589) (lf 2023543) (lf 139646432804892)) (node (node (lf 12416491657) (lf 1044928582776586282) (lf 12416491657) (lf 12416491657)) (lf 9003002018649834406036) (lf 3490065) (lf 1144037459110920236))) (node (node (node (lf 1006706695) (lf 1062965520066510862) (lf 1006706695) (lf 1006706695)) (node (lf 1098979476296319124) (lf 1153051260938453072) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 8302034753247350751392) (lf 3408241)) (node (node (lf 1204243) (lf 7674611221371986198536) (lf 1204243) (lf 1204243)) (lf 8412670172896167502018) (lf 15906726059) (lf 98960341893136)) (node (node (lf 10551960965571011592206) (lf 1153049057351761932) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100949364644900102929432590) (lf 17114816755) (lf 109955995140124)) (node (node (lf 3020251149) (lf 1062977066146562152) (lf 3020251149) (lf 3020251149)) (lf 2023647) (lf 3178789) (lf 98964100481076))) (node (node (node (lf 10268778629) (lf 950352990869733412) (lf 10268778629) (lf 10268778629)) (lf 105015911276715) (lf 1990891) (lf 3219847)) (node (node (lf 83418980840616371454885892) (lf 1153051256106614792) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 57729796874249) (lf 69826572574799) (lf 927825091356753944)) (node (node (lf 123156108132504) (lf 1153049057485979662) (lf 123156108132504) (lf 123156108132504)) (lf 62128917192783) (lf 137455329968348) (lf 10603560990)) (node (node (lf 1958031) (lf 8707691955289546227748) (lf 1958031) (lf 1958031)) (lf 15101272265) (lf 3326251) (lf 954865381221597242))))) (node (node (node (node (node (lf 155653) (lf 8265042167208377647162) (lf 155653) (lf 155653)) (node (lf 11289920815357093109794) (lf 7674728330355460833316) (lf 11289920815357093109794) (lf 11289920815357093109794)) (lf 1007643) (lf 3277107)) (node (node (lf 1006739467) (lf 1062965521542905892) (lf 1006739467) (lf 1006739467)) (lf 1126004372998078634) (lf 8929278100447367282850) (lf 3506559)) (node (node (lf 117108257235077) (lf 8781289767206029213708) (lf 117108257235077) (lf 117108257235077)) (lf 114912455598217) (lf 17114718415) (lf 98966247473176)) (node (node (lf 417827) (lf 1098966279941685268) (lf 417827) (lf 417827)) (lf 53331750395921) (lf 14093884496544365527102) (lf 102265185058846))) (node (node (node (lf 1204363) (lf 1008922871206674496) (lf 1204363) (lf 1204363)) (node (lf 64325255864371) (lf 7674701312056231444522) (lf 64325255864371) (lf 64325255864371)) (lf 6510321693) (lf 3457353)) (node (node (lf 42334217707533) (lf 950367286265937982) (lf 42334217707533) (lf 42334217707533)) (lf 1423169371576303644) (lf 15906676933) (lf 1335360)) (node (node (lf 10671546503) (lf 7010501415318493364236) (lf 10671546503) (lf 10671546503)) (lf 8634004080183119200394) (lf 66528306159701) (lf 1143997876692058136)) (node (node (lf 1324114368157466630) (lf 1044925284241702948) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1745107) (lf 3252619) (lf 13825065004))) (node (node (node (lf 9463472261) (lf 950360685840629772) (lf 9463472261) (lf 9463472261)) (node (lf 64324987297813) (lf 8560172060188781084734) (lf 64324987297813) (lf 64324987297813)) (lf 2089183) (lf 3162467)) (node (node (lf 13892706443) (lf 7674485120582419595272) (lf 13892706443) (lf 13892706443)) (lf 1630403) (lf 13282160193960349040712) (lf 123151744991248)) (node (node (lf 1269787) (lf 1153022669072302092) (lf 1269787) (lf 1269787)) (lf 121509793800333) (lf 66528306077753) (lf 524316)) (node (node (lf 1044936279761125512) (lf 140749435043890) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 581655) (lf 3424537) (lf 139650057355316))) (node (node (node (lf 7305658333200028598407) (lf 116009618112550) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 66524816023605) (lf 876647) (lf 3178869)) (node (node (lf 7748434236364146507923) (lf 7674701293364533772296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5302198343) (lf 9224444023324234301610) (lf 109955995140112)) (node (node (lf 88521357615247) (lf 1062937482520002574) (lf 88521357615247) (lf 88521357615247)) (lf 8781650092566125297862) (lf 17249034485) (lf 8053587996)) (node (node (lf 7315234829) (lf 7674593222366639472676) (lf 7315234829) (lf 7315234829)) (lf 6510288981) (lf 3326245) (lf 13825065024)))) (node (node (node (node (lf 548871) (lf 8265069188806141919290) (lf 548871) (lf 548871)) (node (lf 133603213615283) (lf 1153035864822644772) (lf 133603213615283) (lf 133603213615283)) (lf 1810587) (lf 3244349)) (node (node (lf 10403029131) (lf 1062965521677123622) (lf 10403029131) (lf 10403029131)) (lf 9224227823600260169882) (lf 7047258181) (lf 1335324)) (node (node (lf 954846693886673028) (lf 747685508469276684) (lf 954846693886673028) (lf 954846693886673028)) (lf 8560226109437932765320) (lf 62129722695761) (lf 112160387203096)) (node (node (lf 1351717) (lf 9002749779680795328532) (lf 1351717) (lf 1351717)) (lf 62127843385361) (lf 9445881521099734106334) (lf 9371783745845017919518))) (node (node (node (lf 1597587) (lf 1004379691844468744) (lf 1597587) (lf 1597587)) (node (lf 29140480991253) (lf 8707800044979138199594) (lf 29140480991253) (lf 29140480991253)) (lf 15101305045) (lf 3457359)) (node (node (lf 9463480452) (lf 950373883738456132) (lf 9463480452) (lf 9463480452)) (lf 69823350956063) (lf 15369543845) (lf 123156241842240)) (node (node (lf 10330573028832560988180) (lf 8781388846397831544844) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 59928551661581) (lf 13724918087123332661300) (lf 927825093638864920)) (node (node (lf 1368229) (lf 765703206855852070) (lf 1368229) (lf 1368229)) (lf 1744981) (lf 3211529) (lf 983084))) (node (node (node (lf 10000375941) (lf 950373879980359692) (lf 10000375941) (lf 10000375941)) (node (lf 134702322573477) (lf 8707800059272789360708) (lf 134702322573477) (lf 134702322573477)) (lf 12986944728738600517712) (lf 3211625)) (node (node (lf 927828394254614662) (lf 1062937482117349384) (lf 927828394254614662) (lf 927828394254614662)) (lf 97926681079912863791333380) (lf 128108541542600) (lf 360464)) (node (node (lf 12550660251) (lf 8560172032700990390284) (lf 12550660251) (lf 12550660251)) (lf 8117504253868195217548) (lf 13872496543862660726840) (lf 14227767324)) (node (node (lf 10994736873683535806474) (lf 140749837697080) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1827033) (lf 3391773) (lf 927840484519837748))) (node (node (node (lf 9740205138888510980100) (lf 116012436684880) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12416622745) (lf 1892581) (lf 3375481)) (node (node (lf 29139004497941) (lf 8560226073697495678984) (lf 29139004497941) (lf 29139004497941)) (lf 15503843527) (lf 13429720636300764741676) (lf 7516717072)) (node (node (lf 8191210140627843104910) (lf 8707601871202370748430) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8781650092016033906830) (lf 17248985309) (lf 1008918473160097820)) (node (node (lf 1400975) (lf 8560054952304818077732) (lf 1400975) (lf 1400975)) (lf 6510288921) (lf 3260711) (lf 983104)))) (node (node (node (node (lf 1138821) (lf 1008916274136809536) (lf 1138821) (lf 1138821)) (node (lf 1089973376486105250) (lf 1153051257985663012) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 2056403) (lf 3440961)) (node (node (lf 11476787339) (lf 950367284923760682) (lf 11476787339) (lf 11476787339)) (lf 3959857181) (lf 7315693605) (lf 360483)) (node (node (lf 1237015) (lf 936836692819181580) (lf 1237015) (lf 1237015)) (lf 1663051) (lf 1990771) (lf 7379535382582227583000)) (node (node (lf 10773348927598900822020) (lf 9002839851673342902292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 123709085573321) (lf 9408965512754617893054) (lf 12080021548))) (node (node (node (lf 1409359877) (lf 950363984107126792) (lf 1409359877) (lf 1409359877)) (node (lf 3825639445) (lf 1153051258388316202) (lf 3825639445) (lf 3825639445)) (lf 1810645) (lf 3318163)) (node (node (lf 112159649513604) (lf 1071986467847127148) (lf 112159649513604) (lf 112159649513604)) (lf 17114325179) (lf 16040927463) (lf 927825091356721168)) (node (node (lf 101715631349909) (lf 6789167508031340363788) (lf 101715631349909) (lf 101715631349909)) (lf 130305886871749) (lf 16443547829) (lf 1144001175226662940)) (node (node (lf 1515685) (lf 828755800662409258) (lf 1515685) (lf 1515685)) (lf 134704470204565) (lf 3244301) (lf 1008908577555300396))) (node (node (node (lf 13221666949) (lf 116009215311886) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 8781695128555888640080) (lf 134702322458773) (lf 134702322458773)) (lf 141302345441441) (lf 3285391)) (node (node (lf 44531361882121) (lf 8707601867903835865096) (lf 44531361882121) (lf 44531361882121)) (lf 112713432342661) (lf 16040960235) (lf 7516553232)) (node (node (lf 1946329101) (lf 8781587004781436207116) (lf 1946329101) (lf 1946329101)) (lf 100949364644900102929465414) (lf 2056435) (lf 102258876825628)) (node (node (lf 1053944578863022218) (lf 1044949473497514064) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1728711) (lf 3473695) (lf 98964100087860))) (node (node (node (lf 10268778631) (lf 130856044986478) (lf 10268778631) (lf 10268778631)) (lf 4228341803) (lf 1925351) (lf 3473785)) (node (node (lf 46732801187861) (lf 1153035862943596552) (lf 46732801187861) (lf 46732801187861)) (lf 57729796874309) (lf 130307833233612) (lf 83567178907672)) (node (node (lf 10805821592) (lf 8560226076996030562318) (lf 10805821592) (lf 10805821592)) (lf 53331750412361) (lf 140754267570412) (lf 113257751363612)) (node (node (lf 1958055) (lf 6789203550022498926628) (lf 1958055) (lf 1958055)) (lf 15101272277) (lf 3195179) (lf 900822184887844922)))) (node (node (node (node (lf 1138823) (lf 112157702848576) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 1153049059096592422) (lf 1482805) (lf 1482805)) (lf 2056347) (lf 3227973)) (node (node (lf 1155085) (lf 1098994318964588586) (lf 1155085) (lf 1155085)) (lf 4362444829) (lf 15906709733) (lf 139648916504620)) (node (node (lf 10268893331) (lf 1098966279404814348) (lf 10268893331) (lf 10268893331)) (lf 13758980235) (lf 16577880243) (lf 954846689523925016)) (node (node (lf 1026919682161262724) (lf 765702107344224292) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 123159329751244) (lf 3187075) (lf 12482723884))) (node (node (node (lf 4630618117) (lf 950340894631034892) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864341) (lf 1153035866164822072) (lf 64325255864341) (lf 64325255864341)) (lf 1040479) (lf 3473761)) (node (node (lf 17043571204103) (lf 6051162634893771505672) (lf 17043571204103) (lf 17043571204103)) (lf 4362592313) (lf 16040911047) (lf 4295196688)) (node (node (lf 7969822190145161576596) (lf 8707628891700623392780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 114912724033677) (lf 8523817079) (lf 12080021532)) (node (node (lf 1515657) (lf 1062942981286101034) (lf 1515657) (lf 1515657)) (lf 9003002017000365523092) (lf 3522833) (lf 102266661453876))) (node (node (node (lf 2617319431) (lf 116009215361044) (lf 2617319431) (lf 2617319431)) (node (lf 1098977826827436180) (lf 1153052360450097232) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 9445746397716005191840) (lf 3441009)) (node (node (lf 3422724115) (lf 8707628889501600137224) (lf 3422724115) (lf 3422724115)) (lf 7822338331541218279556) (lf 16846282987) (lf 524304)) (node (node (lf 10551960982613777399830) (lf 8781713105571002810380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 100949364644899552838074382) (lf 17114816747) (lf 112155286831132)) (node (node (lf 7315234859) (lf 1071984265401319528) (lf 7315234859) (lf 7315234859)) (lf 2023623) (lf 3195173) (lf 12482773050))) (node (node (node (lf 13490004101) (lf 950363985986175012) (lf 13490004101) (lf 13490004101)) (lf 105015911276699) (lf 1925315) (lf 3416479)) (node (node (lf 99516071190675) (lf 720654015100207116) (lf 99516071190675) (lf 99516071190675)) (lf 99135754527527676485877828) (lf 13503521126143666995278) (lf 954846689523630104)) (node (node (lf 15033704600) (lf 738678309751390228) (lf 15033704600) (lf 15033704600)) (lf 53331750412305) (lf 140753864851676) (lf 918821190502809630)) (node (node (lf 16040419471) (lf 9002839860469435924516) (lf 16040419471) (lf 16040419471)) (lf 15101272217) (lf 3391789) (lf 102262098100282))))) (node (node (node (node (node (lf 548869) (lf 900822187572265018) (lf 548869) (lf 548869)) (node (lf 11289920812058490978322) (lf 8560226089090658467876) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1810643) (lf 3309875)) (node (node (lf 2885787659) (lf 1071972720797663268) (lf 2885787659) (lf 2885787659)) (lf 1126004372998078618) (lf 1876069) (lf 3539327)) (node (node (lf 117110136316053) (lf 720657313635139596) (lf 117110136316053) (lf 117110136316053)) (lf 128106595131529) (lf 1144045712696983758) (lf 810731500105793560)) (node (node (lf 1351843) (lf 140748226986004) (lf 1351843) (lf 1351843)) (lf 62127843418129) (lf 14093884494345342271550) (lf 10603724830))) (node (node (node (lf 1335435) (lf 123152819290176) (lf 1335435) (lf 1335435)) (node (lf 3557187621) (lf 8707718980185845383210) (lf 3557187621) (lf 3557187621)) (lf 6241820749) (lf 3391821)) (node (node (lf 42334217805837) (lf 950373883335802942) (lf 42334217805837) (lf 42334217805837)) (lf 1564735) (lf 15906676901) (lf 1597504)) (node (node (lf 1253401) (lf 7674584201973245181964) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 66528305913909) (lf 7600959361861928157208)) (node (node (lf 1324114368157466630) (lf 1062939682751217700) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1728707) (lf 3293443) (lf 14227767340))) (node (node (node (lf 10000343173) (lf 950363984375562252) (lf 10000343173) (lf 10000343173)) (node (lf 101716973740181) (lf 8560226103384309628990) (lf 101716973740181) (lf 101716973740181)) (lf 1826975) (lf 3228003)) (node (node (lf 10671480967) (lf 7674512142180183867400) (lf 10671480967) (lf 10671480967)) (lf 1663171) (lf 13282196222757368004680) (lf 8053293072)) (node (node (lf 2080612379) (lf 7674701295563557027852) (lf 2080612379) (lf 2080612379)) (lf 130305886822541) (lf 13872496543863466164312) (lf 13422362652)) (node (node (lf 1400875) (lf 1044936279357980728) (lf 1400875) (lf 1400875)) (lf 974871) (lf 3473689) (lf 837768491032854580))) (node (node (node (lf 1122313) (lf 116009886548010) (lf 1122313) (lf 1122313)) (lf 66524279119897) (lf 942183) (lf 3195253)) (node (node (lf 1220629) (lf 8560145008904202862600) (lf 1220629) (lf 1220629)) (lf 13893181639) (lf 1941613) (lf 112155286831120)) (node (node (lf 105014166282395) (lf 1071944681774759950) (lf 105014166282395) (lf 105014166282395)) (lf 8191291231262545068174) (lf 17249034477) (lf 139646432968732)) (node (node (lf 11068532857727317475340) (lf 6789167521225479897124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8120901717) (lf 3162407) (lf 14227767360)))) (node (node (node (node (lf 548883) (lf 927843785336537146) (lf 548883) (lf 548883)) (node (lf 133602810945683) (lf 8707908128071660404772) (lf 133602810945683) (lf 133602810945683)) (lf 2056415) (lf 3211583)) (node (node (lf 11476770955) (lf 950357389318963242) (lf 11476770955) (lf 11476770955)) (lf 4362559533) (lf 7047258149) (lf 1597468)) (node (node (lf 954862087250813074) (lf 765699906978791436) (lf 954862087250813074) (lf 954862087250813074)) (lf 8560262138234951729288) (lf 1657386792662171752) (lf 123155503644696)) (node (node (lf 10773132750418740527108) (lf 7674593213570546450452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 62128917192721) (lf 9445881521099733975230) (lf 918821190502973470))) (node (node (node (lf 7158066364012550996100) (lf 116009215262728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412517) (lf 1153035865225297962) (lf 64324987412517) (lf 64324987412517)) (lf 15101305037) (lf 3490127)) (node (node (lf 112159649513604) (lf 1062965523690389572) (lf 112159649513604) (lf 112159649513604)) (lf 69823216705567) (lf 7449944167) (lf 83564762955792)) (node (node (lf 10330573028832560988168) (lf 1153011673955860492) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 100344827939109294114947084) (lf 16443662549) (lf 10603446300)) (node (node (lf 1515687) (lf 1062940782262845478) (lf 1515687) (lf 1515687)) (lf 64327135043605) (lf 3293449) (lf 17046683692))) (node (node (node (lf 11074117765) (lf 1062965519932293132) (lf 11074117765) (lf 11074117765)) (node (lf 134702322573461) (lf 9003056050843736145988) (lf 134702322573461) (lf 134702322573461)) (lf 1585320401457348696) (lf 3309929)) (node (node (lf 9346855575561) (lf 140748226887688) (lf 9346855575561) (lf 9346855575561)) (lf 97926681115941660810297348) (lf 7449976939) (lf 102258474057744)) (node (node (lf 12550627475) (lf 1153029266142167052) (lf 12550627475) (lf 12550627475)) (lf 8707854109071898132620) (lf 13872496542763149099064) (lf 917532)) (node (node (lf 10994736881380117200906) (lf 1044939577892864062) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1777863) (lf 3440925) (lf 954862082686713908))) (node (node (node (lf 9740205143286557491204) (lf 122609506451536) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12416614552) (lf 1925349) (lf 3408249)) (node (node (lf 46731190542357) (lf 8707800026287440527368) (lf 46731190542357) (lf 46731190542357)) (lf 13893165191) (lf 13429734148748914294828) (lf 112158239719440)) (node (node (lf 8191210140627843072142) (lf 1153011674090078222) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1712209) (lf 17248919773) (lf 112158239719452)) (node (node (lf 1958059) (lf 8707628904894762926116) (lf 1958059) (lf 1958059)) (lf 8120901705) (lf 3309863) (lf 17046683712)))) (node (node (node (node (lf 1204357) (lf 109958679560256) (lf 1204357) (lf 1204357)) (node (lf 1089970077883973778) (lf 1153055656032239652) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1728667) (lf 3522881)) (node (node (lf 11476885643) (lf 1044951123436044330) (lf 11476885643) (lf 11476885643)) (lf 3959791645) (lf 7852564549) (lf 1335340)) (node (node (lf 2080579607) (lf 1044923083876270092) (lf 2080579607) (lf 2080579607)) (lf 5302231115) (lf 7852679219) (lf 900803493190172696)) (node (node (lf 88255274414894044026257412) (lf 7674728321559367811092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 123709085556937) (lf 17249067233) (lf 918833285130780716))) (node (node (node (lf 2483101701) (lf 950373879711924232) (lf 2483101701) (lf 2483101701)) (node (lf 7852204085) (lf 1153055656434892842) (lf 7852204085) (lf 7852204085)) (lf 1810637) (lf 3375457)) (node (node (lf 13691363460) (lf 1099008065611399276) (lf 13691363460) (lf 13691363460)) (lf 140200551866527) (lf 16577798375) (lf 83570400100368)) (node (node (lf 119307817394325) (lf 7010528436916257636364) (lf 119307817394325) (lf 119307817394325)) (lf 112713566560397) (lf 16443416757) (lf 360476)) (node (node (lf 1351817) (lf 882798996190953514) (lf 1351817) (lf 1351817)) (lf 9003002018649834406084) (lf 3375377) (lf 1144026463994478636))) (node (node (node (lf 13221798021) (lf 950352989393338382) (lf 13221798021) (lf 13221798021)) (node (lf 828761849185206420) (lf 1153049061915164752) (lf 828761849185206420) (lf 828761849185206420)) (lf 141302345375905) (lf 3342703)) (node (node (lf 1225023080250851340) (lf 1153011673687425032) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 125908377215173) (lf 16846266603) (lf 8053424144)) (node (node (lf 10478164980977407000588) (lf 1153035863212032012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 100948774286038799349235726) (lf 2056427) (lf 927843783054671900)) (node (node (lf 3020251173) (lf 1062963872007028816) (lf 3020251173) (lf 3020251173)) (lf 2023635) (lf 3490079) (lf 1144013269854847028))) (node (node (node (lf 110511187370119) (lf 17181696160) (lf 110511187370119) (lf 110511187370119)) (lf 3959840811) (lf 1990887) (lf 3506553)) (node (node (lf 83417800140907063963435012) (lf 8707908112678497615880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 44535120437257) (lf 1957999) (lf 900803493189877784)) (node (node (lf 123156108132504) (lf 8707800029585975410702) (lf 123156108132504) (lf 123156108132504)) (lf 62127843434569) (lf 140754267570396) (lf 1144027563506122780)) (node (node (lf 1564815) (lf 9002812838871671652388) (lf 1564815) (lf 1564815)) (lf 14564368585) (lf 3244331) (lf 918836583665762362)))) (node (node (node (node (lf 1204359) (lf 1008919572671742016) (lf 1204359) (lf 1204359)) (node (lf 3825639475) (lf 1153051258119880742) (lf 3825639475) (lf 3825639475)) (lf 9224371956932425629850) (lf 3293509)) (node (node (lf 15944059559941) (lf 140751649718314) (lf 15944059559941) (lf 15944059559941)) (lf 3557138461) (lf 16443580645) (lf 139651063988268)) (node (node (lf 10671562903) (lf 140748226920460) (lf 10671562903) (lf 10671562903)) (lf 15772278987) (lf 16846315699) (lf 1008889885857677336)) (node (node (lf 161630826807302) (lf 828752502127525924) (lf 161630826807302) (lf 161630826807302)) (lf 123159329751240) (lf 3195139) (lf 524332))) (node (node (node (lf 2483200005) (lf 116009215295500) (lf 2483200005) (lf 2483200005)) (node (lf 3557072917) (lf 8707908139066776682552) (lf 3557072917) (lf 3557072917)) (lf 778271) (lf 3490145)) (node (node (lf 43432789811215) (lf 7674476113383164837896) (lf 43432789811215) (lf 43432789811215)) (lf 175926223028280) (lf 9076870068535266164902) (lf 109955994845200)) (node (node (lf 7969822186296669536392) (lf 8781415867995595816972) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 130306960662733) (lf 17114783987) (lf 837768490630152220)) (node (node (lf 1908921) (lf 1098971778305130538) (lf 1908921) (lf 1908921)) (lf 974937) (lf 3178773) (lf 12080119860))) (node (node (node (lf 2617368583) (lf 950352989795991572) (lf 2617368583) (lf 2617368583)) (node (lf 1098979476296204436) (lf 1153051262549065832) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 9445746397716005126304) (lf 3457393)) (node (node (lf 10403094675) (lf 7674647250169005228040) (lf 10403094675) (lf 10403094675)) (lf 8412634141899923931268) (lf 16040943819) (lf 13690830864)) (node (node (lf 10551960982613777399822) (lf 1153051256375050252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 114912858300615) (lf 17114816699) (lf 113254932676636)) (node (node (lf 59926403964941) (lf 140753058922600) (lf 59926403964941) (lf 59926403964941)) (lf 1630359) (lf 3227941) (lf 139650460008506))) (node (node (node (lf 13490135177) (lf 950367284521107492) (lf 13490135177) (lf 13490135177)) (lf 102816351084699) (lf 1925283) (lf 3359103)) (node (node (lf 117108257235091) (lf 6051171644292049518604) (lf 117108257235091) (lf 117108257235091)) (lf 99135754527527676485877768) (lf 17114718443) (lf 1143997876691763224)) (node (node (lf 303139) (lf 765699907515662356) (lf 303139) (lf 303139)) (lf 62127843434513) (lf 2089087) (lf 1144001175226777630)) (node (node (lf 16040583311) (lf 1153022670682914852) (lf 16040583311) (lf 16040583311)) (lf 14564270233) (lf 3162419) (lf 1144016568389730362))))) (node (node (node (node (node (lf 90119) (lf 7600977394952135344186) (lf 90119) (lf 90119)) (node (lf 92487031319405306755432466) (lf 8707800041680603316260) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1810635) (lf 3178809)) (node (node (lf 2885804043) (lf 140751649669156) (lf 2885804043) (lf 2885804043)) (lf 1126004372998013082) (lf 7315726437) (lf 89620398735384)) (node (node (lf 117110136283269) (lf 8559955859918876213260) (lf 117110136283269) (lf 117110136283269)) (lf 8560262142083443769540) (lf 62129856946281) (lf 10201071640)) (node (node (lf 1400995) (lf 6567779561946705330196) (lf 1400995) (lf 1400995)) (lf 62128917192777) (lf 115457101795695841518534718) (lf 10604183582))) (node (node (node (lf 1597579) (lf 123153356161088) (lf 1597579) (lf 1597579)) (node (lf 3557187605) (lf 7674728333653995716650) (lf 3557187605) (lf 3557187605)) (lf 6241820701) (lf 3359055)) (node (node (lf 81000833945388945089052676) (lf 1044951124778221630) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 35738356244511) (lf 16443547845) (lf 109962102112320)) (node (node (lf 31337759285257) (lf 8560027917512914272268) (lf 31337759285257) (lf 31337759285257)) (lf 44535388872717) (lf 13724918087124272316468) (lf 7822320290746845429784)) (node (node (lf 1368199) (lf 1098968479770247204) (lf 1368199) (lf 1368199)) (lf 1990867) (lf 3514795) (lf 15033172012))) (node (node (node (lf 11074084997) (lf 1004407179904008204) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025331) (lf 1153035866567475262) (lf 134702591025331) (lf 134702591025331)) (lf 1843297) (lf 3342691)) (node (node (lf 13892706439) (lf 765699906710355976) (lf 13892706439) (lf 13892706439)) (lf 1613893) (lf 15638257865) (lf 139646432673808)) (node (node (lf 10671579283) (lf 1153025967607234572) (lf 10671579283) (lf 10671579283)) (lf 130306960629901) (lf 13872496543863466164280) (lf 13690830876)) (node (node (lf 10994520700901422022666) (lf 1062950677867495480) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 103367511432038938879508502) (lf 3490073) (lf 900818886352961588))) (node (node (node (lf 40133852274697) (lf 116010826072120) (lf 40133852274697) (lf 40133852274697)) (lf 66524816023577) (lf 942187) (lf 3277173)) (node (node (lf 15944596496403) (lf 7674728314962298044424) (lf 15944596496403) (lf 15944596496403)) (lf 15503794375) (lf 62129722712141) (lf 113254932676624)) (node (node (lf 8191075032088930599054) (lf 6272631653468280750094) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8781650092566125297806) (lf 16846332141) (lf 927851479636181020)) (node (node (lf 1400999) (lf 7010528450110397169700) (lf 1400999) (lf 1400999)) (lf 6510288969) (lf 3211559) (lf 15033172032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008908578629353530) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213598867) (lf 1153049058962374692) (lf 133603213598867) (lf 133603213598867)) (lf 1826971) (lf 3350935)) (node (node (lf 13624254603) (lf 950360687853895722) (lf 13624254603) (lf 13624254603)) (lf 4362559517) (lf 7852630117) (lf 112161125400604)) (node (node (lf 954862087049461892) (lf 828750301762093068) (lf 954862087049461892) (lf 954862087049461892)) (lf 8560262142083443769480) (lf 1657386792662138960) (lf 10201530392)) (node (node (lf 10773348927599370608674) (lf 6789203541226405904404) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 114912858317001) (lf 9445881521099197104318) (lf 927828389891932190))) (node (node (node (lf 1089541) (lf 950349690455752712) (lf 1089541) (lf 1089541)) (node (lf 64324987412501) (lf 8707908131370195288106) (lf 64324987412501) (lf 64324987412501)) (lf 1843421) (lf 3391829)) (node (node (lf 112159649513604) (lf 1062965524495695952) (lf 112159649513604) (lf 112159649513604)) (lf 1432213955031851066) (lf 7047274535) (lf 900803493189845008)) (node (node (lf 88520954929301) (lf 7674593209172499939340) (lf 88520954929301) (lf 88520954929301)) (lf 130306155323595) (lf 16443662517) (lf 918821190502694940)) (node (node (lf 1908903) (lf 140748629737510) (lf 1908903) (lf 1908903)) (lf 102762974726248130400632900) (lf 3326217) (lf 102258876825644))) (node (node (node (lf 13221601413) (lf 1098994316951322636) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025317) (lf 1153051260133146692) (lf 134702591025317) (lf 134702591025317)) (lf 1585320401457348688) (lf 3342697)) (node (node (lf 44531361898509) (lf 6272631650169745866760) (lf 44531361898509) (lf 44531361898509)) (lf 97926681115943859833552900) (lf 7315742763) (lf 112155286667280)) (node (node (lf 12550627467) (lf 8560226075896518934540) (lf 12550627467) (lf 12550627467)) (lf 8707854107422429315212) (lf 8523833403) (lf 983068)) (node (node (lf 12550758539) (lf 1062957274937262148) (lf 12550758539) (lf 12550758539)) (lf 2023641) (lf 3359007) (lf 1008905279020466228))) (node (node (node (lf 9740205143287027277830) (lf 127557510103144) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1531963) (lf 1990885) (lf 3424633)) (node (node (lf 46732801155093) (lf 8781587002582412951560) (lf 46732801155093) (lf 46732801155093)) (lf 15503777927) (lf 15906726093) (lf 83565836730392)) (node (node (lf 8191210140077751713934) (lf 8707628892800135020558) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 62127843434573) (lf 16443613405) (lf 1144026463994478620)) (node (node (lf 1564839) (lf 8781415881189735350308) (lf 1564839) (lf 1564839)) (lf 5973286937) (lf 3326247) (lf 13422755912)))) (node (node (node (node (lf 1335429) (lf 927853678659469376) (lf 1335429) (lf 1335429)) (node (lf 8929061900174174208146) (lf 8560226090190170095654) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 2056395) (lf 3547567)) (node (node (lf 13624500363) (lf 1062965521945559082) (lf 13624500363) (lf 13624500363)) (lf 4362510381) (lf 7852564517) (lf 548908)) (node (node (lf 2080563219) (lf 1062937482385784844) (lf 2080563219) (lf 2080563219)) (lf 13893214411) (lf 16577896691) (lf 918817891968090136)) (node (node (lf 12148056197) (lf 8560226080294565445652) (lf 12148056197) (lf 12148056197)) (lf 1008921229322191048) (lf 17249059040) (lf 1008905279020367916))) (node (node (node (lf 4630585349) (lf 1004417075240370184) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 9002839868166017318962) (lf 31339638464533) (lf 31339638464533)) (lf 794719) (lf 3408225)) (node (node (lf 1171471) (lf 140753327775852) (lf 1171471) (lf 1171471)) (lf 17114325151) (lf 15638257863) (lf 229392)) (node (node (lf 6789122479188201341064) (lf 7674611223571009454092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 130305886871693) (lf 1103514964915290292) (lf 116553870049308)) (node (node (lf 1908901) (lf 936842191719497770) (lf 1908901) (lf 1908901)) (lf 8117540287063797563540) (lf 3457297) (lf 1144027563506122796))) (node (node (node (lf 7231862348606289805445) (lf 950363984509779982) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1098979476296319140) (lf 8781713142954398154832) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9445746397716005191888) (lf 3375473)) (node (node (lf 1225023080250851336) (lf 7674593206973476683784) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 117111478853765) (lf 15906726091) (lf 139646432804880)) (node (node (lf 1302559) (lf 8707908114877520871436) (lf 1302559) (lf 1302559)) (lf 100949364644900102929465358) (lf 2056379) (lf 102262098051100)) (node (node (lf 59926403964965) (lf 140751448309840) (lf 59926403964965) (lf 59926403964965)) (lf 1728663) (lf 3522847) (lf 900818889574252596))) (node (node (node (lf 13490004103) (lf 950350791846445092) (lf 13490004103) (lf 13490004103)) (lf 34638576115755) (lf 1892515) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 1153049057083326472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 57729259970569) (lf 69826572574823) (lf 918817891967795224)) (node (node (lf 15033704606) (lf 8781587005880947834894) (lf 15033704606) (lf 15033704606)) (lf 44535523123217) (lf 140754267504860) (lf 8053981212)) (node (node (lf 1958079) (lf 7674674287159932289060) (lf 1958079) (lf 1958079)) (lf 14564368537) (lf 3260715) (lf 927843783054721082)))) (node (node (node (node (lf 1335431) (lf 113257214492736) (lf 1335431) (lf 1335431)) (node (lf 31339638579237) (lf 8707691958588081111082) (lf 31339638579237) (lf 31339638579237)) (lf 6510321749) (lf 3342661)) (node (node (lf 24740957921293) (lf 1062965522482430002) (lf 24740957921293) (lf 24740957921293)) (lf 11658630516849915559964) (lf 15638241477) (lf 98960341893155)) (node (node (lf 10268893319) (lf 6272631652368769122316) (lf 10268893319) (lf 10268893319)) (lf 13893197963) (lf 9224480056519836713138) (lf 83570400428056)) (node (node (lf 161635054706722) (lf 882795697656070180) (lf 161635054706722) (lf 161635054706722)) (lf 123159329734856) (lf 3219847) (lf 13422362668))) (node (node (node (lf 4630683653) (lf 950349690724188172) (lf 4630683653) (lf 4630683653)) (node (lf 7852171301) (lf 1153051259327840312) (lf 7852171301) (lf 7852171301)) (lf 1843423) (lf 3514795)) (node (node (lf 10671480971) (lf 8707493781512778776584) (lf 10671480971) (lf 10671480971)) (lf 565315) (lf 1908841) (lf 112155286536208)) (node (node (lf 7969822190145161576584) (lf 1153014972490792972) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 130306155323533) (lf 17114783975) (lf 98960341893148)) (node (node (lf 1908873) (lf 140748898172970) (lf 1908873) (lf 1908873)) (lf 729111) (lf 3227925) (lf 123157382692916))) (node (node (node (lf 9597689991) (lf 1062965520469164052) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 1153052362060709992) (lf 1515577) (lf 1515577)) (lf 843877) (lf 3482023)) (node (node (lf 12013707411) (lf 7674674271766769500168) (lf 12013707411) (lf 12013707411)) (lf 8412670170696942895236) (lf 16846250155) (lf 983056)) (node (node (lf 10551960982613777367054) (lf 1153055654421626892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 131405532717255) (lf 16846315707) (lf 116553870213148)) (node (node (lf 3020201997) (lf 1099008062188847212) (lf 3020201997) (lf 3020201997)) (lf 2023575) (lf 3260709) (lf 13422362688))) (node (node (node (lf 900803497552822404) (lf 950373881590972452) (lf 900803497552822404) (lf 900803497552822404)) (lf 138001260109995) (lf 1990851) (lf 3383707)) (node (node (lf 117110136283283) (lf 7674485122781442850828) (lf 117110136283283) (lf 117110136283283)) (lf 128106595147973) (lf 17114718439) (lf 10200907800)) (node (node (lf 319523) (lf 828750302298963988) (lf 319523) (lf 319523)) (lf 53331750395977) (lf 14093884496544902529118) (lf 98966650126366)) (node (node (lf 1071961176328683662) (lf 7674701308757696561188) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1007691) (lf 3195187) (lf 7527172404258653405242))))))
set_option maxRecDepth 524288 in
private def p17096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e446142e1906a20dc1d583ad11ce128c565400b80122344005818904261464478821101be231412184ed02fa125c01e81950bbe194c2e080e101b216c41368153024a22f417080f68c8706f447545b189da002c0c4800911a205f410982110a32036406f88f1118a125c01e82430a4706542ef86530b822aca276c00911a20624267400b83120024468800b099f077c0ea81e1117a2364476847f811a13640e9400b831211fc00582190687008c00a80aa85c300ac00a8023001223440be8497007a06542ee86690ca220d441b83ab075a239c17088d909da128c47684cf0b6213aa170c1d3154e11b426f82e106861072276c3ad11ce0eac01580150012234424b82e1154a0c9447684e7899e13aa005c8bd048a23140a9847f001223440be824711e2125c10d803d032a177c32985c1031206f40d688eb11ae086400a802b01b203e41d688e7075612bc0a9800911a205f424b803d032a177433485b30bb619e432585d90cee179432180a9064a0b8416d84a305e223b426284c30a46002a23fc18904360914462824711e211bc23c847f0a2614740de88eb035a235c27388ed001223440be8497007a06542ee8669095e177c32986670b66176433b85e50a5213b445e81530c8602a419284f28c870024468817d159d13b61d68ad089cf0024468817d092e00f40ca85dd0cd2194425785df0ca6199c2ed86790c9620d441b852907560eb447384ed001622f402782e1064a0d0c2758a67099e074c46c400b801223440be803d032a177433484af0b66176433b86430bca054c56c800b000e11a427380a895b312bc00488d102fa0682276c4c309da0bc419282d895af0ba40164ad5857e0eb41664a6589a22992324c4a1001223440178041007a00e447388c5117a0b041d9864895a705f424b823f031d2b0647784b109a22b02568c8e7009e2a92567c00703412b364738acb86820b82564c3f507c12b1e0be818c958b12345304ac3829e05340164ac1830217942f881a1000e072a55fc4350ae92af621982e09577134447745998b32003a558cab111ad2ae60a68284956f05fc101459d8b3a003a55ac51911e1166e2cd85e515592ace07a812504d92ac60bf819f033a12c402e88ef03f6230a552c3ab075a239c3cac2c10c930d1417045fd87ea0ee21a0c341066610722bdc6770bf915ce2b984090af5182616082e08b630c9405645a38cee17922cfc5a30bd1135626781c88543135426b841c8077061425485190336005410a40098366237c00488c5046600ea14fc5e70cf217ca01dc1ab0076238c32488f10952061414f826f04e223741258aa4853f235c01d88e3053e23640d988df057605fc00488c50b3e22f40a981ed03d623bc46184b100ba06942f2859b0c120a822cfc8d70c9223c4254817f001223140c2859e853f06cc46f803b11c60aec46b864911e212a40bf8009118a0614139829f117a167e026819b036e092c47588dd095e036c2cf429f82a602140ec829f038e023c304403b91ae05fc00488c5156223b40f488d903b62acc017804d00aa22f4473835102a60214248832b0f2a00ec05488dd0b62036c13a859b0bfa0802559c64911e207a446c84a911ae05fc00488c5030a066c0db824b11d6237425780db04ea167e10085ff0b3e179c0cf4ab18c9223c4479c56911e52abe160805509560b72555c2c100aa12ac16f464991ae05fc00488c50366237c0db88eb0912150c2578aaf07560eb447382c100aa12ac16f82f1098a2aac3244aaf836e06cc46b88eb095e237c2a1817f15561224331852a955b05fc0cf4aab8b3617940cf408f8cee17c2004c18500a2023c47684a5033606dc10d824904a623ac46e88f10912002230dc5e7021f19e42ff408f9556023a004c515030606cc00488de811f186c45e8051030a066c25584e5015602d4011808f021e10c41a4461b9556078c30d4aab8366237c10d824904a6237447881830a2a123c004c1ab036e235c47585430a4e198c2cd85e50bfa0c4400482048c37026c02881b311be06140cd84ab0952239c478832b09ca08d43ca8351886a0d4201dc03b057e092412588c511e2054c1d680a9059e16cc334861a842f146410b4aa9892600f40ca4aa789c2025c0e94aa58a32085c00a819a954710ac1f98458954301740d04a9f8b6a2a7633f85ce9537146454cc24b0a6d291e468823d118928ee51d82bb148d2a5e02d831091d30afc02082cf059623a417983ad118923a647882f311d12a5604b841c952714ec2a58a91857a19bc3388612951f197c3114a8d887e0e8c1f983e0951710fc1c8831706c9211e04680aa908b211442383e089b7136c2824a898ac2157c2414a8794de05bc26ec14900590c4625781a286170c441e6830a89b7137426d841c950b0ff409e4a8387fa04fa317c67b0c5d2a062118155089629fe2e5867b0c6d29f618f836a8c5b06cc48445a78b4e18b253dc26b020a04f253cc44105ca0c5c1c7836494ef10fc1c98a7585ca0da2539c55d0b1d29c621f8395085a115a141c5570af105060fd8286826f05041e8813685030a0c20d828094df04840a3816e94db12742654a6b89de13c424147b3851e0a6c3d94a69829605a23e0c07d06191c3e21b83e3083e1132130c70f0fd609843e04a678116023c20e4a65830209cc0e44a6381be0852530c17d0321) (ReplayFast.packedGroup 6 0x10fc551400d88620b441db400b8cea001e31f85c6800b126c2794003811e238c00588dd04e2002c46e800311e2145400488d1092e08b40be80a911b2001c46b81f303e202b447788c3010e07342fa86690c021914103800d08d212b400240078152236400588dd000623c428a800911a208b40be82030c06194c2f585f70102230c0fc88ef09a212c40034081810e017404081cc8153002c46e800311e2145400488d1045a05f40f581e703da230c46b88ef00ba12c4101861b0349000e00488d10152000c24988f311d902a604788e30016237400488d102fa118c05688d7016623bc0f681f911b2230c13b805d034a179c33c85f3015102ce00588dd011e238c138800911a205f405688d708c6002c46e84d111b207ac461805d034a179c33c85ff08ce089410140ad83ce07cc55d88d88007000c04788e30016237400488d102fa02b447781ed03e607e446c88d7118609dc02e8087039a17d433485e9033902b625884ad11ae00160d788ea8007023c471800b11ba0024468817d034223b400288ef0006191c30785ef0bf202b446c81eb03ce230c55088d6800b023c471800b11ba0024468817d03da07cc0fc88d911ae230c056805d0bea167c0d24003834223b404788e30016237400286790bb617fc138800911a2078400588dd00122344112817d0402000c0ca40ad82fa09dc0eb84d4800b179c00488d1000a23ac0cf81af11ad00162f381a111da0024468817d0166237c0568005008200f423488e7118a144c2538251076614da059c08f11c6002c46e800911a205f410f813311b209dc0eb80b309a902b600588dd001223440be8225031a075446c81eb03ce230c46b805d015a0c420d0c6490016237400488d102fa08940c681d511b207ac0f388c311ae017423d418d8016237400488d1044a023c471827102fa06542ec86770bca17c40e4827311b2235c0f58aa11185001e0d280070399023e04781ef11ad023e0f488d90016237400488d1044a07540f488d9001223440c6808f0bb2230c33b81fd1581067e258819e816b025420e400b8312002c0e580b5001607a446c81a1001223440f781f511ae023c461400b816a002c46f800911a209bc13c88d904620754170818c816b085c12685bf117a00244688835106e07840ea88ed11b209f413f80f9049a16fc45e800b11be0024468817d011a02bc118802f009e239c24c80ad026502c60588013016909ce0f380a911b10936471800b11be0aec3ce42178312072c00588df11c60aec0d087af04e62364151818c8397002426788d08343002c46f800911a208dc11c88c511e2062410b418d801223440be818c811f01740be824d0342117c231818f011e072a126c17d0bca179c33b86790bb217cc0c78461039506360c78ad3031a124c478864911d9085e06f824d042d072e04381ca859f10ac1dc42a38bb219dc2f28132833f05f40cf413383ce2ac2056c5e50cee17640c940a9801223440ea817d09d9020623181a480170024468808111da078400488d1015222f401c80ad0a4623c424b800b04de06240be84e7032a17742ef86690ca6182c33382a302a604cc46283ab048a298c2898528816717d433485dd031d02a604080ad0a46062400488d1015200bc020803d11ce2314160824514c611bc28e8579086a2af2054c0ad09ce002446880ad0a4623c424b817d032a1784319861d016623640468847016206f4027804b015102ce2ec86770be20204476800911a2002c137817d09a9023e04785d88103002446880ad0a4623c424b800b04de05f41678081029e09f413d88d911c6139c0ea80b3032a176433b85f109db299427681c681670024468802f008200e447388bd068a02ca291c189048e146410a42cf8aae002a054c32511ce23a44754081815a00244688835106e0204192834101f2239c45e84990082148c2df80a90b7e0024468804109320afc056817d09ce04cc0ca83ab0bc20b3c319861c8b7f00240ef88d081530024468817d015216cc33485dd09ce0652291c085010623640f588c28267054c46288c9048a04cc08644e783120024468821b047e2ad410a4081810213640568189001223440be81e703da07ac46b88ef118612c402e84f308de1214251821511ce086c020847b832606840c8c5a30bb1020600488d111b20754040802f11b2002c137828703220b862ec86770be20024468817d03ee2aec0e441918c86002456288d08103002446882e111b2075400580b5117a00e4040826f001223440be81bd11d6071c246819085c3236417080af11790b8600488d1007207540568189106a20dc29184f308f211ec26b8215083a09141238433118a23c417084e70e6d148e056800b04de062400488d102fa11bc2428215043609140ca88c50bba139c334860b054506462fa86690bba0642056c023002a0384056800b0012234441a883703be07540f088bd11b223b413f80b301f30cdc1a3841c815b002446880df118a00f4005820901c203640158015004609bc0be8835106e291c05688ed09ce148c47884a10aae0a8c30586690bba16fc0ca80f909320eac56645238012234401e817d092e148a2d8c2e7061d139e0a980ab117902b606f8009148e231400a8023001609bc468817d09262aa42ee86690ca2182c1518153117a211c05688d9064a139a276c08711de)) (q (ReplayFast.packedGroup 6 0x2b661e883dd06192b4e0fd816e883f051c09081688763107c1d84ad1862a0d5a567c55705092b3620b858e8c8f048c323472787ca0fb439344398a761d421e3c439078d2b2e23c84f2958b11d429b4ac180a212de254819a896b12dc25a83e0957b14041b34abb894a066a388c53b0e212ad61fc845a95670fa42c0411181d60a8a086c111002a0432558c0ed05452aa6009807e954f01340554aa580ee00b2551c31701920daa550c27702510b16162841c95370f7c0b74a87809a066a540c07700f600b253fc4c70992120a53ec55d050929ee0e8828694eb02f40ac45e38b82178a060c02d029203040b34a738592244241bc83702b129c617680c715150b0616484c1129a0b044ac4a6f94fe1132534c089015529962ae859294c70f6c1874a47896e29b2479c5510af123c6172836291df0f3c1ef813891d710641a64649809e129c16f43b18c920ec2474c2df09460d32473c16f017f02fc062802c91bf150c4e3443785c610da46ec1a700c5235e1e683dd0279234625586089193047409f483787860d5241ac2e507351ebe26984f28f330f6c1b5451d8a3a0ec239bc04f05b9174617180bd0ba217c417e4681882e0d3a33fc04900fd10de05e8436803b0074084467d8aba163233dc5f3083902be19f80ae8b9301142e44679809602aa33bc319090515fe1ff857e8ce3073c143466f94ce02ba300c3f30c0119b629d857e8cd309fc20e4667829605ba314c04500fd008e01181088ba3174431484368ccb006c03f465f8a9e10ee29d843a8cbb15442cb465580920b6a329c319083917fe0f982d10bfd193e211844d028a18d454e8158815302a40ac41c983921132324c62f0c6e11322d3c5a70cc1191e090802c8c8b10641b54643862e0d8a31fc0550956066a31ec5510b19162e2a8858a8c67014c16e4631865e1072160c49f058118ae0228049076d18062158456886f10e430042d587460b52151c4370545189e2228a868b0310dc540447b886e11ea0bec17d155110f61fb8a7a82bb10f40ae419d82fe0672102c1830409080e0c182028403060c10041c78302071a165c2bf05950b3615f82cc831f05f40c7435588720d521d8c3a107610ebe1d083ae889f10dc227443b887616020acc43d02b1057e21e815e8b0710ec2c1457f887615fa2c3c43b0b0d0d6e21c835a86b310e41ac435388720d4a1abc43906ad064e0be81928b7318fc2dc400f8cd2003a2cec6790b39189633c86648c3319e430c45db8cf2176a2dbc65f0b6d188e338866e8c4319ec31245fb8cf617ea307c60f0ca9187e307864e8b83183c30f45ad8c6616b22d0c6530b81166633b8598801f1684007461d895e068e0bf81a287cf10dc1f3415b887a056a225c437089507ce1fa843103e5161621d8584833f110c0cf44678886119a30dc4a9153500ee125803a8c2f110c53942d9888229f20cdc18503350b0616082d885bf0b0416f451f874e147a071c3a901c5117621f845c88b710fc22d4459887e116222bc43f08ad0eee1d183ba876f0e8c1db4323858a0c8a16dc2c105b50b7616082dc86cb11041b241d3830e074a1b3c44106cd0d8e220836286d311041b4436b88820daa2c9c4430b25162e221858a8b1f110c2c746158012234210cc189043108560c482148423062410842138312084a0b6c44502d9059e222816682d311140b4416b888a05aa2c6c4430b19164622185908bfb0fe42fe424d8a7a093223fc18708fd182e0c38aa68c0b0fe45384603888a29ba0b7c44502dd18060ac840106a917fe2b48350833f14fc0cf45fd887e10b41ca8458834b10dc0d245f98cbe0f0431182fc889b10dc226412d87ba0c3a005c12d0016152a2fbc317085a0e441a445f5870e143a2f9c5550aa6120a2f8c6710c410b8620582e08bd719fc21d867d0b010ee621f83b8820b0fdc08243b5888a032453a42d5876a07cc16a84f2815b10f405645298bba16d2214c4290a5117a6288866f0ce2196a2d2c605001e18cc2d243218846051421e8320820b14d408245e58936120a095c11502550c6e0a7831b0839178636580a10f4116ee30b85ba8bbb19fc31345d7808602aa292c3a107ca03cc2928427076107ce1d181f28bab02841b880d4801b0e8c00645cf8cbe19722e5c3a3086614d42fe4105874610cc08245c9808e09722e3c4350aed170e14c87988a3b14742a44107820e03fc01645bf886615e2294c0a102a9148e18b841c815b056c05682bc8a3b18bc33644fd89fa144a1e3c2e30cfe18c41e345138a7a14fc24144ed8c2e1852273c68109ab197c31544cf80ce04b2256c535086615d223dc3e9084611320a0c141042d11a622282b514d1119e2ca83b9885e116a082c105077111261f684c10a950f9e1f383870891118e033800288c3019c09441a588460692167c3a3059d0c860d281150c82056c188c6170bad0b8620d85748547108c1f581a5025609e631c82778ce2170a139c42f0aae15d2047c4450562023a126c3a70ab2147a10bc4430aba0ad42c9420787460ee20f9c2d1076907c61d183b483af18fc31e41cd885e15d20e5c4fd09fe120a0e4c635035f19fc33e41a587d611320d0c2e5061d067e259858a832b02f406b418d8c7e1752099c67b0b9502ce31e863f0ce902b62e7867f0c2102a62e7867f0b91023e08e8a68810f053c190841c8103) (ReplayFast.packedGroup 6 0x14a42ea435b81ba04221acc07d0bd10d5e1ac8357078215fa0afc15f02ba0f0c1e2840108060d6c273858682b302f40a281590ba616dc2ea48258062121c195881385ee0b2a3fec38710260e2c41247fb932608fc4c4478b818e1e2a2a6c7fd09f21fea2a3c0770a990a9e153854684730e8c11c443786ee10da597c7990b21138e18c84e294cb140c2c1c2b314c909e654e81af0b0616142018b2e825309e40944b7995822a4c2bc4b7787520e9c10a4a7994f207e41c7478b862e1e2a5b6c07d16e9099613287068a8309ac5b644b9897215025bac3fd15b204f2162c3a505892dce371837b10210e1e1c386e3071a20521c4c34f06a20c5c1ce437387120dcc373438787120e1c3754b71874e14da5b7c31706cd1f061fe87c08d17069c3454b6d80fa2a12291c4410a452dae07c857896d31864325438f862e0e3c4784b67856613f241bc315017a20da59ac4c1166929be2118a6f161d19c6135867096cb014c184462b958618aa5b1c4f90eb92d863ce82950fb52d7e2728b5d8b2e15da304c4a30c112d6e4df81db13c115c62d181a2833f067c5a28a6d0ae11c36133870c8767014c1d9474785921d1a5acc2670de1183e1e683648beb183c2f7437f898217d217dc37f05f52d5e14782990f75038e07d80e28f7f0a643df475185561d425aac3fd02060b5a153c2ab054d2d4e29a82ce8a1b0acc23383cf0c791096212850c96a30a6c37f4b4f816e29e25a6c189030e0a022dfc5350b7d2d2e14d879a969307d42c94b4782a6247259ec4a3094207c2406c04b0215201614a879c900320041c383731019200640083791009038e0a680e291d323a41a5467180f2040409b462b8ce200b22e2c5c502b9137605e896085af0b5c31584dd07fe015a395c42d07222cf4321472987221162392c3fb08b11ace18c81d109c5169e28785a706b11abe357837d07161c92357c6af06ea1aca35ac7290e560ddc35a470384c6099c3814ad78aba0acc53281ed050d16ce299852f0905109629084e505050bee1f6842505920ebc2a182fa8b3f167c2d94a918a4215122f5ca910a9113862ae85eb050e0c8e2708322859f0fcc16742c385862b5a132c2650f792a7e251849b060d163e0fa858e8bf30e1405184e90659171654f80d48017002c2fc85c4968b126c2654af98a6614bc0e545318a62081a565c23d13f512d625a84ca8a3b0f9428e48d180aa2342552c4a116752a560cb825c9527014455d447d95f2095a238c47108fa13ca52cc46f1595295626c81d292df130452a42e985d201dc18648dd938e260409388ca87970f2c20e48358942128c1dd47dd85d20c3a3c5c2ed06d5197e2a88576855b0ab432f4789945a076c52c4783861a20d4185461186ce0dac172839e8bd7110c2ae8a95050d0b562bc83f505a90a9e15387dc8a8f1e0c2a3878a8bd30fe41c981a0815b0aac05683bf1525152e2f4854a815b14ec15582bd015a184420185ea80930fe41c982e5060e0c3c0248aa488772a740d7815d080610ea005c3f1001518f62ca863c8d1b14ec3f6411b92d607544b740e38412046c071468b823e018a2a6c2e911b9151e153878880e31a34345802c80df01bc0008070877b151c1de854c95a314ec27c858509ce2b425a1c25d04aa146410c4b4185622b6a29ec53d04292cfe1fc839308b10aa61548750967b0f3422c478985521e2259dc4d909e52ade1118ab68767129c1d94af5885a2bd2393c3f10e4d2ca61f98b289583094c560454f8a9e0aa421d4b398aae12b259bc20b04992cd61f383870c76173c2884ac987462b22599c14b088a155c21a841c96630fcc21581f095fb08dc4c9821f13152bee57e8afa965f0f140ad4b2d831607844944b2b811a074a594c42b076d1dee04f80a10ef50ece1d982de964f0fec2334795809e128c3ca4b2584920a12591c1e7097921d65868b1510e92a5e0c48187051105fe0bf8a96881b103c2068b21850a2c7e0f4828888e711cc2794b1d8f0a1fb415687da801704540054b1b8ad20972293c1911625145628a85268f070aac15487829633016c5884b1780b6068a58ac443087e165a2cdc59b0bb12c4e02e8b118962068a065c08901952c3e0a2842302a92c3621f844502ed2b1e30f85ee807300e4563445b87f6116a585c03514c119ee2e085ae893f10d433d4305860a127c02482de96130374048802c956f145455b4b0789b212942794b058432096a581c433086a1822580c017004a02aa127c4a9049e14da57fcaff13e2077c49f4aff83b207544964afd83b207544924afb926e077c4f44af984ba27b606f8218927724740ef89a8925324a40ec81df13d924a649d81d51251063e246818e8bc3178439a4af78b76190257ac39108ad2bce48681d512111b76052809f0db9263e5338678847701cc016423994ce13740554237931e08dc4fa823b130d08de11c82371321263e51b898f048627ca578c0170032144a577c42b07e6116a576c05107750ffe0288055076d0d4e1ff835295d706a425e4ae9873a00341cd431f8c060c7c0b7862708320bb41b2431f87ba048c1b2831f00592b9e1b4836707ba10640b7400d87ea0032572c47309952b8e1e7820689bb012c02783b682db107c0b6816b02461372570c5130b212b7e0268aba89fb163427e858e889b0fac2264add882e0d2256dc14b02d5))) (q (q (ReplayFast.packedGroup 6 0x153c3c58643016e030c06b802d00ca040446b416786fa057a060c79f07fe0fec3ce80c102ce10bc59f845906da1b2c3a6815f0f45059e39a816702d21b240a588050d9905a60b385fd062a02c43ce89f30ef2052c0b480a108c105a614787b082cf17f405887e907260c441b7877b023a059c0fa816886df01f42308a83062b04743bc43118d9e1b2436986d1023a059c0b480b7054a0dbc36a40c187fe1e7c188879d0bfa0fec217846708b21ce434e869b0efa03042e143118bfa0c4459387b4862310bc1fd8b3f08b20db459387390dae1edc0acc0bd02b20f0c18a415f855613e418880bd02bd12460a58469056a0f7c0a0816a87ff1e7c1ff86fe891b12bc246899287ff17f41ff4191832205fa1ffc0b10f421cd4365879d01420ffc48784618c5a06f41f7848d12290ffe13387aa87df18b40de81ad0376245448588b902fe064458543c187de11820eec1dd0caa04da1d9c3ff096d0b6e1f780670ba10b364f681b704b90b2e0db8256857f154c55f8a58853f00dc1e041dd80a60b6a07bc29f06a9021619d80b08077076c042899b13be07744da80f705e202144cd84e5036a06ac46389ab006e016c15f803b1582092c10d82cc857f02144cd81b7137206ac4d584af03ba26d40da88c7006e03dc24882f1137a08d415f8543098a192c30c87d909d20f0201fc03f15a90776042899b03ba06d446341dd876626cc042899b00aa12ac0cd821b01ee0bc40ee89bd1582092c4be89b10066049c06d81ab1356016c16543b3810a06cc4cd41dd810a266c0ee81ab1355077602d81dc840b036c10241dd891e02144cd80f705e206dc4dc8543095e060637b861c81ef02144cd8181118e06dc0d581b3137226ac4d98487095e07744da84ab00aa0b7c0cd83ab043603dc4de85430a562c5c2d1866281ef086c02a84ab05be0eac1d9824b12fa26c4019812701b603dc10285bc83bb02144cd81b7137206ac4d584af0302231c02d81b3136600dc17b81dd04360afc4de8ac104960b364be89b1024e036c165c06d040a16a215fc21b05ee121c2a182cd098a25f432582490c4a14544d841dd89ca02144cd8181036606dc4dc88c705ee26cc01d89bd046a150c3eb4181810a06d44cd408589ca2bda01dcac1095212dc543802f00aa011c1658ac7036e06ac0d981dd137626044e788df11ba26b40c08085057e016c03685a90b32036c01d89c083bb07744be89b5137226cc4d582f7104a049c02d85ab8b8216bc03642cb920a245c48888b9036e06ac0d98491122a242c48782f7095e016c093806d0b5616bc30c861f059613a426144d589aa24340ed8916961f266c0ed89a495ef07840ea89ba899f133c3094ac79196077446344cf899e06d40ec88c6899f133c309c1d903be266a267c06503b2133c4de8ac1036625f409b86ad0c25133e0ec84cf13bf06cc4d944cf83b206dc4dc8543099d1bde56384c48d5b049c35646b18b4605fa356c6b10146029435646b18d62027c37b476d83b226fa267c4cf013e028c3b648df93b20bdc4e746ed83b226f2342c1d91371184e0ec89b28ba7277c46f89d889ab078c0ec89ba899f1bb405286c4801704541f8826709820e2c033800b099d0d5e03382670716130415e86130be209dc17ec2fd099d04ee05f862681830474338826b13ea04fc09d839900e603ec0604279855609e2188c3110d0a174c26a80bd09f20d5a576c05515d92b4e0bd8177023a199a568c2ab064119a613e8668959b2b345974acb82e61162513c42701da05524b9c433083925c608e82b10ccd1fa61fd842f08b101e603c813c8bd317a4227474d8e9a1fa414d87a890270f6c18443c18916204a1aac14b0aba0ad41434315862a0f041aa48c3918625ca2c2c53b0b09230e46182f712e1236651382f711b1280e17b8a0295370adc0648593082e106c1b583dd02dd28de5bb841c93eb09ac4f9c07d150502d630584d9016a074a145c189030e0a2a212c4250a891fee058843514cd09063fd82411595267e11f89f2845308a42c342cd8066122417b83ad059a2da42624993806a2c5c0c88a609323264450384911405264624c84931495262629d80b2930f047c2a34729885a1ca2329c6530905153e1c88b6e83930fa40e4854e80eb047c03a8a8293072a6c2c9497f83f205ba41ac17b02d1201614788048e6f20d41dd8207068a0fd439b497b92f625fc11a898292f708cc12089c882fb07840be45278a4e064a494c36b07310896494823d047e08944c849299252089c12089f49253261c114898a923f24a40f181db123d146e28b851b04b503de06d80f68487125c121803d032520de24681928f870adc28180c915cd133e1f784ce8f07177454e8145106d1c0e06d80f48cfb1e0c1cf42e785ce0c3233dc31d06d50dbe1b78ad0815305140548b0e8c2f108c58781330c6e113a2f4caf701a90a7e15a814b0cfa185c1ef8ad2840b168c2bd8b1708ca0812037c48b05ee01bc33d82ca838f071c14f8aac87cf14ec3e140b387d213041f380b30a8916de245817f077f0b2c30c85e685fb0efc1e182fc8283052c2ae814085af0fd416b44df89be074a2c3c58713ea08c451b4587843a08944fd457f90d621b420e454987e2099c2a4422f931208bc4fd4529934e25ec1d6899e89cf154421785950ae910863818260880710841c1844e8783) (ReplayFast.packedGroup 6 0x52c2ab846983d60a1a232c3170a061e642c144618e961f9414d87a4827304e40f081e3124d04e64ab81df141903ce1fd8171023a04e2077c0f301de1bca22fc3cd079e12f222dc557051111262a98218884f082455c43e58aae082c297851b0a3d0ece1d1897282db02fc0b6419f809601340cf43b187ee10cc0f8c63f076607c21d2c4ff0a7e160a160c2c107710d2e28389148657156428b8592847f052c1434235865608fc11a899c8657272411889a68653155c31543278416147a183c13d026e04740bb4305886614c203cc26b00f109465988633059d08b615a83b0840706d419c8aab036e0c3a0fec46b08e5067621a834a832715642ad81cb15c10076008801c81e703cc075871a8047004c01140ef81de1d7a0c8c17108b503d607a832b115d05f60c383a7074a05f20c0c187074e0e9426c84a5090505f626c85e481eb0c9c19440db8496024e20984050af100e60a981270ddd000601c8831000221e406d8ac110ba00cc0d581b3036e2224447889500b612bc07a889305ee024c2b885a881eb016c00088791582217401983a3155618fc178821b0496024c1f2888c81b700e4000887908260e8c1e984050792226c0d581b3036e222444788950912150c06d88d11556080c18740db912a12bc418805b11260bdc0c04039800206d443c4035895e130a005c1f702dd0006000888f035a22240de889501b620c40058497006a00e40c8819281b700040dd888e807b0bdc183400b9136002c2b4889c8017109c44b889b0002223c0ce825110ba00f40be85df0b42002c447889b04a2091c4468413082a0a2442e80db03fa086c07a880504d61c020fec12502f621920cec89709260e9c1d18537093a129c4498041112a00044478a61037606b42ec88310d62222201cc21b045a1192000c001111207bc20a8413050e0e9c1d4821911220aec44682710fb5000611880390bb2168c0008aad033a12c402e889903fa215210fc3a3075201142244203867215e201cc203074600e2000c3a3043e00042f385db060a00e624c84931126225c3ca884103be00e2182c0010bce176c10f8203832600bc01a803d1062217423088648003087c1d182030af61764000861d0346225422f8193008200d44498305106100061d1800100b6064c41b8831093222541828892843f086c10f846596ee2232101c891082a104c1d383a904620a1c10c888d155a09c4232820288c30e8c1d484498262042a21dc4271106076c43c442783c2075444b442587460ea440643cb87920f2a1ffc5f509f50f9610285a886570cac4554329865222b21b0c3fd00fa0682114c44107a60d8420e41b9845206e21c4c389073d09061208233046208d44c543b781be042a1d8c14b14f90dbe17b88ec864715745b34141856a0502183c0370b6d01be01b806e846f0f8c11b42fd80e61a2a0bec23d02f900fe24a803e812f025c19142d588660b52171c40709c10b6e35786b48127049c0364027830e004c013809302d9085e23483df042d0b162818a9a81e30adc28180c9159a2a6c2c48982813b0f6c322402b884e02740788154804310bc22e812d07f605ca00cc6a5003200ac013802100e20a6c34c42c1879e162a13cc29b0015035604f80d484e707c412983b684db04241dd423781da0ec20d8c433036105760a2815c845f2b4c5a0422b8642045415d8ab084470c240df830683bb027c48d41c796522b04598419f833e08dc111822d045d0706596891e8373161c4cf82350b0d06c62ab844502960b120cfc23715fa088411589fa831f2bdc587418d886607c20b4c42d08ad056608a82da825b10bc22b40c195060ff4096408f8d0a2452032c4350a45002e00587ab0f3a01940b886ff04ce023c3cf80c10f5a165430285e10162250c0d981ad037606f44968931118212344ac40c180ca0fe40b886ff04ce1cd434a86990a760a3c3cd82b10aae052c14c879301820a1c142845503a2073c1058a7f03d6199c1ee864700f60c3a047c79d00ca05c437f808f0d95030659c827302d21e92047c7a902b20d5c29c853b054a18f43d640658d961eac060842f00ca16543d487ad0a76056437f808f0f360a3c39a415984ce0bf2032c7ab0182116c37f826d04ce019c10d89cb119a06e40d881c1135226bc4ee818f095e166a005c77900161b2c0b9874d0e6a0fec3ce842f0f560a643c9810504d61e94032845706da06342f080b10f4205643d1839305821e7a0c6c42f08ae0db43d58af50c0a1e8c3cf82e3017a059c26087ad0b4e15440cf84f50b1e25e2032c73505321e4c08287a507ca0514217859508aa1eb41b78167051e14ec3d1879b01c6071c03282790b0a19ac32b8683084a0634260815d169e1e7a032c6950d3213d42a7838f016e1e7c21d838b0b6a01920e3c735028a178405887a1070a17144a280b903de07a40fb892f126e254c27b81c682bf165430240ad8b2a197a005c00b0d9610bc1fd845906da1e7459380c105e21de43a687ad0f5613040af80ad0f46097c13183910f2602c43d085e1020a1e940ee8a72801703043ce87790d961bfc3a6800b0f5509b6136842113950dbe15587ac833f15440cf4353861e0c2c16982c2862b0b8c1ba84f906a619b217ec06709820e2c22486730cea2a3c00382fc86231074198866e82d3148421380ed0a39035e20c834880cb)) (q (ReplayFast.packedGroup 6 0x2d7c196400d82220b1c149843316aa13e40d8855702660474223800f0a1a156c07e800d15d2206c0d283ee852713e4088850d08c20ebc38784f90c8216ec088800f07d20dec14942c789f2044428682c687df04441fb84f90aae15f42228447001e1e7411c809f0b2e2552163c3af001e0b1c211844f0c8216ec27c811107d325c43ce80b701a90ebe1d785570222052c4b882b108d10ebe402847286e704140884329801e1e72163c37316e50a4e00787e2834b0e341f74133801e1b6a08bcb47130904460d28133022e0984223800f0526044408984ff0fb5069608b800f0f7904ce007879d001e045c14e87048247003c3f54117888e13e427f83df022e160c0f68354822f111c27c800f0f3a108c2cb8117034a18dc09986210aae02cc59c85750ae6118421a84e50e9a13dc1c08400822f111c00784f90b2e13fc09183d105622d3408b814b099a108c38f86890e421c8c1f4871108f618dc31c862f0c460ca459c846109f614842d989890a8a0ebc38a84bf058e01ec17344fb89f20ac40a5800f0f3a111c2ab82850416165c34485750ae610d438b81fd014a05ec1bf891c89f3003c5b04401814a0cb42008a2689ef003c3f044f592b2250c2a1895e89db106c4bf44218e1a1f9a1e1c08b07850c7e00c831e84c3108413044e1801e1d42218c17108610ec608283b08407080c46840bf803202fa266c56114f503ee08e854101f6040405f854687571ccc007879084f3140c3084033806609e2077c3ab001e03b407742a7854e2c72115c22b0ec101860308a8a895b1404575419586fa0652249c37d0ecd123e354800f0d1d11ce370800f0d7111b6371800f0d790996267891684c30994130443187f623221ffc46d15c90aae00782ab0e59034e1ff890301a625da1ffc0d1019a254a1f7c3810dc90f9e08a83eb0c9d0f8619f80b081ff03fc2e543bf877e1a421e2c4bb061d0f0e1a181508037010c055801b004600321dfc00f0d55006e00d8aa8815f022405743a587ae04f21bfcb0114d602c2008c011003602aa1afc08d154d035e20580d680d7016c03542fb88121a02077c0ef0e090b3620588ea858704740b7416b82f605aa15ec177031d0aa61e788128547191c0b740a78106029a14dc04d00aa0d3a035c03100d50a6625883ff16310a3e0c38a8909bd09e60938702814f00c406680a680831264020805b05ea0efc58840a79626167c053423791a212b431f422b96c61d92103c74305521d020fdc77709f21dca0e4c6c701461dba0aec90512220eb448d415b96620ce40404027804e2952090c0430cca02aa08cc4d711e1040e3e482c90f8d03162a687f680570d7c1f0400f89ee09e4007812504ce00ac0ab811502ea0a6414d810315a208ac151846101ca054c21987ad0aa21e4c06285bf0e6e0fbc487891b092e18b2015c29b0ef2046429584f7001e099c092827909fe044c0818ab1018a00ac23041198232162414c8587001e049413c81fa82332d5c0e48589059a18e431184f7001e099c092827909fe0a6408983e7156215242308521005710cc01541178242051c41a40c5801e02ce2908535046e1182015c4f7001e099c1e881130926081a007c28f1696003c15d83a500562d4400782a5169a09e4062826b05361a6414581770bc20b0a015c431001e0aac14d87ac801f2d441d28103059a19042768635153a0414218814502b6057408983c3078a045c08c829b057a040c16686930d2e1d340a28461074a2d44135863b0b9e18e42f886370c5e04cc27b8423018a09e40bb86cb13e600ac05c82fb0f3e2cd4007832506fe02cc24784cd09c10bee17d87a48863031429642fb8f420bec3cf42018b4a08021d2c29905361e4a145c4fb074a10d4535828315f216142d941c984f21efa062cb51018a040c27b842303922d2c239897082070a6c13c87a6818b0a6c5a884310a3a04740a589710562006406287ad0aba0a2c08184610a4a038c27a83288a4b0b3431b862f09ee14943c941038562052c2ae828b074a143400c8971088a0e8c1fb81028b1f040454a443196a210c413c87b28863006408e89710862038c2c7855d09ea156a2c7c2790f7110c613c82990f2d08e605884310471162e38482c90e150c561ba84c10629143e53f839515020d4a18ac4f90a1e195c2ee81af0629162614c877e8a8f151c09d43ef87de243a2c3c28f0f7516162b086b28af711ac5624205844208122afc3710f050b062ca82c0864f157c19342cd88f613da109c2cd042515c65a6862a857f0afc2b9415986ee0562161c0b1121d0a06161830e848f091c140452d85361de227ec2b703250c161a08b3085c7191c2ad4193832613f2081c10308660c1420e820705c614b433b41fb82f607ea231c38b08c5156e0a582b10ab5093612681ca8ab70a2c47345599512194a081c0fd020602fa29cc055061514c620a816e89b712ec26d452b85361476147879a8a370e44321451581922dba286c0c912e113fe0a582b1106913ee2978b3689ef0a6c3d544f582820f3c03cc10100f1107e251830a82db0adc20f801902d913ae2a88592839700640e544e18ca213aa261c801101e2004401880106ea202a254c2b5045d085e0b9850c83f70ad41aa821703f608ba253c11f027d1256308839a89270394151448d882e10641424489880e105c2ba44738562) (ReplayFast.packedGroup 6 0x1ffc40383751011024e04981b5049e104420283a300722aac1a7832903660a4420a84130822101412980a503c620ec09383a4814b0e8c01c8aab0de21c2c2c580a51091094e0f18842849f093c12980939582024a129c253000206dc0d983a300722aac0da8291060622b4450885f113e22c441c82f7024e09d4389430383b60ca2129c04d030a079c04681eb036a018a127c41508262c82101c84f03c622d201cc1b700720f4c1e481b5061d00e610183a30baa23441ca83030676093c1eb862d04a62a14315817b10ce20b441e803910b518ae2ea83a311a20cec315462d874617542558b70849f0e8c1d3824e8c5711b41ca817a8407175420983a307a610141e482030af1054e426815310bd17560db83d3079206d418645d18e36003c37d457f84421c12236c3a307a60f2441e81e303b221c40008203036a07ac4168853019a06dc416886907a60f24437830d05ee11b2020c3a301620c94020857f0f2a21a40db81b5035621bc416803d10c501062e885d5008200022e8c5f30aff0d7c01d8870808302c419f83a30f2a0c9420a84130822101404681ed03ce175c416857f10d22184439804110c516de2db81d90ba1189e0ea883e8a83189c4f381df0a81189e0ec854087030e041c686be8a8324d40ea892284b313d40ef89fd142a150c50740e184aa14da06ec0e101ba0962243c52d0122150424381508c4b133c48944ff89fe07640ea892a8c3b133c48e4613878603e22fac56d054213cc2b280f88be721c40f088608b8b12d40e1450b8a1614242e245ab85ee0a7c01b85aa8a5326cc0ec890e825314a4094837d0ee117c60da830a8a5304a4361415d8a52077c0ae402783d62b6c01345e5936e07544d045e39346077c48a434b83c60d2c48c45e1940a0784528406387ae0f4c1d48062875f28e40f089f68237046c0f083ae8bbf177c0ed81e113d1177e51581d5140d177646781db11a50ebe1d7811a8bb700ec4ec45d992a2076451545d583aa21821a3c0b101560d1c2b28a668b87170c49c81e3145d170e0ed81d912ad11a623481d90b8517464f281df126517164ad81df1421170e0ea89268913135c24484a109e517060ed895c8b6f24cc0ea89208b6b088439f446988d224e22d9c5b303b6075450045b393ce078451245af811a175a2d4c557146e2b3a2d3c7bd0443003c39d4019830e0062019c2210065163e135858e815f0134057418983121464120450f87f2143a00dc01b0161028608f80a08b4b0d2402780aa80cf2044033871880c7018c016434d94ce2a9a0e0c34d0c1607022d1c5a313ca078450f45a383aa076c4fc45a1801e2d6201fc5e3007d121e0708258886f003c3a743a5905220ac20e429187920e920cac55716d501fe1488487052a0a3439f40618fce00343a1405f9226077c4d0404385e204940ca83170722118c021805f00c1010e03f867f008606720cac11500ce06540078772832b06542da8a9d0bba10da2cfc339073d0cf619e86308b331664374859b870a1d322ccc38307021baa0d2c1a510351626289858286f30de440e837d0dd10de61c683790dcd15860078740890f1cf400787c4806b121c01a42a38ac21d820e9c1d302960a8a2c3c4bd0481161605a81fe8abf157c05e85b50ba915c600880ab0a5a02341434561851a1d5a188c42f0af109ce185865d062107c613981f08ab705740ec89b512fa0eb44de42e38c0a13ca108c0e104fa2d0c108401980320b8a11dc0190475028600c80a081f7006407d437f80320dfa147c019051d0a8e00c82a28517006414545598032156227ec01909f9143e00c850e8277006409d454d8032239a0c9c0190325152600c85b2864700641914547803215c2024c0190091127e00c849e8a830064584452d80322b0a295c01914fd149600c85f2820f006408345138032144a27bc0190c4d120e00c8a6a84830064241402d803200b211ac3c907ae04fa0c6c4f703c2078c4924109843609040848053046a0f440c6810c8213086c12081b901be08d4084451d83da111a11ac235048114363c6800f0e5d08d60978234870f0e1c3fe86e887b30f541ec80f889ff27bc0ef893c89f313e449681e3142513e60f084f889f726a40ea89be89f3077c4ae44f7940e077c4a844cd83c6244a038c39f1225011643f8881083900a61e783db061a0ce41874025808a2d9200fc6a3001e00a400b8025003e01c2253c40915b911a60ef89ea889f0cfc18942f385e62392226c21904b10b263fc87f305921fd2223c1c1065110f6280851a86530ca439a42e3839e0b8a201c4031426076c4f8440383aa078451944019032003c3b543f7801e1da21f7c37d06ee2052148c29d05220a5c3a943e988aa0e7a1d7c1db12cd0dee1bd88fd03c625aa1bdc1e103be24021b9c37303c2077c48b43739212078c4d2432d83b22882136caed04d90c4e3098af285b3283c0ef895880ef01dc3ee42c780e6129a149c2eb05b109e612e80df04ad08ee11d83dd05da189a11dc2d906d6106415141b18396164a094c379071a1b02088c3eb022a04a422640fd862609e2050c3f7087a01e411d400d814204cc006844709f212a405b800f08461e7404f80fd053a1f4207ec38d0bd102861b98292801b003c3f6829309f2052c2be84450266155c1d98313001a10cc211844708060e0c05086370c42)))) (q (q (q (ReplayFast.packedGroup 6 0x14f2038c0b300e201d625481eb06a901c605980a902ee02e405b8071017619c413589f500ea0f7c2968ad6817702cc0bb800f016e080c14e807101521f243e787810db20e0c2af81450f96299403e87d311de039455940b7816605dc05c828b0166003c05d809f053a1d343e78781071a108c2f480b7017a11943e540bb801e0a7a038c00f070e080c03840b9830a061c18940b38aba10bc2ca81cd015a12841598b4d064502a605480b302ae085a059c0a9001e165407b8784815305ec24880bb0266027c00780a90e3a039c30b800f026602a438e80e701ca02cc2e880ef07c602e2073c38d0e9902e600780a90e3a108c3438133089618dc32086210b760a2c3a6871701aa157c2fc80b701fa1c62059c00f0e3a108c04f84330e9a0e342f4829d017a1c1438c853515c62992054c133013e05ec007855d015202e405980e501da03ac41187cf086616fc29a80e681730fc441340b38152003c05985cd04ee04ac2108826816702a41df81450266003c14e84290f9e0a2c40c40a9822a0514099809f08460fac0598155015216042e680d1154102ce099809f001e09bc2be80eb01661a7c35080b8816704cc04f855d01da03940bd800f08c202cc21985bf01cf172c1dd8737070e167c48940bb801e1e1205cc3eb001e29bc1f3832101ce03a405c80bb0b3a1834157413382661ada134c3d50809081650581d5145900ce09382050b7a181c019800f04d1062624e828f03120a1213ac2751466078c49f427583b2170201ec8c5132a265c01e898c84c70f3c531425183c22822126c4f9048311541b94239966605ca0fdc42f04e905860ef8886827f0fec09f410586222cc4251843f074610ac08282a1068213ca082c1cd08aa2cc41678053062205cc21583a3087e0d6c0a5816302ca05240828475090211e418f81070a0a069c2c2410582e605840a4816502962cc40e684550622128c194874d07e610fc11c8a5515f604142a087af09a617fc10384b9001e2a3436d84bb07161a9c1204105888e18042b48b31059e159457d808108560fcc59e83a3087e13fc2848469037a16dc0828251099612d41a08475025e0ea2082c6010ad22cc42b28595010210ac1d1843f05a20b5417f8a590542135c1b183a9020a169c14e822b049a098c0fd43a9859e2cc4029817306b60ea423e42f98bb2078c0ed893685eb280c30a42f385e6238c52082f714890bce17988e105f2290a179c2f505e511b6246860a88af01341a3444d93b2273c465803d1359104e46885fd15550ece199833906820ecc01c88e884ff11fc13f80f882f3106c2078415081609f405a406b891601aa049c179012510161e983a70b0d0fd64a8894f0a0e254a1f7c96112ca141c4b1437986f21d321a6c05d06990eb61fe83f5021900ae2828441005610720d8c2a503610ea60a582b1084e006414341298252003c1bc43a58f960df436c406b85ee12bc03584c486eb2b042234371892e1264526433b801e1d341be8748865b1b6c3f1837d0e990c0e00786b685930fbc40f838b10210b1e2cb8574853f0a7436c40e381c609ac16386710a8d0a263e983150fa9011e023853884071b7410142758aee09962ab84de84a727444ee88cd007a26ba127c5dd03c2075446d40cf81a2033c45f81e1117509363ba86c706e21dba10ac41b0169080e35d80a30eb5068e0bb83128303282c0ef89548097012c4234153830e07442c4410f93c6078450c40f582ee13ea06dcacf03d2116a05fc32d09e902be51f81e3128502960bb8372813305ec1b9409380760992037c2a710f500d62f7861f0bce186417b829f09d200d2035c2f70c96193430c85ad053e028c0354063856e1644276858c80bb01741d1846080bb0174031806f094a00e420883d3067e02bc3d7892880df018c02e83290126026402081b3036a01bc148817a813310141e4856908ad024e02e806315be02640d9806f074e0ea4226406381b601bc0d9805d036a0a4419484a5074600e45558185074e0ea40b981ab014a00040498537032e02fc03140db88da0ca204cc1850826026406d804d03ee15c206dc09903da036a04cc05d07a60f5404c804d01b606040db8b2281b701bc02e8329094a0e8c01c8aab082a104c1d3800105122a64049c1d91092024c41d409980ba06d40c2841508260e9c1e983d5036e06ac25e8181050e07d41bf806280df017404c83d5152609240d581b700a2105420983a707a610941f08a69016204944238325051201bc25e837e80df2a4c12481b7158201440da84a5074600e4555818503ee093407a883310ae228c45388a501a201ba04cc05d035601440da8185014a018c0fc818500ba06d402881ab014a018c0fa83d500ba0ca40c280510132029400084130b26036c07ac41507520f5c2a682a681b70f4c1ea83d7079207644224063882a104403140a5835606dc1e983d5030207b425e40999526092420a8413163e2c92031c09900c5017602e80db07520e9c10a805c81270eb4427405d8126227c1d18039155622b42088405049e0d3c052800100ba054c3a3874480bb079c44581b311420ca4560820303da07ac4598859096201740d185e7021e2adc0f482711151029644f81b3114221341d18039155622b42088405069e105420983d3038a09d414482c9057622dc454887107d207d407a8365115e) (ReplayFast.packedGroup 6 0x2c6c2eb858f037a05ec18585e5070e0a34261400b8016000407a832880170224005833f000202e419482050042154c0084021886a15d42978011867e0dfc3a68129019209fa005caff06510006194800115fe002c0008089067e0082005c435000206443028089017221d4194800b0c0204b41e483cf07a2018c57f8205066e2c041a1880d16662d0c0de802b02420042015c5530ace2c12008c12d07920cdc5998345079a10d422e860509de15d407c854902ca10f4015815680170004044826f06510006044832902aa10d40448565000216542b480b90022002c0dd85c904ae09e4068845902e20414085400b8022002c0448565000216542b480b9008610640a3819d00a601a4085810502b501a61358430808702242b280010652002c01b8afb028a165421a874d0a46010c0fb84ff0a1211a40de85b7086201a411585a1086d01a600782950189010e2ca80890652002c0a28565086a148c000803715f61504103800f065900de0a582b1050d0046194800b15f61654044856500021d342b484ef017209740de81bb08d2142427f81f704d2150411f8207001e00dc36d400b8b2a0ca421a80890aca00042b484f109de02e443a8337068a0d0c116801104ba002c07c8a671666175c079874d064a06f40d6830b0086145403782a502ca01a4007843701ce01cc1ab84930bc901ce146847280df07fc0b1802b00d30c2c0ab85e480870c2c079874d03ee00ac36d8461006e1d0c01e80ed0e0d00de131838b052a1fca015c30b001e081c179874480170f5c1ea8415005607e40054011931e03ac0b88424800301bc04485650ad213c427780b910ea0ca421a8043067e0cdc1a280110bea0f641e583a7000211640158425043e0dfc09281a903aa21fc417887710fa221401b80688057097400f81bd035a1012008c089008601bc01585650ad202e443a8435082a263c12e825b078609ec00880cb035a07fa021c595011215942b484f109de02e443a8329086a051413b831b008610640a680c307f6163c135801f04ae00b410581a7023e01cc28785c481870ca40a282390625010e21a80b910ea02242b28329028a165413b831b00de00ac2b484f109de0cf454b828708b62bec0fa81ef0412082c287855902ae010c0de826b08be2b2a021c329017216dc12e80c305de0bf416d82670e9a1b7c3c380430fdd03461fd83f3076d030e016810102e60c4a037c59501121594194806f03ee030c20c828704ed030e0378329005616540fb8541028a0224277850508ee11d42b280b910ea10d420e80c306722bec13b8427029e143c0ab800f0556138439940c3865201bc0ce807988aa0c4a037c595005602242b2832900f2105400081f7050e07540374079865202e443a80890aca0d1419f859509de14142598569086a299c4c7825d0bae0c2c13581730bca055c19d83028057030c04480b90a0201e401581f9151500ae43a8565068616542b484ef086a0f341ee83db07a600ac533898f04b60544105837e80f329c41c883170b2a02242b280b9065205140fc81f706ca0f341ee872904ee08e421380790a8d030e1c880890aca13c405c8875065210d42a7838f0e56146c22983dd07a60bac11484b50186034457d84ff08d214243a640d190ea0d0c4c7815107ca0dfa044c0b90652111c04480d100da17dc538804f022a046c534854e823707dc2d982a70aae109c2a34115872214540648b0103ee0c7a068c329050a02242cb8503057a0b141ed8aa281130a1405c8329086a02242cb85510af214cc29782bd10ea10ec2238a670b2e0adc06885b2820f072c07b40d1960202ac0e581b109c62bc2044c285065210ec22380b910ea10d404480d10e9a045422a86db16020d0c2ef82c906fa085c3ae8283052a1fda068c089050a0ca436d84470022041c065811b031e11542ef82c901a201f41274089811201b43a6800f050a0ca421d8447017221d421a80110196046c08383fb04d6063c22a85df03e6158c533898f0bae02ac46b824f009e034418486c70d821af418a86c483e709ac21a85790506154c23e410782e6063a044c00f050a111c05c8329022a11540b88b010022177c10c8b530a6a041c0f986290112093c08d80d10d6d0866194844706862c04142843b017221d421a880d0432085c2bc82830892096a10bc4350a5e158c53382170632143a10cc329088e0d0c406806d087602e421a8219094e15e4290800f086e10e42d087270bd6168c1528247040d086619a804f0c920b7c599825b08de0862142c403065109fe18b8abc84ef0a9c15c854084df0cfc57f40b9865202e42d3426994f20fe41e2850484c71b6c1c58758845b2cc42cb4217888a299c2d2415785921b6a0aac455089d051600081d90c4d050617584ac82570a243a64115831e0ca207ec7df0fd61f8c18a87ec81ef144c27540eb81021c94406400d8b6a088400687ce81d30e4418b872b0e5207e430740e78dea1be418a86fc817709a420e40b9853a0a5c3a140b782f209fa056ca3103b22562036c42f015901a658c85ed0b5a134402d806d00d20ddc1c5829881672abc4688263159102a62ae842f0b2a073405684a1064501c605980a9001e15742218071016210d405b817700821fec4c78aa70bae23bc2c18a6506f207b40c783e10bc902de0588b01068612a411681410516)) (q (ReplayFast.packedGroup 6 0x57c1bc8129001e03b414582a28003006c044836d001229e43a68129087e0fe42fe8605010607b4000805d023206d40db84ab061e040c13484db069a134c1664083803629e43a681290c0a17f41fc843f02660df4044836d0012020c02e8119036a06dc0d580550956007c0818077016603cc14a828d018902ce18d852d0ab20a0410780da8107006c53c874d025218142fe843f02660db400581e703d207ac05984ef0aca15a404a81cf01060ccc03e830b055214ac19380ed018a0a741d2407d80f601f40e981728107006c53c8129087e002c0f380b30c0a159404a856909e213bc0f585fd07f20db400480830176002c0e78009029a040403d83528107002c094843f037a020c13e81b904ae08841d2409589e213bc004860b14aa02d404a83d501061012059c01b00160db400480b30c1607041a4804f108d02ce00d800b03d229e4094836d00120a0c0e781d101660b4c423850b059a04e4263818881670d441a4834308da1464287409b87920f4c11140838a56131c1d3849e80b713cc002841e80a70b942208119036a06dc05983d10341006e1b68009026602c402d801b07f211643a6838500a6123c041817301920ed40fb851d063e06dc023408386da01f41b081b7088e033c082405b803604cc1b6800907f211643a6805305ca2a7c3d7806b076a0d640b9405386fa0e14088800f102d00d624480f0801300242178435003704cc041859b0e9a003c1c08400801310bc21a8407006a026c00480d9023a03640048035085e10cc21a88d1036a078c00d813302f6028c0db81ab024a045c52e8a1d00a6016c47c401b806a078c06c801b0ad6278200dc1b701b200d40da81e3086610d404d88d1036606ac00d4117836a10cc21a88d1022d03660048035013610bc21a84070ada03640da811b15fd036601a81df0ada026c06c8aff11aa07ac4b680cd026503660db84a5006a15bc2b6809b086a2cec008c1b30021002601a809b086a00242b68181160e00aa004c035013606340da8433086a00d404d818d11a200240f18a4b023e0c2c06c8a50823f00d404d81b7031904660db85f0806b10d4058842f080e00d42b6856f12aa0e6c08c8aff036606dc008c01100e900d621a80b1085e101c01a818d023b111c08dc39b023307ac0f68610806b10d4058843311a206d40d581b7022a00d408b88c0806b10d40588117129a00d44ac4117885e10d42048407073619f42cb85030c220f3c5a4403592ba24c401a817e822b252445e894f06160362088c38506fa1da2086c4c100e9042e18580d10bc2042c0f082f482170dbc525410984a2295a022c84b03be0112083c66907fe2caa01fc03f048504160f5837a8207114c2d8852481c715cc02a84ab1606038a03cc07915f5040620784150016061c05a852d130e08e207cc3d3074e14ac18740f5890e066a077c875016903a6278815281c723cc2cb40d582061f32040c49b167501660408412807301d419480e90bfa034409984e5000207ac0f681e90582009c3a680590982137400081ed05821d3409985fd01a20e2c03a84c10a22195c0d781e707da00e429d82ad0a9603cc12f81cf0386175c2f140bd87721394216845906da17f406880750982144433085b908ce0ca402c833f0ad21594074843f037e06f40db800103d202f409f8235021202d4071822102561f2a05ec0d1098204cc0778159017a035407340ef8e92003c04f80671171030e228805f036e274a02cc0d100ea1304099838b07560c5402c80c307222d144e940df8ad210bc21f8133016200042fe833f01a2116439283c90b5e1d3405b8463044a096c2bf40d985ee034205fc3a30609020e2cc81a5103101ae3d78119000901663c7800f0e6100e63ba800f104100c60b8872480471db448e401d803a21d41a0401189ea076405f80110159007e22f85b0803b0e8c01c8aaa8037174c48b89ad1196273c03589d8801b272c00e89a9046208842da857f003626140868aef001a1f3c3c083eb084629bc1f38111019a1b6200dc01d135208c4110857f0b6a03940778127022e1f3400d88cc803b0074119857f024e06d4466401d803e2614086801d00460144577802d01b2037c4e18183043a003411085b50afe1f3c350878107d6108c537832107ce0444018827100b2020c10040f38eaa003c3fb40f1880e105c2bb406d89ce01b42ca84a1032501d609184370ec501c6161816a80c301c403a806080e301c4146832881530344260874c80eb139c03684a10b2a007c27e407180e20ad45a680a900e903b614b822080eb01d4038c5610fb61d0c038832881d70e2c4b7409d81920b140788503013903463ef800f0e89032e205814b016903163ae837d0ec1030e175843c8173003c21c405b80b616aa044c185030e002a039c96903c225d2037c8ff03c625d2034c5670839018e47a8957147a1ab44cc405383c6293a021ca3103b62972020ca4903c6251a015ca2d03b22552010c4350a4a008429785748043149424185c68023150c51a400b811213c405c83290002002c2b485970022051443a81a306aa0adc189817b023a163c13582791686007c09d8131026a03ec0d385c4802300040058597011215942b484f109de02e443a8329086a0cfc1a2801102ee2c04020828b0c2500462cb82b70f860d5443a8b01020e0e9c4c78a67068e) (ReplayFast.packedGroup 6 0xd60de84bf006a0b2c290854501721a3201ac00901da01fc2d4868d15220b82019c4bf000207a400b84d9030e07b424d80f70e9a1394288866103ae01d400281bd036e07ac009859700660f84197839d098e14ac0be8021057e01fc28c8517045e103406240339476296c115847b0fcd006e076822b053a1ef200bc01b06be006c0f581e903da000409981b5036e06cc00b874d006600d422a800300de03341fa403583f6010405781cf05761f6c14a874280670d2c1f788cb019a245a00bc01b036e06d40f581e903da004c0008033002e0e6c004834f05f611b42bc861b15822ba200bc00103da07ac00d81b5036e06cc019874d00260e740f3805501c60c040408ac1060e05ec00b40338266000c03780cd07ea1d3200dc001003606340f581e9030e004c126839d014a026411780fb00fd006e0f680130002002404685d704ca15dc2bc80b1108e19e4017804f00360cc40198ae9073a07a458a85970656164c1e783d507b6107418681bd093a084407040338012023413285770af202c4000801303da175c33c8847005e013c00d83310a42079c21f8455072a2ca403a874d01a2036401981c304be0ef433985cf0a2207844d14033811a19e40de8a6d0af609542f98106803707ac0f481e700e6042408783491322042c06b83190c1611b40de849d0312054c28c83af098e1d342cb8b290a6e086c29389ff057603f200bc01703c6232c4c089c1138e26b41138032802f0d2c48b401580a604540ec88d8802700d400d80010162004c00b82e500f6012401f81ed03ce07a40f58015092a19ec20c846d00e2029459d80050946070c1868057048a0eb2024c0b100aa065c02881b7036603b45b6820302f60984487403f8036004c058800900c2111a00bc0b1073e005457d8aaf036a065c0768203036e045200ac0b103da07a40f58ae702ee133402f8b0713a9004e00d80b1006a005400b8013000201d401f804903da07ac1328a770e9a018c0358b07154a07342f183e9016501ae0588001001204e42bb819701da080c4a7895707d20d2a031c001003600d40098017002a02c403a803f009207b40f58a7704ca00240db83ff000a063405d8576809302c400a80170026018c0248393099201ac17c40638162018c0db83ff000a111a031c0b108d22abc0cb80510366071c07682031296241c4a0823301a900fe25f8049015100d600d8035007e03440588063088e06dc06c85c280c7006c01a803f016203440fe8063168a03642344063807e03c400d8035007e000405881b700a602b41f4808e80a7253c0ec8a28807f00d400d8001001202c401f805315f60e4c030c1a315fe02742b28569058d014e00d803f08e202c417280350882002402e8053094a06cc1c987af09e60a8433d80c9018e03d40bb85690c3900fe00d80b1006a000422382f9030a06ac0da81b7072600fc07180610cfa140422f403f84ea111c1728375096e172c46885970f820274049403580361104004818703da07a40f5823b00c6104420b803508da19bc01f8579010203cc53b80a481e70004004866f0af202040c680bb87d20dca040c24b096d00fe004844100c6105c00d84110cde07a4236831d030e07ac0f6823b160e2a9459d8081094602ec07980f105e229dc16a813302ee1f041db815d0fe2028c484891b122200fc48240f383d607b400d806301022c1c0048441082e1044337818703d208ec0798a7702ee178a079c01b03da07ac0318411082e00d4583808101760da400484410cde0fa42f140f181a20366086874c8177006c0318081160e00242208417082219bc1ae82e501a21d34000810d016728140ef894e80c707ac0f481e703da061c00d844100120dac05883d305da0b940688063160e2cec24d80650aca1d3403a84c105b1019606c841c80c702cc0f581ed00c6006c058836b05ca18443a68065048215ca032c0d100ea291c260813880c707b40f5836b05ca0344175801b0162061c0f4823b036a06dc3a681b300ea13040308ac111ae05cc1a5806280c300242bc82830a4a066403f401b88820024044831714f202ec1c8806103da079c0f481eb0f160dac1ed83d305d60194423823b018a036c1c4801b01c5036e04484f10a4a127c06cc52d0b09031604480a509e2149406c849e80cb0e4418b84410012004c13280650b2603145ae80d981120f8424181790196147c0bb856912750316009826501120c9400481b5036e0a6c02a848302f2032c28f81770ad2094a030c0bb07220c5c004800b00ba06d40d980c500c2005414d8055032e0144076807f166605dc01181370ad209b4067c97b0ab61f32030c00b018a0c5c00480610c7e2aec1a7406181760e4400581b7018a033c044819900420184145859680c3002c05d819901120e440db80c5019e00840d98a790266034403a859700c205dc047852909aa13042a1856903ba0a8a067c2eb0a020504551853f02ee165c01140c580ba0c5c044844100122a9c1a6808b009a29a42ab807f0332127c280829281770c5c059800b00ba29e40688001036e02ea015c597005502ee099844100ea1d3407584c11452076c0ec8a5108ae253a059c1ed03d60d9a000c00101a204cc1c5874c81070fdc40b401b955614d431f4011801606dc1858333068a011c02e8009076601a42b280108003006c53c80890002))) (q (q (ReplayFast.packedGroup 6 0x2c4055805d036a06ac2558875066a299c045849f0aaa154400f82690b2e1e22002c00d000e21d40018005001606d402e84f1011206dc0d9800f07c20ce41978395002a0b9c1748011093d00561fe807502f614a404780230a8615a4376891a8023106c1ca83390052002c0cb84ef0112002417381f10906152428f820d049200b4183814902e6006a007c003000a002c0038197036606dc0d5800d10ea06d402e800100120c2c0088345001e0fe403b8605011213bc1fc85b106160ccc43a856901ba165414082690122053c0a482b901b5003e0058197011200ac007816d056e03ec0bd400f82ee030400c400d8006001400580d1036e003400780150e9900360018005001606dc00680d107c20364047401581a200040868052801b03440018005001600040db800d001e0364029400f800600140058007032e06dc099887500ba0d1c3a680eb00e900360018005001606dc068801307c2003c1ce40078006001400581b500ba00040db8adf00fe18fc00380d1002a0cbc599800d02ee003e22a80750e9a1304056400d8006001400581b515be18fc0d98a9301da2aec0048137001a15a457680ce800f000c002800b03662a4c31f81b515be06dc55d804716ea0e540bd82610a510016001800903fa11c400281b5094a149400781b700fe18fc5bc81b3002e2dd4003803702e5001e002800f0c7e002423881fd094a14945bc801715760b5c02e80070006008c2b4801b8ab6118200bc005001e002423881fd094a149431f81b5036e017400380030026000400b80d0801f00140cb800e803305d44db81d91225003e00284a509e601740048875054211c40fe8525000e06d40018001036e003c00c83f9003a182411b80ff0b2a006c140808702920a9c15c8a2303b2251200dc005003a11c40fe84a50a4a08dc0d98075036e002402e80070006115400d401d87f2001425281b300ea06dc004805d08e207f42928007036a000c1858ad905d2006c22a8575003a2b045ba8172803b058c0b284f6803700242678ab5011e14a42b48543123500660db80030026000406882dd002f0e6400a400f800a12940db800900ba11c40fe8525000e06d400180130002003c068839705ba0052007c009000a017423881fd094a14940038003002600041cd81190c120ec40bd8624800f013443a866e800b000c0098001000a02c41cd8afa800b00140018001016201e2002c00300022bfc1f082048007004c00481e903d6005c0028075000e000c1f0800f16762a9458383990946006455a8259039a0b840dd855715b201fc0b7826b02e5006600380030026003c1cc83f9002e2cec2518485160e025c1f0818703d201b43a6843f000a04cc0f581e703da00242b28455004e006436e82030146072404181670a190066174801900f620f4032401985d20c341e98065123200bc00d822b053a006200dc02f052e006648488fb0a4e242a007c003030e07a4003806d0e9a01d40028133002e13940f581e703da07140098001064a0e5406884c10a2219642fd800f031606d40d981e5013e006422a89c513b6273415d822a8033286c52f8979014e23da007c3e10072115416c4003800e1d3403a80050266005c0f581e703da00040078b3b064a000c04685d706be0d144238679061600bc01e80d1098203ac4618a0514a6285c2b48371047a149a001c1eb03d2079c0c38001003201740da8003003a18fc00d816908be008200dc1870012159407781cf003500760998119022a034406688c280371594004863f00aa016400e8333084e114c296823906a602844744019887e13640f581e903ce061c0008009007202cc26080d105c60fe403b8565012a073c03e830b01f2007c19982d301b5003e0c381e9000e1d3421f8075000a005c26c81eb03ce07b40098001001211ac23784f1094a128c1bf809701661304068805b07f20ba404d807b025a15940324007802e13640f581e903da061c0008009000e05dc007886b10da275c2b28597016a03dc07484a50162017a007c00903d207ac00b800702ee001426c81e703da061c00983e107360c94278833901ee165c12981b51275001e222822f00e200fc10a400583d2005c26c818703da126c07b874d000a06f40098001006600d40038605147603f2003c001037e00d40018033087e12fc0f4801709b2061c0f6849b01ee1d3427285110cc2001c32b8075000a06dc09981eb002600242b28569003600c4013860308a600fc05a80cb0cce065400c8341017e044c1ee8057004a039406887270782039c2e88711001e0e841e38066807f0f5c298401b802e15a42b28035006607a426c818703da126c07b81bf037a06dc25f80130002002401f81730036104420a82910096011200dc45302e606fc001843f097e1d3427285110cae2a7424d81bd036e04cc26c81eb030e02d402080d3009204bc25a852b0036082c16540499636006a020c1bf0936136400281bd036e04cc2fa80b7108e263c0a1819f04ae04f407681130f0229d43e5403f8aca10fc000800908b20f24061898f01bd00d601981e9002e13643a68005006a11542288027017900d600b849b006613640028395099611d403a80d107da0cbc1f0843f097e00040f4818703da03dc3a684e50a22196c31181b7006a00fc0b08850807f005c0bc843f037a002433480690425) (ReplayFast.packedGroup 2 0x9d422a84d48013000c002800d088e06cc0da800700120e5400783fd060e2b042bc80e305f5003e0bd84d4801b001c0028003001202c41988085064a002c1ca829b00ba06d40d581b3154e022c006800f161a09ca007c03b089900362b98ac116ea05ec5ad4007800a000c000800905f2177c08c80471602)) (q (ReplayFast.packedGroup 1 0x4c1ce874d00ea13042ed84550085002e00380f0801300140018008800f00140018007001306dc00580b1088d001e00280030026001c00680090736) (ReplayFast.packedGroup 0 0xca40008003000a0024003800b1452076c52840078012001c06880050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17096 : (runProg 6 (evenMask 217) (s17096,get4 s17096 0) p17096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u84 Z1228 84) 87) 88)
  have u96 := (R u88 (R u87 (R u84 Z1232 84) 87) 88)
  have u72 := (R u88 (R u87 (R u84 Z1233 84) 87) 88)
  have u120 := (R u88 (R u87 (R u84 Z1234 84) 87) 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s17096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1275 u27 27),Z7464,(R Z1275 u27 27),(R Z1275 u27 27)⟩,(R u45 Z2310 45),Z3557⟩,⟨⟨Z194,Z6328,Z194,Z194⟩,(R Z1513 u94 94),(R u113 Z2519 113),Z3884⟩,⟨⟨Z499,Z6897,Z499,Z499⟩,Z1874,(R u87 Z2832 87),(R Z4955 u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7184 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2063,(R Z3234 u64 64),(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5773 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1310,(R Z7596 u64 64),Z1310,Z1310⟩,(R u45 Z2331 45),Z3654⟩,⟨⟨Z262,Z6554,Z262,Z262⟩,(R (R u30 Z1542 30) u62 62),(R u113 Z2553 113),(R Z4431 u96 96)⟩,⟨⟨(R u107 Z551 107),Z6936,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u109 Z1936 109),Z2946,(R (R Z5018 u96 96) u124 124)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z7301 u16 16),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3321,(R (R (R Z5446 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6050,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1326 30),Z7797,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3764⟩,⟨⟨Z341,(R Z6730 u64 64),Z341,Z341⟩,(R u113 (R u65 Z1714 65) 113),Z2645,(R (R Z4761 u72 72) u78 78)⟩,⟨⟨Z617,Z6996,Z617,Z617⟩,Z1986,(R (R Z3047 u91 91) u124 124),(R (R (R Z5127 u27 27) u78 78) u91 91)⟩,⟨⟨(R u84 Z1035 84),(R Z7349 u16 16),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u43 Z2222 43),Z3417,(R (R (R Z5595 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6234 u16 16),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1425,(R u49 Z2491 49),Z3831⟩,⟨⟨(R u65 Z449 65),Z6856,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1782,(R u113 Z2726 113),(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z751,(R Z7063 u16 16),Z751,Z751⟩,Z2035,(R u109 Z3151 109),(R (R (R Z5153 u78 78) u96 96) u120 120)⟩,⟨⟨(R u30 Z1113 30),(R (R Z7394 u16 16) u64 64),(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R u107 Z2241 107),Z3495,(R (R (R Z5664 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5728 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1286,Z7476,Z1286,Z1286⟩,(R u109 Z2316 109),Z3598⟩,⟨⟨(R u65 Z221 65),Z6350,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1517 u94 94),(R u49 Z2524 49),(R Z4084 u96 96)⟩,⟨⟨(R Z506 u78 78),(R Z6917 u16 16),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1885,Z2846,(R (R Z4993 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7192,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2067,Z3238,(R (R Z5257 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5954,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1314 30),Z7618,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u45 Z2338 45),Z3683⟩,⟨⟨Z272,Z6614,Z272,Z272⟩,Z1576,(R u113 Z2557 113),(R Z4558 u96 96)⟩,⟨⟨(R Z587 u16 16),Z6942,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1959,(R Z2971 u62 62),(R Z5025 u120 120)⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z7306 u16 16) u64 64),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3351,(R (R (R (R Z5450 u27 27) u86 86) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,(R Z7814 u64 64),Z1341,Z1341⟩,(R Z2456 u64 64),Z3793⟩,⟨⟨(R u87 Z346 87),(R Z6773 u16 16),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1742,(R u84 Z2670 84),(R (R Z4769 u72 72) u86 86)⟩,⟨⟨(R u109 Z659 109),Z7016,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1990,(R Z3075 u64 64),(R (R (R Z5131 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z1064 u23 23),(R Z7360 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u107 Z2226 107),Z3451,(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6266 u16 16),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1434 u20 20) u27 27),(R u49 Z2505 49),Z3854⟩,⟨⟨Z470,Z6867,Z470,Z470⟩,(R u107 Z1819 107),Z2750,(R (R Z4863 u72 72) u96 96)⟩,⟨⟨Z773,Z7076,Z773,Z773⟩,Z2047,(R u126 Z3195 126),(R Z5165 u78 78)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z7417,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u43 Z2248 43),Z3501,(R (R (R (R Z5668 u27 27) u91 91) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5754 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1301 u91 91),Z7483,(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u109 Z2322 109),Z3614⟩,⟨⟨(R u65 Z231 65),Z6418,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u30 Z1524 30),(R u49 Z2528 49),(R Z4170 u78 78)⟩,⟨⟨(R Z511 u78 78),(R Z6925 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1889,(R (R Z2866 u24 24) u64 64),(R (R Z5001 u27 27) u91 91)⟩,⟨⟨(R Z906 u20 20),Z7246,(R Z906 u20 20),(R Z906 u20 20)⟩,Z2077,Z3262,(R Z5276 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5978,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1318 30),(R Z7626 u64 64),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u109 Z2360 109),Z3716⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z6674,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,(R u87 Z1612 87),(R u49 Z2588 49),(R Z4743 u72 72)⟩,⟨⟨Z602,(R Z6958 u64 64),Z602,Z602⟩,Z1973,(R u126 Z2989 126),(R Z5066 u78 78)⟩,⟨⟨(R u84 Z1023 84),(R Z7321 u16 16),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2178,Z3372,(R Z5456 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6098 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1349,Z7833,Z1349,Z1349⟩,Z2478,Z3813⟩,⟨⟨Z360,Z6787,Z360,Z360⟩,Z1768,(R u49 Z2694 49),(R (R Z4806 u72 72) u86 86)⟩,⟨⟨(R Z665 u78 78),Z7023,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1995,(R u126 (R u109 Z3134 109) 126),(R (R (R Z5137 u27 27) u78 78) u91 91)⟩,⟨⟨(R u87 Z1083 87),(R (R Z7382 u16 16) u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2230 107),Z3463,(R (R Z5613 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z6278 u16 16),(R Z167 u20 20),(R Z167 u20 20)⟩,(R u30 Z1467 30),(R u113 Z2510 113),Z3861⟩,⟨⟨Z477,Z6872,Z477,Z477⟩,Z1837,(R u126 Z2777 126),(R (R (R Z4909 u27 27) u78 78) u91 91)⟩,⟨⟨Z810,Z7152,Z810,Z810⟩,Z2053,(R u126 Z3205 126),(R Z5173 u78 78)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R Z7422 u64 64),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u43 Z2252 43),Z3517,(R (R Z5681 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5763 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1306 u91 91),Z7553,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 Z2326 109),Z3633⟩,⟨⟨Z244,Z6438,Z244,Z244⟩,(R u30 Z1531 30),(R u49 Z2532 49),(R (R (R Z4324 u27 27) u86 86) u91 91)⟩,⟨⟨(R u43 Z530 43),(R Z6929 u16 16),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u109 Z1924 109),(R u113 Z2928 113),(R Z5014 u96 96)⟩,⟨⟨(R u84 Z924 84),Z7283,(R u84 Z924 84),(R u84 Z924 84)⟩,(R (R Z2098 u72 72) u120 120),Z3317,(R Z5442 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1322,Z7755,Z1322,Z1322⟩,(R u45 (R u43 Z2393 43) 45),Z3760⟩,⟨⟨Z302,(R Z6715 u16 16),Z302,Z302⟩,(R (R Z1621 u91 91) u96 96),(R u113 Z2612 113),(R (R Z4757 u72 72) u78 78)⟩,⟨⟨Z613,Z6966,Z613,Z613⟩,Z1981,Z2999,(R (R Z5101 u78 78) u86 86)⟩,⟨⟨(R u84 Z1029 84),(R Z7327 u16 16),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2204,Z3397,(R Z5502 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6154,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1356 u94 94),(R Z7839 u64 64),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2483,Z3827⟩,⟨⟨Z406,Z6812,Z406,Z406⟩,Z1778,(R u113 Z2714 113),(R (R Z4828 u72 72) u96 96)⟩,⟨⟨(R Z746 u16 16),(R Z7030 u64 64),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2021,(R u109 Z3143 109),(R (R Z5148 u78 78) u96 96)⟩,⟨⟨(R u30 Z1103 30),(R Z7388 u16 16),(R u30 Z1103 30),(R u30 Z1103 30)⟩,(R u107 Z2236 107),Z3488,(R (R Z5647 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6298,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1503,(R u113 Z2515 113),Z3868⟩,⟨⟨Z484,(R Z6880 u64 64),Z484,Z484⟩,Z1856,Z2795,(R Z4914 u78 78)⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z7166 u64 64),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,Z2057,(R u126 (R Z3209 u94 94) 126),(R (R (R Z5210 u27 27) u86 86) u91 91)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z7449,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u107 Z2273 107),Z3525,(R Z5711 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5720,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1276 u27 27),Z7468,(R Z1276 u27 27),(R Z1276 u27 27)⟩,(R u45 Z2311 45),Z3559⟩,⟨⟨(R u1 Z195 1),Z6334,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1514 u94 94),(R u113 Z2521 113),Z3885⟩,⟨⟨Z500,Z6898,Z500,Z500⟩,Z1876,(R u87 Z2833 87),(R (R Z4979 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7186 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2064,(R Z3235 u64 64),(R (R Z5247 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5774 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1311,Z7606,Z1311,Z1311⟩,(R u45 Z2333 45),Z3656⟩,⟨⟨Z263,Z6602,Z263,Z263⟩,(R (R u30 Z1544 30) u62 62),(R u113 Z2554 113),(R (R (R Z4474 u27 27) u91 91) u96 96)⟩,⟨⟨(R u107 Z556 107),Z6938,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1939,Z2949,(R Z5020 u96 96)⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z7302 u16 16),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,(R u109 (R u107 Z2129 107) 109),Z3322,(R (R (R Z5447 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1327,Z7798,Z1327,Z1327⟩,(R u109 (R u107 Z2420 107) 109),Z3765⟩,⟨⟨(R u87 Z342 87),Z6742,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u113 (R u65 Z1720 65) 113),(R Z2651 u20 20),(R (R Z4763 u72 72) u78 78)⟩,⟨⟨Z618,(R Z7000 u64 64),Z618,Z618⟩,Z1987,Z3067,(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96)⟩,⟨⟨(R u84 Z1039 84),(R (R Z7352 u16 16) u64 64),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u43 Z2223 43),Z3434,(R (R Z5597 u27 27) u91 91)⟩⟩,⟨⟨⟨Z139,(R Z6238 u16 16),Z139,Z139⟩,Z1426,(R u49 Z2495 49),Z3842⟩,⟨⟨Z455,Z6857,Z455,Z455⟩,(R u43 Z1789 43),Z2731,(R (R Z4859 u72 72) u96 96)⟩,⟨⟨Z752,(R Z7064 u16 16),Z752,Z752⟩,Z2043,(R u126 Z3185 126),(R (R (R Z5154 u78 78) u96 96) u124 124)⟩,⟨⟨(R u30 Z1115 30),Z7405,(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R u43 Z2243 43),Z3496,(R (R (R Z5665 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1287,(R Z7478 u64 64),Z1287,Z1287⟩,(R u109 Z2317 109),Z3601⟩,⟨⟨(R u65 Z225 65),Z6386,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1518,(R u49 Z2525 49),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z507 u78 78),(R Z6918 u16 16),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1886,Z2852,(R (R Z4994 u27 27) u91 91)⟩,⟨⟨Z883,Z7200,Z883,Z883⟩,Z2068,Z3258,Z5267⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5956,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1315,Z7619,Z1315,Z1315⟩,(R u109 Z2356 109),Z3684⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z6630,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z1582,(R u113 Z2558 113),(R Z4570 u96 96)⟩,⟨⟨(R Z588 u16 16),Z6943,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1962,(R Z2972 u62 62),(R Z5038 u120 120)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z7307 u16 16),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z2155,Z3352,(R (R (R (R Z5451 u27 27) u86 86) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6078,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1342,Z7819,Z1342,Z1342⟩,(R Z2457 u16 16),Z3794⟩,⟨⟨(R Z348 u72 72),(R Z6775 u16 16),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1754,(R (R Z2675 u120 120) u124 124),(R (R (R (R Z4801 u27 27) u72 72) u86 86) u91 91)⟩,⟨⟨(R u109 Z660 109),Z7017,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1991,(R Z3077 u64 64),(R (R (R Z5132 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z1065 u23 23),(R (R Z7361 u16 16) u64 64),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u107 Z2227 107),Z3452,(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6270 u16 16),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1453 84),(R u113 Z2506 113),Z3858⟩,⟨⟨Z471,Z6869,Z471,Z471⟩,(R u107 Z1827 107),(R Z2759 u62 62),(R (R (R Z4864 u72 72) u96 96) u120 120)⟩,⟨⟨Z774,Z7078,Z774,Z774⟩,Z2048,(R u126 Z3196 126),(R Z5167 u78 78)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z7418,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R u43 Z2249 43),Z3503,(R (R (R (R Z5669 u27 27) u91 91) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5756 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1302 u91 91),(R Z7485 u64 64),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u109 Z2323 109),Z3616⟩,⟨⟨(R u65 Z232 65),Z6422,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u30 Z1525 30),(R u49 Z2529 49),(R (R (R Z4321 u27 27) u86 86) u91 91)⟩,⟨⟨Z512,(R Z6926 u16 16),Z512,Z512⟩,Z1890,Z2893,Z5003⟩,⟨⟨(R Z907 u20 20),Z7255,(R Z907 u20 20),(R Z907 u20 20)⟩,Z2080,Z3263,(R (R (R Z5431 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5998,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1319 30),(R Z7629 u64 64),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u126 (R u109 Z2361 109) 126),Z3756⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z6690,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R u87 Z1613 87),(R u113 Z2602 113),(R Z4744 u72 72)⟩,⟨⟨Z603,Z6961,Z603,Z603⟩,Z1975,(R u126 Z2990 126),(R Z5072 u78 78)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z7322 u16 16),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2201,Z3375,(R Z5459 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6106 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,Z7834,Z1353,Z1353⟩,Z2480,Z3823⟩,⟨⟨Z366,Z6789,Z366,Z366⟩,Z1770,(R u113 Z2708 113),(R (R (R Z4809 u72 72) u86 86) u120 120)⟩,⟨⟨(R u30 Z688 30),Z7024,(R u30 Z688 30),(R u30 Z688 30)⟩,Z2017,(R u126 (R u109 Z3137 109) 126),(R (R Z5138 u78 78) u96 96)⟩,⟨⟨(R Z1093 u86 86),(R Z7383 u16 16),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u107 Z2232 107),Z3464,(R (R Z5614 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z6282 u16 16),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u30 Z1468 30),(R u113 Z2511 113),Z3862⟩,⟨⟨Z478,(R Z6873 u64 64),Z478,Z478⟩,Z1849,(R (R Z2783 u86 86) u120 120),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z7158,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,Z2054,(R u126 (R Z3206 u94 94) 126),(R (R Z5175 u78 78) u124 124)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z7434,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u107 Z2269 107),Z3519,(R Z5708 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5764 u96 96) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,(R Z7560 u64 64),Z1307,Z1307⟩,(R u109 Z2327 109),Z3635⟩,⟨⟨Z247,Z6442,Z247,Z247⟩,(R u30 Z1533 30),(R u113 Z2549 113),(R Z4366 u86 86)⟩,⟨⟨(R u107 Z542 107),(R Z6930 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u109 Z1925 109),(R u113 Z2934 113),(R Z5015 u96 96)⟩,⟨⟨(R Z934 u86 86),(R Z7294 u16 16),(R Z934 u86 86),(R Z934 u86 86)⟩,(R (R Z2099 u72 72) u120 120),Z3318,(R (R (R Z5443 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6034,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1323,(R Z7758 u64 64),Z1323,Z1323⟩,(R u45 (R u43 Z2394 43) 45),Z3761⟩,⟨⟨Z305,Z6716,Z305,Z305⟩,(R u30 Z1626 30),(R u113 Z2613 113),(R (R (R Z4758 u72 72) u78 78) u96 96)⟩,⟨⟨Z614,Z6967,Z614,Z614⟩,Z1982,(R u43 Z3005 43),(R (R (R Z5115 u27 27) u78 78) u91 91)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z7328 u16 16),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,Z2206,Z3399,(R (R Z5587 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6170 u16 16),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1358 u94 94),(R Z7841 u64 64),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2484,Z3828⟩,⟨⟨(R u1 Z414 1),Z6814,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1779,(R u113 Z2718 113),(R (R (R (R Z4839 u27 27) u72 72) u91 91) u96 96)⟩,⟨⟨(R Z747 u16 16),Z7031,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2022,(R u109 Z3145 109),(R (R Z5149 u78 78) u96 96)⟩,⟨⟨(R u30 Z1104 30),(R Z7389 u16 16),(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R u107 Z2238 107),Z3489,(R (R (R Z5653 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6318,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1504,(R u113 Z2516 113),Z3875⟩,⟨⟨Z488,(R Z6885 u16 16),Z488,Z488⟩,Z1858,(R Z2810 u23 23),(R Z4915 u78 78)⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z7173 u16 16),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,Z2058,(R u126 (R Z3210 u94 94) 126),(R Z5214 u86 86)⟩,⟨⟨(R u87 Z1190 87),Z7451,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2275 107),Z3528,(R (R Z5713 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5721 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1278 u27 27),Z7474,(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u109 Z2314 109),Z3560⟩,⟨⟨(R u1 Z200 1),Z6338,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1515 u94 94),Z2522,Z3886⟩,⟨⟨Z501,(R Z6901 u16 16),Z501,Z501⟩,Z1879,(R Z2834 u120 120),(R Z4981 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7187 u16 16) u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2065,(R Z3236 u64 64),(R (R (R Z5248 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5779 u96 96) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1312 30),Z7608,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u45 Z2334 45),Z3672⟩,⟨⟨Z267,Z6606,Z267,Z267⟩,Z1572,(R u113 Z2555 113),(R (R (R Z4476 u27 27) u91 91) u96 96)⟩,⟨⟨Z565,Z6940,Z565,Z565⟩,Z1943,Z2962,Z5022⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z7303 u16 16),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R u109 (R u107 Z2139 107) 109),Z3325,(R (R (R Z5448 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6070,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1336,Z7803,Z1336,Z1336⟩,(R u109 (R u107 Z2421 107) 109),Z3769⟩,⟨⟨(R u87 Z343 87),Z6758,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u113 (R u65 Z1723 65) 113),(R Z2652 u20 20),(R (R (R Z4765 u72 72) u78 78) u124 124)⟩,⟨⟨(R u45 Z622 45),Z7010,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1988,(R Z3073 u64 64),(R (R (R Z5129 u27 27) u78 78) u91 91)⟩,⟨⟨Z1042,(R Z7357 u16 16),Z1042,Z1042⟩,(R u43 Z2224 43),Z3436,(R Z5598 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z6242 u16 16),Z141,Z141⟩,Z1429,(R u49 Z2496 49),Z3843⟩,⟨⟨Z459,Z6858,Z459,Z459⟩,(R u107 Z1815 107),Z2734,(R (R Z4860 u72 72) u96 96)⟩,⟨⟨Z753,(R Z7065 u16 16),Z753,Z753⟩,Z2044,(R u126 Z3186 126),(R (R Z5156 u78 78) u96 96)⟩,⟨⟨(R Z1118 u24 24),Z7413,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u43 Z2245 43),Z3498,(R (R (R Z5666 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5734 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1290,Z7479,Z1290,Z1290⟩,(R u109 Z2320 109),Z3608⟩,⟨⟨(R u65 Z226 65),Z6406,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u30 Z1521 30),(R u49 Z2526 49),(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z508 u78 78),(R Z6919 u16 16),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1887,(R (R Z2862 u24 24) u64 64),(R (R Z4997 u27 27) u91 91)⟩,⟨⟨(R Z904 u20 20),Z7209,(R Z904 u20 20),(R Z904 u20 20)⟩,Z2069,Z3260,(R Z5269 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5966 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1316,(R Z7622 u64 64),Z1316,Z1316⟩,(R u109 Z2357 109),Z3686⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6638,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1588,(R u49 Z2576 49),(R (R Z4733 u72 72) u78 78)⟩,⟨⟨(R Z590 u16 16),(R Z6945 u64 64),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1967,(R u126 Z2978 126),(R (R (R Z5061 u27 27) u78 78) u91 91)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z7316 u16 16),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2175,Z3357,(R (R (R Z5453 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6086,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1343,Z7825,Z1343,Z1343⟩,(R (R Z2458 u16 16) u64 64),Z3799⟩,⟨⟨Z354,(R (R Z6778 u16 16) u64 64),Z354,Z354⟩,Z1755,(R u49 Z2682 49),(R (R Z4802 u72 72) u86 86)⟩,⟨⟨(R u109 Z663 109),(R Z7021 u64 64),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1993,(R Z3078 u64 64),(R (R (R (R Z5134 u27 27) u78 78) u91 91) u120 120)⟩,⟨⟨(R Z1068 u23 23),(R Z7372 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u107 Z2228 107),Z3454,(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z6272 u16 16),(R Z165 u20 20),(R Z165 u20 20)⟩,(R (R (R Z1462 u91 91) u96 96) u124 124),(R u113 Z2507 113),Z3859⟩,⟨⟨Z472,Z6870,Z472,Z472⟩,(R u107 Z1828 107),(R Z2760 u62 62),(R (R Z4880 u72 72) u124 124)⟩,⟨⟨Z775,(R Z7081 u64 64),Z775,Z775⟩,Z2049,(R u126 Z3198 126),(R (R Z5169 u78 78) u124 124)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z7419,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u43 Z2250 43),Z3505,(R (R (R Z5671 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5757 u96 96) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1304 u91 91),(R Z7488 u64 64),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 Z2324 109),Z3619⟩,⟨⟨(R u65 Z237 65),Z6430,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u30 Z1527 30),(R u49 Z2530 49),(R (R (R Z4322 u27 27) u86 86) u91 91)⟩,⟨⟨(R u43 Z519 43),(R Z6927 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u45 Z1892 45),(R u49 Z2902 49),(R Z5012 u96 96)⟩,⟨⟨Z908,Z7272,Z908,Z908⟩,Z2086,(R u126 Z3293 126),(R Z5435 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6006,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1320 30),(R Z7632 u64 64),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u126 (R u109 Z2363 109) 126),Z3758⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z6694,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,Z1614,(R u113 Z2603 113),(R (R Z4747 u72 72) u120 120)⟩,⟨⟨Z604,Z6963,Z604,Z604⟩,Z1976,(R u126 Z2991 126),(R (R (R (R Z5090 u27 27) u78 78) u86 86) u91 91)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z7325 u16 16),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,Z2202,Z3392,(R Z5487 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6118,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1354 u94 94),(R Z7836 u64 64),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2481,Z3825⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6792 u64 64),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1771,(R u113 Z2712 113),(R (R (R Z4810 u72 72) u86 86) u124 124)⟩,⟨⟨(R Z693 u16 16),(R Z7026 u64 64),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2018,(R u126 (R u109 Z3139 109) 126),(R Z5141 u78 78)⟩,⟨⟨(R u30 Z1100 30),(R Z7384 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R u107 Z2233 107),Z3465,(R Z5616 u96 96)⟩⟩,⟨⟨⟨Z176,(R (R Z6292 u16 16) u64 64),Z176,Z176⟩,(R u30 Z1471 30),(R u113 Z2512 113),Z3863⟩,⟨⟨Z480,Z6874,Z480,Z480⟩,Z1850,Z2787,(R Z4912 u78 78)⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z7159,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,Z2055,(R u126 (R Z3207 u94 94) 126),(R Z5177 u78 78)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z7442,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u107 Z2270 107),Z3521,(R Z5709 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5769 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1308 30),(R Z7563 u64 64),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u109 Z2328 109),Z3639⟩,⟨⟨Z258,(R Z6446 u64 64),Z258,Z258⟩,(R u30 Z1536 30),(R u113 Z2550 113),(R Z4368 u86 86)⟩,⟨⟨(R u107 Z545 107),(R (R Z6931 u16 16) u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u109 Z1930 109),(R u113 Z2937 113),(R Z5016 u96 96)⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z7297 u16 16),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,(R (R Z2100 u72 72) u120 120),Z3319,(R (R (R (R Z5444 u27 27) u86 86) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6038 u16 16),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1324 30),Z7759,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3762⟩,⟨⟨Z309,Z6725,Z309,Z309⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),Z2626,(R (R Z4759 u72 72) u78 78)⟩,⟨⟨Z615,Z6968,Z615,Z615⟩,Z1983,(R u107 Z3037 107),(R Z5116 u78 78)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z7330 u16 16),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,(R u43 Z2213 43),Z3412,(R (R (R Z5588 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6182,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1359 u94 94),(R Z7845 u64 64),(R Z1359 u94 94),(R Z1359 u94 94)⟩,Z2485,Z3829⟩,⟨⟨(R u65 Z437 65),Z6833,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1780,(R u113 Z2719 113),(R (R (R Z4841 u27 27) u72 72) u91 91)⟩,⟨⟨(R Z748 u16 16),(R Z7033 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2023,(R u109 Z3147 109),(R (R Z5150 u78 78) u96 96)⟩,⟨⟨Z1105,(R (R Z7391 u16 16) u64 64),Z1105,Z1105⟩,(R u107 Z2239 107),Z3491,(R (R Z5662 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6322,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1509,(R u113 Z2517 113),Z3880⟩,⟨⟨Z489,Z6886,Z489,Z489⟩,Z1862,(R u87 Z2828 87),(R Z4920 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7175 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2059,Z3211,(R Z5221 u86 86)⟩,⟨⟨(R u87 Z1194 87),(R Z7452 u64 64),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2277 107),Z3553,(R Z5716 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5725,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1279,Z7475,Z1279,Z1279⟩,(R u109 Z2315 109),Z3581⟩,⟨⟨(R u1 Z206 1),(R Z6346 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1516 u94 94),(R u49 Z2523 49),(R Z4082 u96 96)⟩,⟨⟨Z505,Z6912,Z505,Z505⟩,Z1884,Z2841,(R (R (R Z4992 u27 27) u91 91) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7191,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2066,Z3237,(R (R (R Z5255 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5780 u96 96) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1313 30),Z7612,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u45 Z2336 45),Z3680⟩,⟨⟨Z269,Z6610,Z269,Z269⟩,Z1575,(R u113 Z2556 113),(R Z4554 u96 96)⟩,⟨⟨Z579,Z6941,Z579,Z579⟩,Z1956,(R Z2968 u62 62),Z5023⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z7305 u16 16),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3337,(R (R (R Z5449 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6072,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1337,(R Z7807 u64 64),Z1337,Z1337⟩,Z2435,Z3774⟩,⟨⟨(R u87 Z345 87),(R Z6766 u16 16),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1731,(R u84 Z2664 84),(R (R Z4767 u72 72) u78 78)⟩,⟨⟨(R u109 Z657 109),(R Z7015 u64 64),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1989,(R Z3074 u64 64),(R (R (R Z5130 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z1063 u23 23),(R Z7358 u16 16),(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u43 Z2225 43),Z3437,(R Z5608 u96 96)⟩⟩,⟨⟨⟨Z159,(R Z6254 u16 16),Z159,Z159⟩,Z1432,(R u49 Z2499 49),Z3847⟩,⟨⟨Z460,Z6863,Z460,Z460⟩,(R u107 Z1818 107),Z2737,(R (R Z4861 u72 72) u96 96)⟩,⟨⟨Z772,Z7069,Z772,Z772⟩,Z2046,(R u126 Z3189 126),(R Z5158 u78 78)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z7415,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u43 Z2247 43),Z3500,(R (R (R Z5667 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5743 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1299,(R Z7482 u64 64),Z1299,Z1299⟩,(R u109 Z2321 109),Z3613⟩,⟨⟨(R u65 Z227 65),Z6410,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u30 Z1522 30),(R u49 Z2527 49),(R Z4158 u78 78)⟩,⟨⟨(R Z510 u78 78),(R Z6922 u16 16),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1888,(R (R Z2865 u24 24) u64 64),(R (R (R Z4999 u27 27) u91 91) u124 124)⟩,⟨⟨(R Z905 u20 20),Z7238,(R Z905 u20 20),(R Z905 u20 20)⟩,Z2076,Z3261,(R Z5270 u96 96)⟩⟩,⟨⟨⟨Z35,Z5970,Z35,Z35⟩,⟨Z1317,Z7623,Z1317,Z1317⟩,(R u126 (R u109 Z2358 109) 126),Z3708⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z6658,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,(R (R Z1594 u23 23) u27 27),(R u49 Z2579 49),(R Z4742 u72 72)⟩,⟨⟨Z592,Z6953,Z592,Z592⟩,Z1972,(R u126 Z2979 126),(R Z5065 u78 78)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z7319 u16 16) u64 64),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2176,Z3359,(R (R Z5454 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6094,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1348,(R Z7829 u64 64),Z1348,Z1348⟩,(R (R Z2459 u16 16) u64 64),Z3800⟩,⟨⟨Z357,Z6780,Z357,Z357⟩,Z1756,(R u49 Z2688 49),(R (R Z4805 u72 72) u86 86)⟩,⟨⟨(R u109 Z664 109),Z7022,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1994,(R u45 Z3121 45),(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124)⟩,⟨⟨(R u87 Z1082 87),(R Z7379 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2229 107),Z3460,(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z6274 u16 16),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1466,(R u113 Z2508 113),Z3860⟩,⟨⟨Z475,Z6871,Z475,Z475⟩,(R u107 Z1830 107),(R u126 Z2768 126),(R (R Z4906 u78 78) u86 86)⟩,⟨⟨Z776,Z7103,Z776,Z776⟩,Z2052,(R u126 Z3201 126),(R Z5171 u78 78)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z7420,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u43 Z2251 43),Z3506,(R (R (R Z5677 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5761 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1305,Z7552,Z1305,Z1305⟩,(R u109 Z2325 109),Z3620⟩,⟨⟨(R u65 Z239 65),Z6434,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u30 Z1530 30),(R u49 Z2531 49),(R (R (R Z4323 u27 27) u86 86) u91 91)⟩,⟨⟨(R u43 Z525 43),(R Z6928 u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u109 Z1918 109),(R u113 Z2921 113),(R Z5013 u96 96)⟩,⟨⟨(R u84 Z923 84),Z7278,(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z2096 u120 120),(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z5438 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6008,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,Z7695,Z1321,Z1321⟩,(R u45 (R u43 Z2383 43) 45),Z3759⟩,⟨⟨Z300,(R Z6698 u64 64),Z300,Z300⟩,(R u87 Z1618 87),(R u113 Z2604 113),(R (R (R (R Z4756 u27 27) u72 72) u78 78) u91 91)⟩,⟨⟨Z612,Z6965,Z612,Z612⟩,Z1979,(R Z2996 u124 124),(R (R Z5096 u78 78) u86 86)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z7326 u16 16),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z2203,Z3395,(R Z5493 u86 86)⟩⟩,⟨⟨⟨Z87,Z6138,Z87,Z87⟩,⟨(R Z1355 u94 94),Z7837,(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2482,Z3826⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6800,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1772,(R u113 Z2713 113),(R (R Z4812 u72 72) u86 86)⟩,⟨⟨Z724,Z7027,Z724,Z724⟩,Z2020,(R u126 (R u109 Z3141 109) 126),(R (R Z5144 u78 78) u120 120)⟩,⟨⟨Z1102,(R (R Z7387 u16 16) u64 64),Z1102,Z1102⟩,(R u107 Z2234 107),Z3467,(R Z5622 u124 124)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z6294,(R u84 Z177 84),(R u84 Z177 84)⟩,Z1477,(R u113 Z2514 113),Z3866⟩,⟨⟨Z483,(R Z6877 u64 64),Z483,Z483⟩,Z1853,Z2792,(R Z4913 u78 78)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z7160,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,Z2056,(R u126 (R Z3208 u94 94) 126),(R (R (R Z5187 u78 78) u120 120) u124 124)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z7447,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u107 Z2272 107),Z3522,(R Z5710 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5770 u96 96) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1309,Z7593,Z1309,Z1309⟩,(R u45 Z2330 45),Z3641⟩,⟨⟨Z261,Z6518,Z261,Z261⟩,(R u30 Z1540 30),(R u113 Z2551 113),(R Z4429 u96 96)⟩,⟨⟨(R u107 Z547 107),Z6933,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u109 Z1931 109),Z2942,(R (R Z5017 u96 96) u120 120)⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z7300 u16 16),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,(R (R Z2101 u72 72) u120 120),Z3320,(R (R (R Z5445 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6042,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1325 30),(R Z7765 u64 64),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u109 (R u107 Z2409 107) 109),Z3763⟩,⟨⟨(R u87 Z340 87),Z6727,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u49 (R u1 Z1688 1) 49),Z2628,(R (R Z4760 u72 72) u78 78)⟩,⟨⟨Z616,(R Z6970 u64 64),Z616,Z616⟩,Z1985,(R u107 Z3042 107),(R (R Z5117 u78 78) u96 96)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z7331 u16 16) u64 64),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R u43 Z2214 43),Z3415,(R (R Z5593 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6218,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,(R Z7847 u64 64),Z1413,Z1413⟩,(R u49 Z2490 49),Z3830⟩,⟨⟨(R u65 Z440 65),Z6842,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1781,(R u113 Z2725 113),(R (R (R (R Z4846 u27 27) u72 72) u91 91) u124 124)⟩,⟨⟨(R Z749 u16 16),(R Z7036 u64 64),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2034,(R u109 Z3150 109),(R (R Z5151 u78 78) u96 96)⟩,⟨⟨(R u30 Z1112 30),(R Z7393 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u107 Z2240 107),Z3493,(R (R (R Z5663 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6326,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1510,(R u113 Z2518 113),Z3881⟩,⟨⟨Z495,Z6895,Z495,Z495⟩,Z1866,(R u87 Z2831 87),(R (R (R Z4954 u27 27) u86 86) u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7178 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2060,(R Z3232 u64 64),(R (R Z5235 u27 27) u91 91)⟩,⟨⟨(R u87 Z1200 87),Z7462,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u45 Z2309 45),Z3555,Z5717⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17096 ok17096)
