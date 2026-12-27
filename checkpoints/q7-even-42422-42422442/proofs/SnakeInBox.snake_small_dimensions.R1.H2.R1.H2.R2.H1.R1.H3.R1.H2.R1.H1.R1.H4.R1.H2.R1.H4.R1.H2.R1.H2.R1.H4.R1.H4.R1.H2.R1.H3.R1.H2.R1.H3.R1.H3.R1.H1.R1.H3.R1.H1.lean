import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 738678309751390228) (lf 57349)) (node (lf 88859811120685952419553314) (lf 954875282128011340) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 927828389891833886) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 9150449851752004452406) (lf 1892547) (lf 1892547))) (node (node (lf 79791760533807327459983364) (lf 10939170832) (lf 97867272781874) (lf 79791760533807327459983364)) (node (lf 59926672416781) (lf 954857684640038928) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 105557411659816) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 8855365006862502707272) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398537) (lf 954870333990141982) (lf 936838889694953508) (lf 44533509398537)) (node (lf 26941189365777) (lf 6346391613663047041048) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028331806735) (lf 8855256905078282829868) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712016057) (lf 747672308961034248) (lf 16712016057) (lf 16712016057))) (node (node (lf 119309428007049) (lf 113260637044788) (lf 1044931877553012784) (lf 119309428007049)) (node (lf 105015777091735) (lf 1116976278525132824) (lf 105015777091735) (lf 105015777091735)) (node (lf 729159) (lf 9150449847353957941294) (lf 729159) (lf 729159)) (node (lf 3227943) (lf 7674584201973245181964) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3514795) (lf 747678906030800916) (lf 1335435)) (node (lf 31339370061863) (lf 1117024657037197347) (lf 31339370061863) (lf 31339370061863)) (node (lf 105565935550638) (lf 7379562407478526738462) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369543845) (lf 1080969471201902650) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 123151745310736) (lf 936856485370658884) (lf 11476770955)) (node (lf 34637904994347) (lf 3892740112) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259970569) (lf 136347495383080) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 9150666036628746534988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46730922074117) (lf 123156241842216) (lf 801731997163995174) (lf 46730922074117)) (node (lf 91882494582086001678942224) (lf 83566776352792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523156041) (lf 9150449846254446313516) (lf 44535523156041) (lf 44535523156041)) (node (lf 1729448235124916288) (lf 7674638242969750470664) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 1302559) (lf 954863187500105782) (lf 855781789896507442) (lf 1302559)) (node (lf 31339772813353) (lf 9150503878454858579992) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385289) (lf 9150666020136072118318) (lf 5973385289) (lf 5973385289)) (node (lf 3162419) (lf 1071933684510588940) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 1044916484390223892) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 86864103194640) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691389089) (lf 8855355976573503766558) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500754985) (lf 1117009263874179130) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 878301993096364056) (lf 765702103854563364) (lf 1171471)) (node (lf 61026049777679) (lf 109955995090960) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 1080977167783411752) (lf 128106595131529) (lf 128106595131529)) (node (lf 7583965233) (lf 6272532570977943535624) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671562903) (lf 1008900880973979692) (lf 1044926380263669798) (lf 10671562903)) (node (lf 92487031301390908245950482) (lf 7822194189957278826520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192777) (lf 8265096202707324796972) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326217) (lf 74774038937608) (lf 3326217) (lf 3326217))) (node (node (lf 15100813471) (lf 123158389325882) (lf 1071957873766400056) (lf 15100813471)) (node (lf 66524279021593) (lf 864777994169024542) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 954868679756480564) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 6272640660667535507470) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 828753601639153702) (lf 13355786375)) (node (lf 1417261) (lf 105557411561488) (lf 1417261) (lf 1417261)) (node (lf 46734143692805) (lf 927836086473162792) (lf 46734143692805) (lf 46734143692805)) (node (lf 136905372803273) (lf 8265069192104676802624) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113811198697607) (lf 1116999920173121560) (lf 7010591500505180471332) (lf 113811198697607)) (node (lf 96218744414351) (lf 1080973869248479248) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 8855220876281263800364) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023543) (lf 882793497022201864) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 918841538044854318) (lf 1071950177185005610) (lf 84628054252196339615170568)) (node (lf 33538661720085) (lf 954846689523826712) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360118984) (lf 819750793585803310) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3473689) (lf 6051171644292049518604) (lf 3473689) (lf 3473689))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 1071971067906097212) (lf 1466531)) (node (lf 11584834534455804051482) (lf 8855211861385427648542) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101264080) (lf 1080977167783411764) (lf 15101264080) (lf 15101264080)) (node (lf 3342667) (lf 8781451897892126474254) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 828750302298963988) (lf 155655)) (node (lf 100617059360903) (lf 1080976073842098252) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228341815) (lf 1116979577059967006) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 8855364996966898057270) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 10939219984) (lf 1071954578587369522) (lf 110511187370117)) (node (lf 59927477723149) (lf 95661001654288) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503794375) (lf 123151745187880) (lf 15503794375) (lf 15503794375)) (node (lf 7449731119) (lf 8855446071655795523656) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389090457605750792) (lf 1080971123556745246) (lf 1071946878650515492) (lf 10035389090457605750792)) (node (lf 62125695688721) (lf 7084261376612771282968) (lf 62125695688721) (lf 62125695688721)) (node (lf 12322920481182758551566) (lf 918828887084318764) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974959) (lf 747672312182259720) (lf 974959) (lf 974959))) (node (node (lf 7969822186296669536392) (lf 123158389325876) (lf 855780693471903792) (lf 7969822186296669536392)) (node (lf 105015642841255) (lf 7822284261949826400280) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 9150485876150976970798) (lf 581655) (lf 581655)) (node (lf 3457321) (lf 765688906493804556) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 6789194534027151147028) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 774702701744422928) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1008916274136809530) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652990688889487364) (lf 131954482479120) (lf 747687702123823140) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 113254932578320) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 954868679756480552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584211049) (lf 9150593980134220103758) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268876933) (lf 783720904101576748) (lf 7674674288259443916838) (lf 10268876933)) (node (lf 132503030849709) (lf 954846689523728408) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412361) (lf 8265042159511796252716) (lf 53331750412361) (lf 53331750412361)) (node (lf 3227907) (lf 7010564463514253410312) (lf 3227907) (lf 3227907))) (node (node (lf 1288063580368977934) (lf 1080971125167358006) (lf 7231979458684443410482) (lf 1288063580368977934)) (node (lf 31339772715033) (lf 9150512885654113337368) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120967257) (lf 1008906378532012084) (lf 8120967257) (lf 8120967257)) (node (lf 3408183) (lf 936825695555420172) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 765702107344224292) (lf 13221601413)) (node (lf 32438747488267) (lf 864777994168942608) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115624272048) (lf 8265096195010743402526) (lf 106115624272048) (lf 106115624272048)) (node (lf 66528037642281) (lf 7527172407557188288576) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43432789811215) (lf 878307490654584856) (lf 7010555471708161441828) (lf 43432789811215)) (node (lf 91277957943849737030778894) (lf 136347495383056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107668906121) (lf 1080987063388209192) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789224625) (lf 8781289765007005958152) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 1116987276527599660) (lf 7010555475006696325162) (lf 12282159251)) (node (lf 100067571941522) (lf 783709901536215064) (lf 100067571941522) (lf 100067571941522)) (node (lf 101553901283135817486237712) (lf 9150593961442522431532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293453) (lf 8560145008904202862600) (lf 3293453) (lf 3293453))) (node (node (lf 12953329817) (lf 136352529055802) (lf 1044936275868319800) (lf 12953329817)) (node (lf 136902151184567) (lf 1080950779504033822) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 918844280247222324) (lf 761931) (lf 761931)) (node (lf 3473729) (lf 6494019603950962294798) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 801734202898137130) (lf 11208417415)) (node (lf 59926672416811) (lf 116553870016528) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 1116987273641295912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129425608) (lf 8855392024062220468288) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927837190347636870) (lf 819744752982736926) (lf 8781478931584518651940) (lf 927837190347636870)) (node (lf 131403384971407) (lf 1080976068271767568) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 864785690750517292) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130791) (lf 6272631650169745866760) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 1008901984982138926) (lf 8781695107665167712298) (lf 84122774184073)) (node (lf 31339772796967) (lf 7084369463003828371480) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 8855256906177794457646) (lf 696403) (lf 696403)) (node (lf 3408159) (lf 738678309214519308) (lf 3408159) (lf 3408159))) (node (node (lf 88253503491431971867082756) (lf 1116999922857476160) (lf 7674728344649111994430) (lf 88253503491431971867082756)) (node (lf 35738222026797) (lf 783713200473751582) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709555343520) (lf 1117009263874179124) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457357) (lf 8781478919489890746382) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 6272631656766815633428) (lf 1204357)) (node (lf 1035927981531652258) (lf 1080977173353726030) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 34638307647519) (lf 8855256897381701435422) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 8855446061760190873654) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 105564055535632) (lf 114359947362364) (lf 900803497552822404)) (node (lf 97318390243469) (lf 900815587817930768) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503777927) (lf 864791188308672552) (lf 15503777927) (lf 15503777927)) (node (lf 132507191861423) (lf 8265069198701746569292) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12013707411) (lf 107213926793256) (lf 8560054953404329705510) (lf 12013707411)) (node (lf 62126769446957) (lf 7822131139562495524888) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405666967695) (lf 1080958476085575724) (lf 131405666967695) (lf 131405666967695)) (node (lf 991329) (lf 7010528434717234380808) (lf 991329) (lf 991329))) (node (node (lf 3959644179) (lf 136352529055796) (lf 8781695110963702595632) (lf 3959644179)) (node (lf 7010591510958326464662) (lf 7600959361861928157208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 9150503890549486485550) (lf 2023641) (lf 2023641)) (node (lf 3309867) (lf 792710507479302156) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 7010564470111323176980) (lf 4630585349)) (node (lf 57727649128485) (lf 864774695634010128) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356228145) (lf 7600959365160463040542) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257831) (lf 1008918473160097850) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270128132100) (lf 878288798956634136) (lf 747687705345048612) (lf 9887797121270128132100)) (node (lf 34637770743847) (lf 136347495333904) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035271) (lf 927851479636181032) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584210993) (lf 9150666047623862812768) (lf 7584210993) (lf 7584210993))) (node (node (lf 954846693886673028) (lf 107213926907948) (lf 882796790993616934) (lf 954846693886673028)) (node (lf 131953275027628) (lf 6420241640352802766872) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750412305) (lf 7822338316140471222316) (lf 53331750412305) (lf 53331750412305)) (node (lf 3350935) (lf 7231952413996934955016) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 109964249595962) (lf 7674728338052042227762) (lf 105014031999119)) (node (lf 35737953542169) (lf 8855446045267516456984) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901657) (lf 112155286782004) (lf 8120901657) (lf 8120901657)) (node (lf 3211577) (lf 87970460172302) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3473785) (lf 90170691387428) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 1008893184392282128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115221553312) (lf 9150593953745941037086) (lf 106115221553312) (lf 106115221553312)) (node (lf 108807456308923179341512744) (lf 8855337980866691924032) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863667727) (lf 927848735823216664) (lf 6789203550022498926628) (lf 43433863667727)) (node (lf 131403519221931) (lf 954868679756480528) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262138234951729288) (lf 6715398563727063498796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507124760752) (lf 738678308946083848) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 6715326495144419672198) (lf 95668450836526) (lf 801734199408476202) (lf 6715326495144419672198)) (node (lf 31339638579237) (lf 7600842268271616311320) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 864786790262145070) (lf 123709085573321) (lf 123709085573321)) (node (lf 3375377) (lf 8560172030501967134728) (lf 3375377) (lf 3375377))) (node (node (lf 1008911880453079192) (lf 900827140743299136) (lf 104460852903996) (lf 1008911880453079192)) (node (lf 136352328261814) (lf 6715389548831227346974) (lf 136352328261814) (lf 136352328261814)) (node (lf 614427) (lf 1117002666804314164) (lf 614427) (lf 614427)) (node (lf 3227973) (lf 8560054940210190172174) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541129293831) (lf 89620398407696) (lf 93469226663978) (lf 22541129293831)) (node (lf 33538124898317) (lf 783720896249823248) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713432342661) (lf 864786790262095912) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742763) (lf 9150666030031676768320) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854093) (lf 864780749256523806) (lf 1044925280483246116) (lf 26939175854093)) (node (lf 131404458745999) (lf 1117005965339246608) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114897932) (lf 954857684640104492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2039929) (lf 7010501413119470108680) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462601) (lf 1116999921649516590) (lf 801737497943359536) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 9150404799263056248856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200349672429731908) (lf 1008901980485533742) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3522847) (lf 882793497290637324) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414894044026257412) (lf 954873085252239432) (lf 1044939574403203134) (lf 88255274414894044026257412)) (node (lf 11658630518499585720364) (lf 7822203200455068467230) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 876647) (lf 864791188308705334) (lf 876647) (lf 876647)) (node (lf 3440975) (lf 1044913185855340558) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 7010501419716539875348) (lf 1204359)) (node (lf 26940786663461) (lf 1117009266760155220) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691372719) (lf 918821190502924318) (lf 106115691372719) (lf 106115691372719)) (node (lf 15638241477) (lf 918839882200645690) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 113260637044752) (lf 882809991307231294) (lf 1006739467)) (node (lf 95119165653132) (lf 1008901980485435408) (lf 95119165653132) (lf 95119165653132)) (node (lf 40136939708425) (lf 105557411708968) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 8855392030659290234956) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029715) (lf 105564055535656) (lf 7674638259462424887334) (lf 29138736029715)) (node (lf 62125695639569) (lf 774702701744554008) (lf 62125695639569) (lf 62125695639569)) (node (lf 130855844044942) (lf 7600923344060025405484) (lf 130855844044942) (lf 130855844044942)) (node (lf 794689) (lf 765686710691774472) (lf 794689) (lf 794689))) (node (node (lf 1310868) (lf 878307492667850806) (lf 7231952437086679138354) (lf 1310868)) (node (lf 9076653869361651826838) (lf 9150485864056349065240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 8855392014166615818286) (lf 2023575) (lf 2023575)) (node (lf 3178801) (lf 855760899175579660) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 7674674278363839266836) (lf 4630683653)) (node (lf 31339370061833) (lf 954846689523597328) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362575921) (lf 9150485867354883948574) (lf 4362575921) (lf 4362575921)) (node (lf 16577781927) (lf 1080977167783411770) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 783715955561054232) (lf 6789167521225479897124) (lf 11610988677)) (node (lf 61027123585067) (lf 1008906378532012048) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035269) (lf 1117002666804314152) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194641) (lf 630578718649188360) (lf 7584194641) (lf 7584194641))) (node (node (lf 2080563219) (lf 900827139401121836) (lf 1071947978161750054) (lf 2080563219)) (node (lf 1466419) (lf 7084324427007554584600) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 7822347323339725979692) (lf 44535388905489) (lf 44535388905489)) (node (lf 3178761) (lf 855758700152324104) (lf 3178761) (lf 3178761))) (node (node (lf 855771900802154638) (lf 113262784528442) (lf 882806686598266936) (lf 855771900802154638)) (node (lf 66524279119897) (lf 783713199668396062) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368537) (lf 136347495383092) (lf 14564368537) (lf 14564368537)) (node (lf 3522875) (lf 6272631653468280750094) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 1044925284241702948) (lf 4764852231)) (node (lf 95669055742114) (lf 95660598951952) (lf 95669055742114) (lf 95669055742114)) (node (lf 1614019) (lf 819749693805658152) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 8265060184905422045248) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955787) (lf 1080953530968047640) (lf 7674647265562168016932) (lf 113810124955787)) (node (lf 105015240155279) (lf 918844280247222288) (lf 105015240155279) (lf 105015240155279)) (node (lf 99740291179273090748661770) (lf 7527055302971760164908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040037) (lf 801728703729385480) (lf 2040037) (lf 2040037))) (node (node (lf 31337759285257) (lf 878307492130979886) (lf 882798990016872490) (lf 31337759285257)) (node (lf 29140480991253) (lf 9150368770466037219352) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579145) (lf 954858784151732270) (lf 132505178579145) (lf 132505178579145)) (node (lf 3522833) (lf 8781587002582412951560) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 927848738507571264) (lf 107759387836476) (lf 417827)) (node (lf 34638710399027) (lf 7527046288075924013086) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820749) (lf 1080976068271767604) (lf 6241820749) (lf 6241820749)) (node (lf 3408201) (lf 7674638246268285353998) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40133852274697) (lf 86865915133968) (lf 855780696961564720) (lf 40133852274697)) (node (lf 26941055082509) (lf 864785690750451728) (lf 26941055082509) (lf 26941055082509)) (node (lf 7822338331541218279556) (lf 1008901980485435432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429734148749317144652) (lf 8855355999663247949896) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 44533509398543) (lf 918823944785068062) (lf 8560145024297365651492) (lf 44533509398543)) (node (lf 8781505959233624260750) (lf 1080987063388209168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13960323212) (lf 819749694074175532) (lf 13960323212) (lf 13960323212)) (node (lf 16712130793) (lf 8781388844198808289288) (lf 16712130793) (lf 16712130793))) (node (node (lf 119309428007061) (lf 105564055535668) (lf 8560118009296671146032) (lf 119309428007061)) (node (lf 101717107957927) (lf 927825091356999704) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368533) (lf 7527136368864564609070) (lf 14564368533) (lf 14564368533)) (node (lf 3309861) (lf 6493992581253686394892) (lf 3309861) (lf 3309861))) (node (node (lf 125355399856260) (lf 1117002669690388552) (lf 1071984262045859944) (lf 125355399856260)) (node (lf 35738356244511) (lf 86865311334430) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 7379562420672666271798) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244369) (lf 8560145012202737745934) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 747685509006147604) (lf 90117)) (node (lf 88859811084653856798556166) (lf 954875284275494988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 954849988058710046) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 8855337975369133785142) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605864921497911300) (lf 4496719888) (lf 855781796473192498) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 1008900880973791248) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302198343) (lf 109955995041832) (lf 5302198343) (lf 5302198343)) (node (lf 7584210991) (lf 9150512912042392404040) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389073414974177288) (lf 1008895937332641822) (lf 8781587017975575740452) (lf 10035389073414974177288)) (node (lf 35737416622121) (lf 6420178589958019465240) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028197523471) (lf 9150404810258172526636) (lf 61028197523471) (lf 61028197523471)) (node (lf 16711884985) (lf 7010510420318724866056) (lf 16711884985) (lf 16711884985))) (node (node (lf 6789122479188201341064) (lf 113262784528436) (lf 96764271493168) (lf 6789122479188201341064)) (node (lf 135802505339063) (lf 7379562404179991855128) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 7822320302841473335342) (lf 729111) (lf 729111)) (node (lf 3260711) (lf 738667311950757900) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3539297) (lf 6494019607249497178132) (lf 1597579)) (node (lf 26940786663433) (lf 1117024657037197379) (lf 26940786663433) (lf 26940786663433)) (node (lf 105565935550622) (lf 7527136360068471586846) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 1116998268757737530) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 123158389325840) (lf 6272640672762163413028) (lf 11476787339)) (node (lf 61026184060971) (lf 105557411659792) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874249) (lf 900825483422728232) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211053) (lf 8855392031758801862734) (lf 7584211053) (lf 7584211053))) (node (node (lf 46732801155093) (lf 123158389325864) (lf 7010564480006927826982) (lf 46732801155093)) (node (lf 91882494649641645491191824) (lf 864774695634141208) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750412365) (lf 7527172396562072010796) (lf 53331750412365) (lf 53331750412365)) (node (lf 3162371) (lf 8560081958509419560968) (lf 3162371) (lf 3162371))) (node (node (lf 1288046537603203086) (lf 1008906383028650038) (lf 936846584397135922) (lf 1288046537603203086)) (node (lf 31339772813337) (lf 7822347312344609701912) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901717) (lf 100059450884148) (lf 8120901717) (lf 8120901717)) (node (lf 3227955) (lf 8560145011103226118156) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 81371108704276) (lf 13221568645)) (node (lf 89464347826477860678565896) (lf 774706000279355408) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691323553) (lf 9150503881753393463326) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738633) (lf 1080987063388209210) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 17043571204107) (lf 89620398686232) (lf 6567833613938326896676) (lf 17043571204107)) (node (lf 61027123585039) (lf 116553870163984) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107668971721) (lf 1117005965339246632) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507192074449) (lf 6789041405042750504968) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 1008913530458210348) (lf 8781695105466144456742) (lf 10268893319)) (node (lf 92487031319405306755432466) (lf 8264916047727113371672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750363153) (lf 8855392013067104190508) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178765) (lf 1071931485487333384) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910169) (lf 131952334995514) (lf 7674701319752812838968) (lf 106113677910169)) (node (lf 94300641436780481776877608) (lf 900806791724859422) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14564270233) (lf 1008911876090232884) (lf 14564270233) (lf 14564270233)) (node (lf 3375425) (lf 747675607495917582) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 91270203015206) (lf 10134610055)) (node (lf 26941055131685) (lf 109955994943504) (lf 26941055131685) (lf 26941055131685)) (node (lf 55531042086981) (lf 954857684640038952) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150666052579048063176) (lf 8855365002464456196160) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198828687) (lf 107212987236382) (lf 7674674287159932289060) (lf 113811198828687)) (node (lf 131403384971431) (lf 1117002666804314128) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 9150368781461153497132) (lf 44535388872717) (lf 44535388872717)) (node (lf 991351) (lf 936836692550746120) (lf 991351) (lf 991351))) (node (node (lf 10330573028832560988168) (lf 927837191689322542) (lf 7231979454286396899370) (lf 10330573028832560988168)) (node (lf 11363464596172608782356) (lf 1008889885857579032) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1080987069898670284) (lf 7084369475098456277038) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3490073) (lf 639588116927201292) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 1080969474624847936) (lf 127550597431356) (lf 1351717)) (node (lf 11584834534455803985946) (lf 9150359766565317345310) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709555343520) (lf 1117005965339246644) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375437) (lf 828740400788733966) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 87970862825492) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1117004870861127756) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576082975) (lf 819741997492781086) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 9150512902146787754038) (lf 7315726437) (lf 7315726437))) (node (node (lf 83572078723204) (lf 4496769040) (lf 101165807665208) (lf 83572078723204)) (node (lf 97318390292645) (lf 819750793317302288) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512007) (lf 131948911951912) (lf 13490512007) (lf 13490512007)) (node (lf 110620845065368920025317422) (lf 9150593976835685220424) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10035389090457605734408) (lf 1116982328389730334) (lf 6789167522324991524902) (lf 10035389090457605734408)) (node (lf 35737416605737) (lf 7379409281792660979736) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322920481182758518798) (lf 927836086473277484) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 909375) (lf 8781397851398063046664) (lf 909375) (lf 909375))) (node (node (lf 7969822190145161576584) (lf 131952334995508) (lf 8560226095687728234544) (lf 7969822190145161576584)) (node (lf 105015642841239) (lf 8265006119719660945432) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 7600977388355065577518) (lf 974871) (lf 974871)) (node (lf 3162411) (lf 7010528436916257636364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3228009) (lf 792714902304587796) (lf 1089541)) (node (lf 57727112241161) (lf 783709901133381648) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356260921) (lf 8855301933377975222302) (lf 35738356260921) (lf 35738356260921)) (node (lf 16040927463) (lf 1080973869248479290) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797105876965343236) (lf 136347495456784) (lf 7010510435711887654948) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 116553870114832) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455614661) (lf 1008911876090232872) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856913489) (lf 9150666037728258162766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441557) (lf 819749701120606252) (lf 8560118003799113007142) (lf 14295441557)) (node (lf 132504104607919) (lf 1008889885857480728) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434569) (lf 8855337969871575646252) (lf 62127843434569) (lf 62127843434569)) (node (lf 3252619) (lf 7674647250169005228040) (lf 3252619) (lf 3252619))) (node (node (lf 10551816850382935736334) (lf 105564055535674) (lf 7674701316454277955634) (lf 10551816850382935736334)) (node (lf 66524279136297) (lf 8265096191712208519192) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288921) (lf 1080963973643681844) (lf 6510288921) (lf 6510288921)) (node (lf 3424567) (lf 6567707501054132387854) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 792723705108496420) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 900806791724777488) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115624272032) (lf 8855392005370522796062) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129453998121) (lf 7600959383852160712768) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863553039) (lf 918823944382414872) (lf 7674638258362913259556) (lf 43433863553039)) (node (lf 97318524510375) (lf 900825483422728208) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443769540) (lf 1117015860944044072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507124957392) (lf 666607515668217864) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10671546503) (lf 1116999921515298860) (lf 792727000153718826) (lf 10671546503)) (node (lf 12013813906) (lf 6715398552731947221016) (lf 12013813906) (lf 12013813906)) (node (lf 114912858317001) (lf 9150666019036560490540) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162383) (lf 855758703239348232) (lf 3162383) (lf 3162383))) (node (node (lf 15100813465) (lf 900825483422728227) (lf 882809985133166652) (lf 15100813465)) (node (lf 136901614297241) (lf 1116979577059868702) (lf 136901614297241) (lf 136901614297241)) (node (lf 761883) (lf 927851479636181044) (lf 761883) (lf 761883)) (node (lf 3506497) (lf 6789167509130851991566) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3178881) (lf 828755800662409258) (lf 13356032135)) (node (lf 33538124898341) (lf 123151745089552) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115943859833552900) (lf 95661001654312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117024664621465800) (lf 9150539929242110165056) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 927837191354310794) (lf 878301993499017246) (lf 855774093315112996) (lf 927837191354310794)) (node (lf 105015105872015) (lf 1117004865827602448) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 900814488306352172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712130743) (lf 6493992579054663139336) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462613) (lf 1008913530592428078) (lf 6789203556619568693296) (lf 101715094462613)) (node (lf 34638441930791) (lf 7600878297068635340824) (lf 34638441930791) (lf 34638441930791)) (node (lf 942163) (lf 9150404811357684154414) (lf 942163) (lf 942163)) (node (lf 3440927) (lf 765699906978791436) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044227608610) (lf 918844288233209928) (lf 8560172060188781084734) (lf 88255274414894044227608610)) (node (lf 33539064504365) (lf 7084333437505344225310) (lf 33539064504365) (lf 33539064504365)) (node (lf 843877) (lf 1080987063388209204) (lf 843877) (lf 843877)) (node (lf 3539277) (lf 855761998687207438) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 6567779561946705330196) (lf 1335429)) (node (lf 1035923583015338118) (lf 1117005970372755534) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228309039) (lf 9150404802561591132190) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 9150593966940080570422) (lf 7315693605) (lf 7315693605))) (node (node (lf 109961364447366) (lf 105557613084688) (lf 127554087092284) (lf 109961364447366)) (node (lf 792728653582860428) (lf 918829986595848208) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8486430125394151096454) (lf 1008906378532012072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143362735) (lf 8855365009061525962828) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12013723795) (lf 10939170856) (lf 6567833615037838524454) (lf 12013723795)) (node (lf 62125695672337) (lf 8264852997332330070040) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405532684431) (lf 1116987273641410604) (lf 131405532684431) (lf 131405532684431)) (node (lf 991297) (lf 7231889363602151653384) (lf 991297) (lf 991297))) (node (node (lf 3959644171) (lf 100066497347638) (lf 1071953475720282160) (lf 3959644171)) (node (lf 9076653869361651925158) (lf 7822320290746845429784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 8855364992568851546158) (lf 1777815) (lf 1777815)) (node (lf 3326251) (lf 828739301277106188) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 7674647256766074994708) (lf 2483134469)) (node (lf 31338833158153) (lf 900803493189845008) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592313) (lf 7822320294045380313118) (lf 4362592313) (lf 4362592313)) (node (lf 16577847527) (lf 1080976068271767610) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270329483268) (lf 89620398538776) (lf 8781397866791225835556) (lf 9887797121270329483268)) (node (lf 25841409253391) (lf 100059450884112) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 954873077803057192) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856716849) (lf 855758701561626632) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 864785697394393132) (lf 936839987327369254) (lf 1237015)) (node (lf 1080969475564880044) (lf 774702702281457688) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434513) (lf 8265060173910305767468) (lf 62127843434513) (lf 62127843434513)) (node (lf 3482023) (lf 7674674271766769500168) (lf 3482023) (lf 3482023))) (node (node (lf 87971601760398) (lf 112161125400634) (lf 8560172053591711318066) (lf 87971601760398)) (node (lf 66524816023605) (lf 9150593950447406153752) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272277) (lf 113254932627508) (lf 15101272277) (lf 15101272277)) (node (lf 3277113) (lf 855771899660582926) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 855774099891798052) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 1080950779503951888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1597507) (lf 9150666011339979096094) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487591464) (lf 9150485886046581620800) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81604190059559036492267526) (lf 954870333587488792) (lf 801730897652367396) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 1008911876090232848) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769480) (lf 783720897055146028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1085498367650955440) (lf 747685508200841224) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 95662008385582) (lf 828755793951522858) (lf 1253401)) (node (lf 31339638579221) (lf 7822203197156533583896) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595529) (lf 900815587817979950) (lf 132505178595529) (lf 132505178595529)) (node (lf 3408145) (lf 8781532959386884407304) (lf 3408145) (lf 3408145))) (node (node (lf 303139) (lf 918839888039215168) (lf 1071961172301299772) (lf 303139)) (node (lf 136351858475160) (lf 774706001218994206) (lf 136351858475160) (lf 136351858475160)) (node (lf 1558296054108602394) (lf 927853678659469364) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3293509) (lf 765690009226657806) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133315338245) (lf 83567380201488) (lf 801737501433020464) (lf 40133315338245)) (node (lf 59927477723179) (lf 94561490010128) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111478853765) (lf 900815587817930792) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960523) (lf 7600977402648716738632) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 90167201726500) (lf 44531361898509)) (node (lf 8781442908838841073806) (lf 1008922871206674448) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 1008900880973856812) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147497) (lf 7674584199774221926408) (lf 8121147497) (lf 8121147497))) (node (node (lf 88520954912905) (lf 100066497314868) (lf 828759092486406192) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 864774695634288664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1080959575597203502) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3178789) (lf 87970326347788) (lf 3178789) (lf 3178789))) (node (node (lf 94569074278532) (lf 1008916280780783688) (lf 8781695118660283990078) (lf 94569074278532)) (node (lf 1423172670715232300) (lf 8264925058224903012382) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 843843) (lf 1008906378532044854) (lf 843843) (lf 843843)) (node (lf 3457359) (lf 78072573820942) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 7674584206371291693076) (lf 1335431)) (node (lf 31338833174565) (lf 1117009268907638868) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372703) (lf 1008893184392511518) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241445) (lf 927847081589604410) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 113262784528400) (lf 1044939577892864062) (lf 2885787659)) (node (lf 96768634421388) (lf 1080959575597105168) (lf 96768634421388) (lf 96768634421388)) (node (lf 57729259986953) (lf 109955995090984) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436039342) (lf 9150539935839179931724) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46730922074131) (lf 107215269134376) (lf 8560081975002093977638) (lf 46730922074131)) (node (lf 62126769446929) (lf 783709901133512728) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071971074416623758) (lf 7822284272944942678060) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121098337) (lf 6789194527430081380360) (lf 8121098337) (lf 8121098337))) (node (node (lf 1310860) (lf 900827140072210486) (lf 7674674294856513683506) (lf 1310860)) (node (lf 9076653868811560468630) (lf 7822338305145354944536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254427353238) (lf 9150539919346505515054) (lf 135254427353238) (lf 135254427353238)) (node (lf 3211569) (lf 936825693676208140) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 855765297222090772) (lf 4630814725)) (node (lf 57728186064937) (lf 1008889885857349648) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362543153) (lf 7600977379558972555294) (lf 4362543153) (lf 4362543153)) (node (lf 15503777959) (lf 1117005965339246650) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 878297595049787416) (lf 765702100633337892) (lf 13758472325)) (node (lf 61026049810447) (lf 1080963973643681808) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 954875276826345512) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584194609) (lf 7674476113383164837896) (lf 7584194609) (lf 7584194609))) (node (node (lf 2080563207) (lf 954857689941966892) (lf 7674701309857208188966) (lf 2080563207)) (node (lf 32439284441139) (lf 7379472332187444281368) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192781) (lf 8265069181109560524844) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 882780298319200264) (lf 3211529) (lf 3211529))) (node (node (lf 104464276177038) (lf 116559171977274) (lf 936849882932019256) (lf 104464276177038)) (node (lf 35737953443865) (lf 86864908582942) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 900825483422728244) (lf 15101272265) (lf 15101272265)) (node (lf 3178813) (lf 738668408241160206) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 90170691780644) (lf 9597689991)) (node (lf 783720904639398026) (lf 3489988624) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1630403) (lf 94561892663336) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 8855355995265201438784) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198697611) (lf 1080947480969371672) (lf 801730900873592868) (lf 113811198697611)) (node (lf 131404458762415) (lf 927851479636181008) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 7600842279266732589100) (lf 1679437) (lf 1679437)) (node (lf 2040021) (lf 828750301493657608) (lf 2040021) (lf 2040021))) (node (node (lf 10330428896601853558792) (lf 900815593925050414) (lf 936842186350624810) (lf 10330428896601853558792)) (node (lf 33538930286629) (lf 864774695634239512) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353741) (lf 1008901980485484590) (lf 132506252353741) (lf 132506252353741)) (node (lf 3375385) (lf 1044909887589253128) (lf 3375385) (lf 3375385))) (node (node (lf 1351843) (lf 954868685058244672) (lf 1071964470836232252) (lf 1351843)) (node (lf 34638710399019) (lf 7600833264370896437278) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 1117004865827602484) (lf 1843297) (lf 1843297)) (node (lf 3424585) (lf 6789203537927871021070) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926016521) (lf 107212987154448) (lf 1044931881311469616) (lf 40134926016521)) (node (lf 59926672416805) (lf 900814488306286608) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 1080959575597105192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429734148749317144620) (lf 9150503904843137646664) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 26939175837705) (lf 918841536971112478) (lf 855774096402137124) (lf 26939175837705)) (node (lf 1450033) (lf 1117015860944044048) (lf 1450033) (lf 1450033)) (node (lf 13758922892) (lf 7084369473998944649260) (lf 13758922892) (lf 13758922892)) (node (lf 16712130745) (lf 6272640657369000624136) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715631349897) (lf 107215269134388) (lf 855780690384879664) (lf 101715631349897)) (node (lf 101717107957911) (lf 954846689523875864) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295802005) (lf 7600923345159537033262) (lf 14295802005) (lf 14295802005)) (node (lf 3326245) (lf 6789140486433576091660) (lf 3326245) (lf 3326245))) (node (node (lf 1026915284114751620) (lf 1117002666804314179) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592315) (lf 864777994169122846) (lf 4362592315) (lf 4362592315)) (node (lf 1892581) (lf 7600923349557583544374) (lf 1892581) (lf 1892581)) (node (lf 3375445) (lf 855762001774231566) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 792721505279934484) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148527) (lf 1008893184392462366) (lf 34638576148527) (lf 34638576148527)) (node (lf 1597603) (lf 7822338321638029361206) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605869319544422404) (lf 13086654480) (lf 1044932980823097394) (lf 79791760605869319544422404)) (node (lf 59927477723173) (lf 1080958476085461008) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302181895) (lf 112155286732840) (lf 5302181895) (lf 5302181895)) (node (lf 7449960527) (lf 8855392028460266979400) (lf 7449960527) (lf 7449960527))) (node (node (lf 82209907429028706310520840) (lf 1008913529518686238) (lf 1044925280752042020) (lf 82209907429028706310520840)) (node (lf 26941189333009) (lf 711652307498156056) (lf 26941189333009) (lf 26941189333009)) (node (lf 12322920481182758551622) (lf 864785690750566444) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 136904835801273) (lf 7674593206973476683784) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7969714099905612644488) (lf 116559171977268) (lf 1071953475719888944) (lf 7969714099905612644488)) (node (lf 101717107859607) (lf 7527136356769936703512) (lf 101717107859607) (lf 101717107859607)) (node (lf 680007) (lf 8265042160611307880494) (lf 680007) (lf 680007)) (node (lf 3309863) (lf 747674507984289804) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3342691) (lf 765693304540315668) (lf 1335443)) (node (lf 57727649128487) (lf 1117024662070427760) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565935485086) (lf 7600923336363444011038) (lf 105565935485086) (lf 105565935485086)) (node (lf 7449944167) (lf 927851479636181050) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 131952334995472) (lf 6494001601647080685604) (lf 1155085)) (node (lf 34637904994343) (lf 109955995041808) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135164195684672269221896) (lf 918839882200645672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856946257) (lf 9150539936938691559502) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876947) (lf 131952334995496) (lf 828753594928267302) (lf 10268876947)) (node (lf 91882494649641645356941328) (lf 900803493189976088) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62127843434573) (lf 7600959372857044434988) (lf 62127843434573) (lf 62127843434573)) (node (lf 3187075) (lf 792708308456046600) (lf 3187075) (lf 3187075))) (node (node (lf 1288063580369010710) (lf 1008913531129298998) (lf 97863783120946) (lf 1288063580369010710)) (node (lf 66524279136309) (lf 8265069170114444247064) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385241) (lf 864791188308672564) (lf 5973385241) (lf 5973385241)) (node (lf 3506485) (lf 855760902262603788) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 7674701299961603538964) (lf 10000375941)) (node (lf 1400875) (lf 86864908501008) (lf 1400875) (lf 1400875)) (node (lf 106115288670369) (lf 7822347315643144585246) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 1117015860944044090) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 17043571204103) (lf 107212584730648) (lf 6789194542823244169252) (lf 17043571204103)) (node (lf 91277957943850287122169870) (lf 123151745237008) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013001) (lf 1008922871206674472) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192074417) (lf 639585917903945736) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282175639) (lf 1080958479508570156) (lf 6567833617236861780010) (lf 12282175639)) (node (lf 100067571941522) (lf 8855211858086892765208) (lf 100067571941522) (lf 100067571941522)) (node (lf 62127843385361) (lf 9150539918246993887276) (lf 62127843385361) (lf 62127843385361)) (node (lf 3195149) (lf 7231979435594699227144) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954585) (lf 131954482479162) (lf 8560226100085774745656) (lf 123705863954585)) (node (lf 94300641405253634983526424) (lf 918821190502776862) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711884953) (lf 1080969471201902644) (lf 16711884953) (lf 16711884953)) (node (lf 3408193) (lf 7010510423617259749390) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 855775199403425830) (lf 11208351879)) (node (lf 33538393350187) (lf 112155286634512) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734412128261) (lf 1008900880973791272) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117024664621465828) (lf 9150512907644345892928) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 783713206178758790) (lf 89620801290270) (lf 8560118002699601379364) (lf 783713206178758790)) (node (lf 105015105904783) (lf 927853678659469328) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162573) (lf 819749693805723692) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147447) (lf 1044923083607834632) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560971784) (lf 954858789453594670) (lf 8560145027595900534826) (lf 10330573028832560971784)) (node (lf 1499191) (lf 1080947480969248792) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670280) (lf 7822239238048180518958) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3522841) (lf 7674485122781442850828) (lf 3522841) (lf 3522841))) (node (node (lf 29140078370853) (lf 1080971125838446656) (lf 1071984262045827132) (lf 29140078370853)) (node (lf 11584834533905444192282) (lf 783713200071098398) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101264032) (lf 1008922871206674484) (lf 15101264032) (lf 15101264032)) (node (lf 3391821) (lf 7010591488410552565774) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 855771900063236116) (lf 1106053)) (node (lf 127005875298439) (lf 954876383787122766) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228341807) (lf 7084369466302363254814) (lf 4228341807) (lf 4228341807)) (node (lf 7047258181) (lf 8265096208204882935862) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803497552822404) (lf 13086703632) (lf 104464342564924) (lf 900803497552822404)) (node (lf 97318390292621) (lf 95661404307472) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503843527) (lf 136347495333928) (lf 15503843527) (lf 15503843527)) (node (lf 132507192058063) (lf 9150666034429723279432) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 1116999920575774750) (lf 765703200144965670) (lf 3422724115)) (node (lf 26941055115281) (lf 7526983234382605828120) (lf 26941055115281) (lf 26941055115281)) (node (lf 12322920480632667160590) (lf 954857684640153644) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 210014640652350) (lf 6494019600652427411464) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7969822190145161560200) (lf 131954482479156) (lf 8781587024572645507120) (lf 7969822190145161560200)) (node (lf 135802505322675) (lf 8855301930079440338968) (lf 135802505322675) (lf 135802505322675)) (node (lf 12618104419557378146326) (lf 8265060175009817395246) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3195179) (lf 765688909715030028) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3309929) (lf 6789203541226405904404) (lf 872488965)) (node (lf 31339370061861) (lf 83566373568528) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260913) (lf 9150449838557864919070) (lf 35738356260913) (lf 35738356260913)) (node (lf 16577798375) (lf 1117002666804314170) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017446539126980612) (lf 136352529055760) (lf 7674593222366639472676) (lf 81000834017446539126980612)) (node (lf 61027123601455) (lf 123151745187856) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595147973) (lf 1080969471201902632) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856913457) (lf 9150593983432754987092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235077) (lf 878301994438541356) (lf 828753598149492774) (lf 117108257235077)) (node (lf 132504104607917) (lf 1080947480969150488) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523123217) (lf 9150485875051465343020) (lf 44535523123217) (lf 44535523123217)) (node (lf 3293443) (lf 828737102253850632) (lf 3293443) (lf 3293443))) (node (node (lf 88521357582479) (lf 107215269134394) (lf 8560145031993947045938) (lf 88521357582479)) (node (lf 66524279136281) (lf 8855392002071987912728) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 1116992771199516724) (lf 8120901705) (lf 8120901705)) (node (lf 3506487) (lf 666610814203101198) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 801730904363253796) (lf 13221666949)) (node (lf 90068884532267570048622626) (lf 918821190502694928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115624206496) (lf 9150539910550412492830) (lf 106115624206496) (lf 106115624206496)) (node (lf 66527500509225) (lf 7822320312737077985344) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789794827) (lf 918841536568459288) (lf 8560081973902582349860) (lf 43432789794827)) (node (lf 105015240155307) (lf 918839882200645648) (lf 105015240155307) (lf 105015240155307)) (node (lf 7969930299079227113608) (lf 1117024657037197352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507124957360) (lf 7010429355525432049672) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12282224791) (lf 95668450787374) (lf 801734196187250730) (lf 12282224791)) (node (lf 100067571941522) (lf 783709901938868248) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709085573325) (lf 819750793317351470) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 8781505937789120135176) (lf 3211535) (lf 3211535))) (node (node (lf 15101075617) (lf 900825489529700416) (lf 936853181466918972) (lf 15101075617)) (node (lf 136902151184537) (lf 6420241643651337650206) (lf 136902151184537) (lf 136902151184537)) (node (lf 680011) (lf 1008916274136809524) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 765690006005432334) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3211649) (lf 93469226270762) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 131948911853584) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747322053) (lf 819750793317302312) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117024664621449416) (lf 8855446067257749012544) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 927837191354310790) (lf 89620801339422) (lf 882795691481989156) (lf 927837191354310790)) (node (lf 131404458746023) (lf 1008919572671741968) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827885064449117683724) (lf 918828887084269612) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781943) (lf 6789140484234552836104) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 1080959579020197934) (lf 801737494722134064) (lf 88520954929289)) (node (lf 34638441930775) (lf 8264961083723387158552) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 864786790262194222) (lf 1744981) (lf 1744981)) (node (lf 3473695) (lf 828750301762093068) (lf 3473695) (lf 3473695))) (node (node (lf 88255274378863047984037892) (lf 927851487487967304) (lf 8560226103384309628990) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 7379481342685233922078) (lf 35738221977645) (lf 35738221977645)) (node (lf 876645) (lf 1117015860944044084) (lf 876645) (lf 876645)) (node (lf 3359055) (lf 882783596854083598) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 6789140490831622602772) (lf 1597573)) (node (lf 1035927981061849222) (lf 1008922877850550356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309023) (lf 864777994169171998) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 9150666024534118629430) (lf 6778560549) (lf 6778560549))) (node (node (lf 109961364447364) (lf 107215269134352) (lf 10738303036) (lf 109961364447364)) (node (lf 96768634470564) (lf 927837185984806928) (lf 96768634470564) (lf 96768634470564)) (node (lf 1646665) (lf 1080963973643681832) (lf 1646665) (lf 1646665)) (node (lf 131957436235982) (lf 9150512914241415659596) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 97866602414227) (lf 107214597963816) (lf 6789194543922755797030) (lf 97866602414227)) (node (lf 35737416572945) (lf 8855148807692109463576) (lf 35737416572945) (lf 35737416572945)) (node (lf 130855844044998) (lf 7379562415175108132908) (lf 130855844044998) (lf 130855844044998)) (node (lf 925793) (lf 7674611221371986198536) (lf 925793) (lf 925793))) (node (node (lf 10805747853) (lf 107214597996598) (lf 828760191998033970) (lf 10805747853)) (node (lf 9076653869361651925142) (lf 8265042148516679974936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 9150512897748741242926) (lf 2023623) (lf 2023623)) (node (lf 3359023) (lf 7674674273965792755724) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 828743699323617300) (lf 4630618117)) (node (lf 57728185999397) (lf 918817891967762448) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592305) (lf 8265042151815214858270) (lf 4362592305) (lf 4362592305)) (node (lf 16040911047) (lf 1117004865827602490) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988683) (lf 774708756306296856) (lf 6494019616045590200356) (lf 11610988683)) (node (lf 61026049810471) (lf 864791188308672528) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 1008916274136809512) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194665) (lf 101160640282680) (lf 7584194665) (lf 7584194665))) (node (node (lf 2080579607) (lf 878307491996762156) (lf 1044926379994873894) (lf 2080579607)) (node (lf 131954281685166) (lf 6715389545532692463640) (lf 131954281685166) (lf 131954281685166)) (node (lf 53331750395977) (lf 8855355984270085161004) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 8560117987306438590472) (lf 3514795) (lf 3514795))) (node (node (lf 104464343359638) (lf 112163272884282) (lf 1044932977333436466) (lf 104464343359638)) (node (lf 31339638497305) (lf 9150666008041444212760) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368585) (lf 123151745237044) (lf 14564368585) (lf 14564368585)) (node (lf 3359035) (lf 936836692953399310) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 882795697656070180) (lf 2617319431)) (node (lf 96218878664843) (lf 1116979577059786768) (lf 96218878664843) (lf 96218878664843)) (node (lf 565315) (lf 783720896249823272) (lf 565315) (lf 565315)) (node (lf 108807751488355205353373736) (lf 7600977398250670227520) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81605370723237347941498886) (lf 1008913529116033048) (lf 7010564478907416199204) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 1080969471201902608) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443753096) (lf 7084333445201925619756) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506722107568) (lf 765699906710355976) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 13745439023113) (lf 107214061125678) (lf 828755797172748330) (lf 13745439023113)) (node (lf 33538661834789) (lf 8264925054926368129048) (lf 33538661834789) (lf 33538661834789)) (node (lf 132506252353743) (lf 918829986595897390) (lf 132506252353743) (lf 132506252353743)) (node (lf 3440913) (lf 8560226073697495678984) (lf 3440913) (lf 3440913))) (node (node (lf 319523) (lf 918841539252813888) (lf 936856480001851452) (lf 319523)) (node (lf 1116998273120780440) (lf 7084324430306089467934) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321749) (lf 954875276826345524) (lf 6510321749) (lf 6510321749)) (node (lf 3342661) (lf 6789194530728616263694) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209157) (lf 107212584452112) (lf 828759099197292592) (lf 40133852209157)) (node (lf 59926403964941) (lf 819749693805658128) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377247941) (lf 927837185984806952) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960491) (lf 7822338331533634011208) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854089) (lf 900809546275553310) (lf 1071946878650122276) (lf 26939175854089)) (node (lf 8781505959783715651726) (lf 1080980466318344208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13960323268) (lf 1080958476085526572) (lf 13960323268) (lf 13960323268)) (node (lf 8121032761) (lf 8560027915313891016712) (lf 8121032761) (lf 8121032761))) (node (node (lf 101715631349909) (lf 10939220020) (lf 7010591507102250238000) (lf 101715631349909)) (node (lf 93696104730989123407757334) (lf 900803493190123544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544200349672429731860) (lf 1116988373153038382) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3195173) (lf 6125057699778824273932) (lf 3195173) (lf 3195173))) (node (node (lf 125355869642914) (lf 1080973874818842696) (lf 1071961172301676606) (lf 125355869642914)) (node (lf 1564735) (lf 9150368773764572102686) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1080963973643714614) (lf 942187) (lf 942187)) (node (lf 3539279) (lf 1071934784022216718) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 738671709997269012) (lf 1597575)) (node (lf 22542605918217) (lf 1080987068958376032) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691307167) (lf 1080950779504181278) (lf 106115691307167) (lf 106115691307167)) (node (lf 1876165) (lf 954868679756480570) (lf 1876165) (lf 1876165))) (node (node (lf 2885804043) (lf 116559171977232) (lf 104464342941758) (lf 2885804043)) (node (lf 1433647) (lf 1116988373152940048) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 123151745237032) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407076245678) (lf 8855446073854818779212) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122323) (lf 109964249595944) (lf 8781442903887011250214) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 83566373699608) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130855776862350) (lf 8265006130714777223212) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121098305) (lf 792708305234821128) (lf 8121098305) (lf 8121098305))) (node (node (lf 1212556) (lf 918841538581725238) (lf 828760195219259442) (lf 1212556)) (node (lf 1515577) (lf 8265060162915189489688) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 8855446057362144362542) (lf 1777753) (lf 1777753)) (node (lf 3244337) (lf 1044912086343712780) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 882786895388966932) (lf 9463472261)) (node (lf 57727649128457) (lf 1080947480969019408) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 7822338308443889827870) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870068535266164902) (lf 1008922871206674490) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758734477) (lf 89620398637080) (lf 7010528450110397169700) (lf 13758734477)) (node (lf 34637770711055) (lf 1116992771199516688) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906181) (lf 1008918473160097832) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161873) (lf 630578721870413832) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691241495) (lf 1008900880973791267) (lf 8560145025396877279270) (lf 3691241495)) (node (lf 92484965266054652776169490) (lf 7527046284777389129752) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395921) (lf 8855364991469339918380) (lf 53331750395921) (lf 53331750395921)) (node (lf 3227913) (lf 936823494652952584) (lf 3227913) (lf 3227913))) (node (node (lf 10805829785) (lf 116561319460922) (lf 1044936275599523896) (lf 10805829785)) (node (lf 66524816023593) (lf 819741997224230942) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950553) (lf 918839882200645684) (lf 16711950553) (lf 16711950553)) (node (lf 3244349) (lf 7674584203072756809742) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 792724804620124198) (lf 10134560903)) (node (lf 94569476931722) (lf 100059182333968) (lf 94569476931722) (lf 94569476931722)) (node (lf 1613893) (lf 864785690750451752) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 9150503900445091135552) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 1080971123154092056) (lf 8781451909986754379812) (lf 96217938911367)) (node (lf 131403519221903) (lf 954873077803057168) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 7822203208151649861676) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876181) (lf 87970057519112) (lf 1876181) (lf 1876181))) (node (node (lf 10330573011789929414664) (lf 900827139535339566) (lf 1044928579018129450) (lf 10330573011789929414664)) (node (lf 33538930286613) (lf 918817891967991832) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353737) (lf 1080959575597154350) (lf 132506252353737) (lf 132506252353737)) (node (lf 3408153) (lf 8781695088973470040072) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 954870336271843392) (lf 1044949469739221052) (lf 1368227)) (node (lf 33539064487979) (lf 7822194193255813709854) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401323098192) (lf 954876376337989684) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457353) (lf 801718803024461838) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926082057) (lf 95668450738192) (lf 96767761547312) (lf 40134926082057)) (node (lf 33538393350157) (lf 918828887084204048) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670170696942895236) (lf 1116988373152940072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110016382146554406048989228) (lf 7822347338732888768584) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361882121) (lf 927848736225869854) (lf 7674728330355460833316) (lf 44531361882121)) (node (lf 26941189365801) (lf 1117024657037197328) (lf 26941189365801) (lf 26941189365801)) (node (lf 114362968211596) (lf 7822239236948668891180) (lf 114362968211596) (lf 114362968211596)) (node (lf 136905775456441) (lf 6494001586253917896712) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119307817394313) (lf 109962102112308) (lf 882802288551755824) (lf 119307817394313)) (node (lf 135802102669491) (lf 1008889885857628184) (lf 135802102669491) (lf 135802102669491)) (node (lf 118761551593620) (lf 8265006131814288850990) (lf 118761551593620) (lf 118761551593620)) (node (lf 3162407) (lf 738667308729532428) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 1117002671837872200) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211743) (lf 900806791724957726) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 8265006136212335362102) (lf 1876163) (lf 1876163)) (node (lf 3391829) (lf 8781505941087655018510) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 801728704534691860) (lf 90119)) (node (lf 88859811120685952352403462) (lf 1080976071694614604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148511) (lf 1080950779504132126) (lf 34638576148511) (lf 34638576148511)) (node (lf 126459139604642) (lf 8855355989767643299894) (lf 126459139604642) (lf 126459139604642))) (node (node (lf 110511187370119) (lf 107214597963792) (lf 97867273175090) (lf 110511187370119)) (node (lf 59926403915789) (lf 1116987273641295888) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893181639) (lf 113254932578344) (lf 13893181639) (lf 13893181639)) (node (lf 7449927759) (lf 9150539933640156676168) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035389090457605750796) (lf 1080953531370700830) (lf 8781695104366632828964) (lf 10035389090457605750796)) (node (lf 35737416622097) (lf 711652307900809240) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322785372643846045710) (lf 900814488306401324) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1121531562716496056) (lf 8560036922513145774088) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7969822190145161576596) (lf 123156241842228) (lf 7674701315354766327856) (lf 7969822190145161576596)) (node (lf 135802102669479) (lf 7600923333064909127704) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 8855337970971087274030) (lf 974919) (lf 974919)) (node (lf 3326247) (lf 6494019602851450667020) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3178857) (lf 6567833605142233874452) (lf 1597587)) (node (lf 31338833174537) (lf 711652306021711888) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015575691422) (lf 7822284265248361283614) (lf 105015575691422) (lf 105015575691422)) (node (lf 7047274535) (lf 954873077803057210) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 131948912074768) (lf 6789149506826970382372) (lf 42334217707533)) (node (lf 26941189316623) (lf 112155286732816) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 927847081589604392) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856946225) (lf 8855446074954330406990) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408787) (lf 131954482479144) (lf 7010591501604692099110) (lf 14295408787)) (node (lf 106114751783085) (lf 918817891967893528) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523155985) (lf 7822320301741961707564) (lf 44535523155985) (lf 44535523155985)) (node (lf 3195139) (lf 6789203534629336137736) (lf 3195139) (lf 3195139))) (node (node (lf 1288063580369010702) (lf 1080963977066709046) (lf 1071954575231516722) (lf 1288063580369010702)) (node (lf 35737953558553) (lf 8855364980474223640600) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 918834384642424884) (lf 6510288969) (lf 6510288969)) (node (lf 3359031) (lf 8781505939988143390732) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 747687708834709540) (lf 11074117765)) (node (lf 32438747504683) (lf 86865311154192) (lf 32438747504683) (lf 32438747504683)) (node (lf 869299194036617376) (lf 9150512888952648220702) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642313) (lf 1117024657037197370) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 25840603766799) (lf 864780748853870616) (lf 792723698397610020) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 131948912001040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 1080980466318344232) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507191877809) (lf 7674485120582419595272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546515) (lf 1080971124496269356) (lf 792726996932493354) (lf 10671546515)) (node (lf 12215279778) (lf 9150359763266782461976) (lf 12215279778) (lf 12215279778)) (node (lf 62128917192721) (lf 8855446056262632734764) (lf 62128917192721) (lf 62128917192721)) (node (lf 3244301) (lf 7674701293364533772296) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454623) (lf 136350381572154) (lf 936849884811231288) (lf 123708011454623)) (node (lf 106115288719513) (lf 1008893184392364062) (lf 106115288719513) (lf 106115288719513)) (node (lf 9150593986187708924056) (lf 1116998268757737524) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3440961) (lf 8781397854696597929998) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 792727003643379754) (lf 13355835527)) (node (lf 26941055131661) (lf 113254932480016) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 1080958476085461032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 8265096213702441074752) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 927828394254614662) (lf 107212987334686) (lf 828752498637864996) (lf 927828394254614662)) (node (lf 131404458746027) (lf 1008918473160097808) (lf 131404458746027) (lf 131404458746027)) (node (lf 59929625468997) (lf 94561892728876) (lf 59929625468997) (lf 59929625468997)) (node (lf 974903) (lf 6125057697579801018376) (lf 974903) (lf 974903))) (node (node (lf 88520954929301) (lf 954870335063883822) (lf 855777394937020458) (lf 88520954929301)) (node (lf 34638441930803) (lf 1116976278525083672) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080987069898653896) (lf 8264961095818015064110) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3359007) (lf 639588120148426764) (lf 3359007) (lf 3359007))) (node (node (lf 55528894308389) (lf 1116998271643877440) (lf 130849266565180) (lf 55528894308389)) (node (lf 35738222026805) (lf 6715398556030482104350) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101198496) (lf 1080980466318344244) (lf 15101198496) (lf 15101198496)) (node (lf 3440973) (lf 7674674275065304383502) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1044923084413141012) (lf 1138821)) (node (lf 819750800901554310) (lf 1008919579315667022) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228341791) (lf 8264961087021922041886) (lf 4228341791) (lf 4228341791)) (node (lf 7047258149) (lf 8855392018564662329398) (lf 7047258149) (lf 7047258149))) (node (node (lf 109960357789828) (lf 105557411520528) (lf 107762877497404) (lf 109960357789828)) (node (lf 95119232770189) (lf 864786790262095888) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893165191) (lf 100059450884136) (lf 13893165191) (lf 13893165191)) (node (lf 132507192058031) (lf 7822347340931912024140) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 94568939094056) (lf 7674611237864660615206) (lf 10134659219)) (node (lf 35737416605713) (lf 7600770210677578252312) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858267791) (lf 1008900880973905964) (lf 114912858267791) (lf 114912858267791)) (node (lf 991345) (lf 765686707470549000) (lf 991345) (lf 991345))) (node (node (lf 3959676955) (lf 136350381572148) (lf 1044931877821808688) (lf 3959676955)) (node (lf 135801968418983) (lf 9150449835259330035736) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 8855355985369596788782) (lf 1777863) (lf 1777863)) (node (lf 3244331) (lf 792710504258076684) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 801722101559345172) (lf 2483101701)) (node (lf 26940786647049) (lf 83566776221712) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592317) (lf 7527172388865490616350) (lf 4362592317) (lf 4362592317)) (node (lf 15638257863) (lf 954875276826345530) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270329483274) (lf 734173610880778264) (lf 8560036937906308562980) (lf 9887797121270329483274)) (node (lf 61026184060943) (lf 131948911951888) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 1116998268757737512) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211025) (lf 9150666041026793046100) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295408773) (lf 94568939208748) (lf 855775192826740774) (lf 14295408773)) (node (lf 105564995961004) (lf 1116976278524985368) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192783) (lf 7600977387255553949740) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326211) (lf 7010591485112017682440) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282383) (lf 109962102112314) (lf 855781792983531570) (lf 105014166282383)) (node (lf 35737953542185) (lf 9150539907251877609496) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 105557411708980) (lf 5973286937) (lf 5973286937)) (node (lf 3522871) (lf 828750301896310798) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 828752502127525924) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 954849988058529808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 869299194036617376) (lf 8855446048566051340318) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108807751488355205487820840) (lf 8265042170506912530496) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43432789794823) (lf 927831143637172248) (lf 792723701618835492) (lf 43432789794823)) (node (lf 97318524510351) (lf 927847081589604368) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 783720896652492844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1085498367650955440) (lf 7674512142180183867400) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12282159239) (lf 819750800632234030) (lf 7010564482205951082538) (lf 12282159239)) (node (lf 33538930286643) (lf 7379481339386699038744) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178595533) (lf 95661404356654) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293455) (lf 7674728314962298044424) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454617) (lf 900825483422752832) (lf 1044939574134423612) (lf 123708011454617)) (node (lf 105565532897432) (lf 774706000816341022) (lf 105565532897432) (lf 105565532897432)) (node (lf 679963) (lf 1080973869248479284) (lf 679963) (lf 679963)) (node (lf 3195205) (lf 7010528438015769264142) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 131954482479139) (lf 855777398426681386) (lf 1122313)) (node (lf 59926403964965) (lf 136347495235600) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 95661404307496) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 9150593972437638709312) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 107212987383838) (lf 936838887815741476) (lf 9346855575561)) (node (lf 131403384938639) (lf 1080977167783411728) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 927836086473228332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136356019617974) (lf 738665109706276872) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 101715631349911) (lf 1080971124630487086) (lf 7674647272159237783600) (lf 101715631349911)) (node (lf 34638307680295) (lf 8855256894083166552088) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995510293) (lf 954858784151781422) (lf 51132995510293) (lf 51132995510293)) (node (lf 3490079) (lf 87970325954572) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 954873083104755784) (lf 8781587032269226901566) (lf 88255274414891845003001860)) (node (lf 11658630518499585720364) (lf 7527055295275178770462) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 942181) (lf 1117024657037197364) (lf 942181) (lf 942181)) (node (lf 3408207) (lf 936826793187835918) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 738671706776043540) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1080980471888609364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 900806791725006878) (lf 4228243487) (lf 4228243487)) (node (lf 1908965) (lf 900825483422728250) (lf 1908965) (lf 1908965))) (node (node (lf 1138699) (lf 112163272884240) (lf 130852622024764) (lf 1138699)) (node (lf 96768634470540) (lf 954858784151683088) (lf 96768634470540) (lf 96768634470540)) (node (lf 57729259987013) (lf 1116992771199516712) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436235950) (lf 8265096220299510841420) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1220629) (lf 10939220008) (lf 792724797909237798) (lf 1220629)) (node (lf 62126769446953) (lf 9150296712871999160344) (lf 62126769446953) (lf 62126769446953)) (node (lf 114363102445710) (lf 7527136367765052981292) (lf 114363102445710) (lf 114363102445710)) (node (lf 925761) (lf 8560054936911655288840) (lf 925761) (lf 925761))) (node (node (lf 10738630796) (lf 864791194952532022) (lf 7010591508201761865778) (lf 10738630796)) (node (lf 9076626847213796245654) (lf 8855337958876459368472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 8265096203806836424750) (lf 1630359) (lf 1630359)) (node (lf 3457327) (lf 828739304498331660) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 7010591491709087449108) (lf 2483200005)) (node (lf 57727112224777) (lf 927825091356721168) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575929) (lf 8855337962174994251806) (lf 4362575929) (lf 4362575929)) (node (lf 16040911015) (lf 954876376337989690) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 878296495538143256) (lf 6567806592340562624548) (lf 13758472331)) (node (lf 34637770743823) (lf 954863182198259728) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311039013061) (lf 1080973869248479272) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722695761) (lf 6051162634893771505672) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 900814494413422636) (lf 91266713354278) (lf 3691192343)) (node (lf 131954281685164) (lf 774702702684110872) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843418185) (lf 9150503889449974857772) (lf 62127843418185) (lf 62127843418185)) (node (lf 3547567) (lf 828737105475076104) (lf 3547567) (lf 3547567))) (node (node (lf 104464343359630) (lf 113260637044794) (lf 855785088431390776) (lf 104464343359630)) (node (lf 66524279119913) (lf 774706000279437342) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 131948912001076) (lf 16711885013) (lf 16711885013)) (node (lf 3391803) (lf 1071944681774759950) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 936838893184614436) (lf 2617368583)) (node (lf 783720904639398026) (lf 94560953106448) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 614467) (lf 94561490010152) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 7822338327135587500096) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 96217938911371) (lf 1080947480969109528) (lf 7231925407792333471780) (lf 96217938911371)) (node (lf 131403519221927) (lf 1116998268757737488) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 7379481350381815316524) (lf 5302231115) (lf 5302231115)) (node (lf 1666396741031313458) (lf 792721504474628104) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 31337759301653) (lf 864786796906020910) (lf 855777391849996330) (lf 31337759301653)) (node (lf 33538661834773) (lf 8855220865286147522584) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556937) (lf 927837185984856110) (lf 123709085556937) (lf 123709085556937)) (node (lf 3457297) (lf 936823496532164616) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 927847087293972544) (lf 1044942872669356092) (lf 352291)) (node (lf 136352328261784) (lf 7379472335485979164702) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321741) (lf 1008918473160097844) (lf 6510321741) (lf 6510321741)) (node (lf 3375433) (lf 792711603769704462) (lf 3375433) (lf 3375433)))) (node (node (node (lf 22541666230281) (lf 89620801110032) (lf 96767761154096) (lf 22541666230281)) (node (lf 33538393350181) (lf 94561892663312) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670172896167502018) (lf 954858784151683112) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129722466349) (lf 8265060189303468556360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 900827138461597726) (lf 7674701308757696561188) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 1117009263874179088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114362968211596) (lf 1116987273641361452) (lf 114362968211596) (lf 114362968211596)) (node (lf 13872496543862660726840) (lf 738665112927502344) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 101715094446217) (lf 13086703668) (lf 7674674293757002055728) (lf 101715094446217)) (node (lf 105015777091763) (lf 918817891968040984) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544182333624451366932) (lf 7379562416274619760686) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227941) (lf 6272631652368769122316) (lf 3227941) (lf 3227941))) (node (node (lf 1026915284114751620) (lf 1117002666804314147) (lf 936856481880997956) (lf 1026915284114751620)) (node (lf 35738356244535) (lf 819741997224329246) (lf 35738356244535) (lf 35738356244535)) (node (lf 942147) (lf 1116992771199549494) (lf 942147) (lf 942147)) (node (lf 3211601) (lf 7231979438893234110478) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 6567788569145960087572) (lf 1204363)) (node (lf 57727112241189) (lf 1117015865977405536) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015642808479) (lf 1116979577060016158) (lf 105015642808479) (lf 105015642808479)) (node (lf 1876133) (lf 1008911876090232890) (lf 1876133) (lf 1876133))) (node (node (lf 9597722763) (lf 116561319460880) (lf 1071961175657136190) (lf 9597722763)) (node (lf 26941189349415) (lf 100059182432272) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 131948912001064) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 9150593979034708475980) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029701) (lf 113262784528424) (lf 6789203551122010554406) (lf 29138736029701)) (node (lf 91882494649641645491191848) (lf 819738698689347608) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1712209) (lf 8855301941074556616748) (lf 1712209) (lf 1712209)) (node (lf 7584096321) (lf 7231916385199915925512) (lf 7584096321) (lf 7584096321))) (node (node (lf 10738630796) (lf 927848737836482614) (lf 8781478939281100046386) (lf 10738630796)) (node (lf 35737953558581) (lf 8855355973274968883224) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288981) (lf 9150593962542034059310) (lf 6510288981) (lf 6510288981)) (node (lf 3326257) (lf 76973062193164) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 936830091722719252) (lf 10000343173)) (node (lf 57728185999369) (lf 1116976278524854288) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691389105) (lf 8265060166213724373022) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 1080980466318344250) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 819744752580083736) (lf 8560054952304818077732) (lf 918828891447050372)) (node (lf 61027123585063) (lf 105557411708944) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502109321) (lf 1080976068271767592) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161841) (lf 720654014831771656) (lf 7584161841) (lf 7584161841))) (node (node (lf 10268893331) (lf 1008900885470511148) (lf 8560226090190170095654) (lf 10268893331)) (node (lf 92487031319406406334308386) (lf 7600833261072361553944) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418129) (lf 9150512896649229615148) (lf 62127843418129) (lf 62127843418129)) (node (lf 3293449) (lf 1044909887320457224) (lf 3293449) (lf 3293449))) (node (node (lf 12953329823) (lf 123156241842234) (lf 101162318004280) (lf 12953329823)) (node (lf 66524816023577) (lf 86865311236126) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 927847081589604404) (lf 15101272217) (lf 15101272217)) (node (lf 3326269) (lf 738668411462385678) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 801732003874881574) (lf 11208302727)) (node (lf 95668988559498) (lf 3892641808) (lf 95668988559498) (lf 95668988559498)) (node (lf 46734412161093) (lf 900814488306286632) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899593) (lf 7822347334334842257472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124955783) (lf 1116982327987077144) (lf 828752495416639524) (lf 113810124955783)) (node (lf 105015105904807) (lf 1008916274136809488) (lf 105015105904807) (lf 105015105904807)) (node (lf 42336231399437) (lf 8264925065921484406828) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644866260) (lf 855771899257929736) (lf 16644866260) (lf 16644866260))) (node (node (lf 10330573028832560988180) (lf 918829992434565166) (lf 93465736609834) (lf 10330573028832560988180)) (node (lf 31339638464533) (lf 927825091356950552) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322191048) (lf 1116988373152989230) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3424537) (lf 1071931485487726600) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 114356457701436) (lf 1400995)) (node (lf 34638576115755) (lf 8264916051025648255006) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622460577) (lf 1008919572671742004) (lf 123709622460577) (lf 123709622460577)) (node (lf 3539273) (lf 7010564466812788293646) (lf 3539273) (lf 3539273)))) (node (node (node (lf 79790579942186610048679940) (lf 107214061027344) (lf 828760198708920370) (lf 79790579942186610048679940)) (node (lf 59927477755949) (lf 927836086473162768) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172895966150788) (lf 3892740136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 8265069196502723313736) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 954852741804097566) (lf 8560226089090658467876) (lf 44533509398541)) (node (lf 35737416622125) (lf 711652306692849688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 8264961094718503436332) (lf 1695823) (lf 1695823)) (node (lf 16712016089) (lf 6789149491433807593480) (lf 16712016089) (lf 16712016089))) (node (node (lf 119309428072601) (lf 112161125400628) (lf 936845484885508144) (lf 119309428072601)) (node (lf 105015777091751) (lf 1080947480969297944) (lf 105015777091751) (lf 105015777091751)) (node (lf 729171) (lf 8855301942174068244526) (lf 729171) (lf 729171)) (node (lf 3211559) (lf 7010501415318493364236) (lf 3211559) (lf 3211559))) (node (node (lf 88858040197222780681601030) (lf 927853686511222860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 918821190502875166) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 8855301946572114755638) (lf 1876131) (lf 1876131)) (node (lf 3424597) (lf 7674728318260832927758) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p37100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc1a28f331e7a0d6c0f88777108e1ef492083f2a5d3074c10d82bf04014b2605192c8a5cf497c3b947d3902e1f4a964c2cf04b549f69458772869307841a4437d843e3c121a2c34506fa11140f0834b022206621bed2e103c236c477981d3068e0d941bb83791e8e3c1493e837d1eaa183c313821f03da1dcc42b877d040a080402b829d05623b1c9408f1486fb0d1c1be837b03c20d2c380861702221b7c1eb85b9259215f293ec1e11b623bcc01b927ca5cb49247ab52e384d63cf2970cf3d25bf36c477982851ead4b763168606a5b70a3412e52a58d424b321a2cf211b623bcc95282191e0a0de40f082311eaa18c41a28214a5b307841a25299813a4a62952d2a506f20d1a8ffcf591e8e19d48ff434d83c20d3294ccdb11de609dc0e9824f259e19d41ed92991eb10d3600f834ca5970d1410b52a59e42078478292a5053a0a9c9419234a54b3c8495288570ee63cf40f08db11de6074c13b92cb1eae184c0f581ed1ce600ac01d803323fa04447a78ebb0c3a15ec09886df032a4862952cf051e424a941a352d79eae3d6490092cd8cde19ea952c78b0efa07846d88ef303a60d9496681ff0be218a400380571eb23b1c96a824f254a3c5296acdb11de64b4e13b8f3c868f07841a352d18eee0fbe42387bd07dd4b3e0e9826304954b366d88ef303a60d941bc8f05043208021a2c01906894b2e1bd811306914b26256859b0c5e19a2963c5b50b354b163808f32a587185c33352c19b623bcc95fc6131ead4ae695c8f4ea57b01ac10a52bb8c76166a95ccdb11de60d6476792b7809a48c2415c79d108e20aa95ac6bf063d4ace0eb877d0f16080c958c007049d1d1642c8744a55f0c7c35d8f56a55b3d641788ec6a4db49b412752ab8f1e4a1c92252a98cea3d62391c72300154a9e156831ea5430a7494f80571e8e4a8410147278e4e002a952c0a305d2097a0d8c1b101c94a8e0ea829d0402080c1b780571e8e0b9476352a18c520b9c7ac529f853a07541b5820103fe18a402b8f5905d23b1a94ec6ad0c9d4a6e42388348ecb215c3d047378e6e1d9294cc2ed1e8d4a5e033859a88ff116423f528d80d6166a942c62b0ccd494e31586648e571cac3de83f2a4a319ec18f9291106536c679e928d248e0a3c6d8928d248e0a3c75d8f570c3e49449298f2103b64a1494481f91e9e13f400884e906963cac1ec8f4705ca3b1c0788aa6a50b4a149469247051e3aec7ab925125123d3c27e84e91aa94a560328212a5271d14948c8590f354a1694681db053a4a1478292910426005c12f5285853a494c79081db25094a4614e92531e42076c31b825f1eb2028c1578ec69b63187c0ed8db103f14a3e3188f549b633aec7ab9251009e3d3c27e84e91b6107d60ed81f4a51b187c0ed81f50c3e494c0ed8297008e07e2398c73110714a2e42b877ca513076c027862103f149460ed861f03f200440258ecf1e7a0d5c92847258efa1c94418867aa50f1cac3c048258f2617e62fc873110494a1615392839d8e4a06051825e8a27116c03385130c6a124a93fc34f1e7949f6767927b82220d2a93cc671049949de18f92758efa215c3cc420d8c0e00a4106860700521bb40a78398a4e71e6419052718efe499642c878c83ef076c165926503ee17ec92e526f85960962936c6711ead49ae3858f58a4cf076c30f9266a4a7494c923526987de092c92f87ba83f7076c0fd526783f6076c932c00f04b5498e62a832b18b9498622c804f0c4211ea92fc8570f153b8e75d81951dc54976109801704b5496e22c84f908fd496600c848b0262170c2694749902e1d2292bc8470fa1494e1488ebb1eae3cf41458f1524a649560ed861f03f1494e04d867103ae09840ed80110056013c7a784e901621d0c392878b04a20f74928c34b1e55491e0ed924684af0b3412b41f383b607ca927c1db009e18840fb524d906a492e4238776a493184c01b81f0a48f187c0fa524583ae015c1598202a47f1d44076c85f0ecd03ae075801701d939ce7798f3d06c23b3a295ce73247e14ac29b852115dd39ce739852b15c2149456d4e739ce639e42938e809ce714fc2998e72a487490c8e1842f2375490e21984372399490679e84371e6548fe2a285390a5a3a4a295cae515d214ac56c523d80aa189c101523b98d2192c69647359662333c0918cdc8cdb19b45e18c390c9230da399c85110a61ccc39a87dd0ec6129c91cc58902c148de42187dca46b3c14790829f1e2919b63368bcb0c8e2f22336c64b0c9a314a335c66d0bf619aa77ac22504323bd2919c5bd0bc91a662a68516897b0b8c34c44ad897a12b42cd44d58dde166a267c4d50b1e133a918c4590af6187423f522f853a031c58180cb161d48b62e1818a8cab216c3fe46538caa17ac329522b89ae13aa914c5bb244f15442f05225890e152c28b5223890e146a910c5570bc1487e77e8f1b04523c8a90ec16324371d9c42f875aa4330f2c2e2818aa42f1dbc4108866831b1bb43034183831a164c0c147f78f9e21643fb52158ce219ea909c6250cea1a2a908c6170cc5483e1cf83f7241b0cec1b9520b826e048c0b052099322263c30352078d561a948f15205a40e481470083a31b8d481e5c78b71073e2d9a902c3b1074e36b2901c13d034948067ac8f570d4e3c828ffc1d705720f6c12651fd82220d228fdc1d303d9) (ReplayFast.packedGroup 6 0x79a18ec33f1e4236c4779821905423cac0158f4706de0d1414e81d324821dcc42b877d0f4207fc004833c83cf0d1419f8f2100563d1c14e82a11e5636c477981d306863b1c0f38f0505de0b847ac8f150cea09343c688590f361ac419141e786de086418e879d108e079c2154343867e3c840158f47053a0a847958db11de6074c1a18f0506de086402b831d24ea07fa1a1c77706863cca3bbc33f1e420a741508f2b1b623bcc1a8822d063a4a449204343868a0cfc790802b1e8e0a746d88ef30e163d641718f15013a4b3c3c688590f361dda002c1f1000a0d0a3bbc33f1e420a746d88ef3063a0c8c10c82310d3e1ac47828f551eb218dc38085ef8c2e19921b3c777108e20d433d434580563d1c1508f2b07b23cf219fc3670689079e2f785eb03a61e043d1820103ce0cfa1b3c5f106ce3d6475d8f5686cf19bc7ab434580563d1c1508f2b1e9e188c1a2836506de0d9c7828f3305ae3d643128f550c2e1c04332832b10710d16311802b1e8e0a741508f2b1b623bcc0e983451eb20b4416b82dd1e2a3c1476383df0c4e015c04e8f5504a6185c362878f108e1e040ff821b258a19927a7cf571d760d147ac4ebb80563d1c14e82a11e5636c477981d305a20b5c16e8f151e0a3b1c75d836f00ae1e3c94382069d77074c1ef826f24f10d16015870b1e8d0bb62bd86de805736c4779802b1e2a4b8c176402b805636c477982cd05be3c8410c8f0485db00ac6d88ef303a60d14423878f251e3c8410c8f0505da0bac8ff434580560a746d88ef303a61e041a282d305b20b6c7828ec71eb2086c10f80570c523ccc7aa8207087e0d9441cc70107a10d16960802b1b623bcc0e98f2104323c1417682eb1eb23b1c39587930f8220e496b402b9b623bcc0e983451e0a0b4c16f82ed05d63c8478a8f591d8e098c33a872b0f1e1e4c42387c10eee20e495f82a11e5636c4779924106b23b3c0e981ed005600ec7a78f57240248c426d867c868b0d1479e442b83a61ddc3c081ed000207fa1a2c3451e2a0a847958db11de60d5413583451e2a36c4779924125ce1dcc763885705e249a47ac434585423cac6d88ef3059a0b9c7908f590c524a8c3be885710621dcc9698f5905423cac6d88ef303a649047ab92010c2619bc33e81ed09b600ec95c42a19b623bcc0e983451e6610ac790822d25664a0c965877310ae1df41508f051d7648d47a3926b1e2a0b949508ec6a4d748d47a38ebb05423c14959928325961dcc42b83451e6636c4779842b1e4208b493492e7255948d675d829d05423c14959928325961dcc42b878b0efa0d147998db11de610ac790822d03a60dac94f820103fe3c542f892b09d770d147998db11de610ac790822d05423aec91a92b318d53aee75d92811d8d3aee1508f0525664a0c1a28f331b623bcc2158f21045a078415392e71e2a097c0508ebb08764a62150d2b325064b2c3b988570f1607846d88ef303a60a847a3838925aa0d34957825f1d8e3c54395926aa5ab0a847a392b325064b2c3b988570f1636c477981d305be0bb417591ff1e294abe032820ea50710ac96a8f2085430d14799842b1e4210c49598db11de608b40e982a1053a4a0c78a82e31eae4804309827b063e4a440f55299a5660d147998db11de610ac790822d25d14a0e150829d068a3ccc2158f2108624acc6d88ef3045a098c96587730eea215c42c878b0f360c7c90082ef1d8e4a6479e42a1868a3ccc6d88ef308563c8411692831e2a0a84218826325664b2c3ba88590f364aba941c3451e6610ac7908431256636c4779822d25064a0476392e101423aec974c27901e24b2c948831ca5c3078412f528183c24a02948d2910ee94a0e2158f2103c20aac94152df86d618a497452cb868a3ccc6d88ef308563c841169240a5531bd4327442b9e7a4b7c21592ea84af028412b528f85b64aa46d88ef303a60a7416c824f013a3b1a935cf590c6e4b2a215c42b068a3ccc6d88ef3043608d4782928f1ea949762e0859a88573d1c21583451e6607846d88ef325c2086c11a925d1e0a3d5478a926d1d8e0adc79e92df07b649aa970d2e125d74acc2158c56a4bb10ac1a28f3303c236c4779821b046a3c147aa863124b949ae66982d724d54976165925ca5670d147998db11de60d7c93d8ecea51f07841c4863105a6084293dc1e124f549a633a92b2a3ff3d64763872b8cea0aec04e824e88571cac782842b00ca0b549758f1504c23cf493483451e6636c4779835b24821dcc42b878b03c2084c1078637071247fa936c2d50c624a52934c3451e6607846d88ef3046a4a3c109442b8e563c149758f151d8e10ac15b82bb1e8e3d6431b92ee88574bac78a809d04c20d147998db11de6074c79e835b085649043b988570f1649b2920cdb11de6074c920442b868a3ccc6d88ef31e7a0d6c3958f0525d63c5413081d3046a3d5431892ef1e8e10ac1ed9268a5cf015c15981d325e6080c2f585f103d64b9c97852f383a61df43bf885710b21dcc3c681eb0bda4bc2920d2bf03d51cae1a28f331b623bcc10d8261068a3ccc6d88ef303a63cf4920835b1eae184c0f5872b0eed1ec607280630b350f0e0e9860f0dea07ac1e1877510b21ec2978c09d0566093a959c2b50c524aca977c1e105a60e2410852eb851a3aec13092eb1ead4bb60358212a5d736c477981d30c26)) (q (ReplayFast.packedGroup 6 0x4d6609a8bd48ae74cfc2b98d1ca6af12242cd5355824633a29a9c14703654d460d1934f8ba2141a9a6c81b2697216c3fe85718ad215c2048c03f01224d2600c8130a68f04dc95d5345a63a129295dc5ab02c64aec1f84573873a2ce41c993451a2a01f467493470db6346c2ea85690b56056c3ae875f10b6213c3fe881d0ae60fc422e845f0a3e13d468b5345873a2ce46748715268a347a958c13525614d1e0919320a68b170449989350cc21b6c9a18d1b0ffa1754091885b0eba206c0ad83f100de147c26984890eed4d0e2d586db1a36315e2b485d518ad4d0601e808aa67f347499ec7111a414cee09187a2a67318b43345337890e166a99ac5311a314cce11590a8896b12d42cd529b875204dc3d145e38aae178a3e8c67d25361f4275dc4832456129475d87e4a5eb4bd437b53318a9a13d2997c13503494cb608b815aa6574ae40b147cb909e1f6a3b7c76f0f9610f2994c07d14f54c9e20f83d4a6371a4498d53258e261c646a453238dd60f2c38353218db6346a98fc64d00f6117c254531d98d21f5a98dc0e324454c662b48572a62b1c4c98a53178c92193469553158e2e352a989c483094d4c466348750a61f147c97185550ab64c3468a8d191a2e1f5c0648483243f135c42f921ea61b4b8c2aa8d1518ba3462985c0c91a314c26383862f0b35335620b8cd4a60f489468c472d8016205c3965305826a057a981c07702c54c0620a9202a5ff060c0c2814507a14bf691b87609007208440147598f9a1d6297dc15b1e174ae43aa4ef99eba3be410f8f0aa43f1fb42834c6990be1fb218bc317062a2a12633c39301263c6c0b2c07700f62cea0adc1650b06056a632c41306e9318e0e292ea98c3156427e4c5fa5721f1a62ec64d0b5a01ec241852d094d316632b86cc98ab1e9c40c4bb7a23608fc90f437583fa0dd258cc55324451e5e4218796872731941c981cd18b9295e195844890730294081439398ba31649478bb718ca20e463485e50b3a16ec2d985bf0bce317c6318b190ad204d41c9844b073a1b8c630439398b2317420c8c5508362edc632883918d21c3c52b8c67018e179497185bf0bce317c0498b190aaa01e40758ebe87230e442cc8392a5cb04d43d14c65a5ca319297cc12b028a16e40c352f78a2203aa97ac65510954bce0c792ef86e60f843d487b790b61eda976c56908be15c23d3c85f0f4d4bae2df85e498b3317441c8c6918b21b949728c65039a179c2f2859d0b7616cc2df8c5f18c62c642b48137075a318641c8c690e1e295c63380790aaa058c630875b25d3120c403c85f100e1632972c8390e2231a2971c55d25c316ec2f052d786aa413a96ac8650fe7210c3f952d380f2058a968c6e5074a483262ec83918d21c4c62e52cf82460572965c6310ccd4b162ad85e0a58301e40ae50a188be428295fc5a70a8617723b8c7cd0ee14af63b583730f57213c3d552bb903a4ae6427875ea56b1ba430352b3826e101c9585299831e177440c885f026a102c94c52a1a5421d9a958c5ab031e4abe93181a4a4f3045c0af5263a436057a245c1351e9d02560a5848b0b35024e049800d01293d6631f839d0e0d316e03c84a498af048c2ba490f8676468241ccc5b0db6318c62b9279121e48cc41c490f98b6243c5db818f081e1b6c6318c5724f23d642b48c5d248231942cf891116320f34228926310b61ff42ba92ad822e0662931c76914ae069c063871524c6319a488c59f0ad204d409181a50f1a15d2487c6db18c6316c62b92791eb215a44878911246606640cd8c65022e167c2ba87fd10b61ea438c8c5d251e316419d86e708124a7c58c813725470e8c1b9529f8b8a0f340a081b30316027c02d91fea4f349e45db81bf038220e462e5279881e4a7c63285d50e3231740e48b1914ae04d40919279073a1e8a950c85f10314a7e0e6928318ba4a0458c52998ece0692947c41b029a06d23c0c5c50f014a061d892808f4716942b487a28f5f1f343d747cb90421f2a941c1cb24654a062b485a5026a048c0af875b0eba217c42d87670ffa06942e58574a4f317542cf8569024615d43fe885b0eba057c0ae83a300f21c5462c8c5f18ce49ae37592698b82198438347bb8f761ff2920c5bd2401217642f885ca46b04ac0cc523182c60d740ae5201839a17928ffc129024a00a27acc5d5246631927abc48709a53d3e1fc818f03490d8e19d83629dc712a4767c7fd1d77216c3ec47ff909e1ffa41cc71918c91eee42d88608f4715d40af87a18ffa216c3ae478d8ffa216c3b4478b8282061a3c0c145030d1df606481088eef1b6430345f590421dba216c06f021110ae3b3885f0f850fc62d585dc83db00ec0f643ef8b6a15f21a2c46d0af90cfe1df85b102c50c76041877d10ae1ce2126c63b0c72166a0f3c1dd0c764af2015c1dd00560e1c2cd863b25d900ae0ee821107a21ba495d40059b623bcc19f8f2125a60cfc79081e708561ddc0158f471e7a10b418e8f05068a0a741508f2b1b623bcc0e987811d9e0fbc00283f10f76215c3c5824d1e2a0b8476380f11dc500160e985ed0bea00121f7c33f1e4210ac0158f471e7a10b41a283ef0f451e0621587771b623bcc0e992e48eef10ac0158f47067e3c8479e842d068a4b423b1c8210ec510ae1508f2b1b623bcc1aa8f3c868710d495a41e7867e3c840158f47086a) (q (ReplayFast.packedGroup 6 0x13f29d6c933126a49a49d5c6d925694c2e2cc818aa5ff19fc36548578282062a426cd1b0baa167c1c9930b109a215c08b8ce925fe147c98f53a9a632195440d85dca697162428352ff822e346c2ea859f269634841db85750caa212c97f863f24dd4d2e33092ffa56e133a42bcd1b0b3e1754985884d1a2e15cc2e1818502822f549a58a78909b0e4c68d8573126624d42ac92ff022e33a4426863f0cc234841db85750caa212c937484d899e21342378857016e47fa97fc5590b8606142cb84d30cc24bfa985c5731a3606f45ea8a792616345c9a5c53d0b3e17542ee881918d203b49a585531a32135c06485070b12068c0c78d04a69714f42cf85d50bba20646348859103615cc2e184cd08ba4d2a632c0c918c94c2e53c8d1b0ab24c2c99e533588ba15c2985c5730b8617542cf86612752134c2ee848726692166243930b10b14ea633084cf08ba4d329d3c407031e480a9d2c0b709f11a660a18698a74717440d153a1890e158a771c45f0bb23b8c98c539f881e4cba9cec137074605829cdc04908f516de05285b6a6eb4dd44325399826a03240ae9397a5724dba9cac0df03654e4e04f80bea723154c9b353238aba4c8a9c5c48301924e2c9b752a5a54a15d29c7c14d03654e3631f938b8f96129a9c4c5bb0bc94e1e22e81170af94e162c48162a707016c0465381826a4dfe0649350a6fb1fcc3b6537b89f213d4024847ca6f31e840ad458d8b1a48dc2535307818203249835377902a20a29bac7f30a114dce01f808ca6e312a47678570a6df1dac3f89350a6db1b6c99e536b8b1212929b4c03d017e005c0465367890e145a42cc481090e2162986c4830a0d21669868d18829f053c42c53658b7a17829b1c58f0bc14d8607681a2a6bb4b5428253598fd220022e9c5d310a54d562d985e4a68f051c01453438b2606ca99fc7e110c61c32991c5bb0bd14c8630e847aa4ff49fc3fe531f8bba4c6e40d930f8caa15d2192d1fb25220c92986c4d70a0d4bc630791faa5b7051c08a52c98c3211ea952c7a102b94a662d985e0a52b1bd4254526f8dc61bda936c4d70a09496e2ca8706a4b3013423d52498f424c6291ec61908ed482e9b08d1c9deb121c2654e7387524d1a632c5171a31244601f80430af9217e0a7885b80c2166a42cc1490051215e026925a909f175448843c3846a0f0a399c5af0e6521360069258908f1b9c63248458b564a62421cdb11ce521062d2920a862f0c2c18b41ed8c2a07b241fc60b2549095e14682569077077c96d483383aa4bc2417c2231de92086115923c902f077493747cd83a649220ffc1d503fd0d060ec8340867b076419e420383aa080a103c1d5040d08060ea8200849f075c127424b83ae092a128c1d704a1094e0eb825288cf1154233446988aa11a2235c45508d515de2b4857683d7074c0f541f183a607c22bac5690ae907be0e981ee83d3074c0f447b98f9a1ee22e9c8210ba51cbe410872e8e53211c394473d908e1cf2393c8590e4d1f3e42c87ce8eeb21643ba481590b220ca3f4c8430fd11d5e42187568f13210c3c447e1909e1f82406c84f10991b5e42d86d69017216c40547e590b61f923e0c85f10191ed642f87b48f2b217c3ca44d98f821362409c7c1108120463e0882e8fab1f043ea474f902e1d3a39fc8170e7d1ece41f87b28e47215c391480f90ae20ea3a5c8570e951b5e42286d68ba720542e9480d9022174a405c8130ba51636405858c9013203c2c647e190121632397c80d0b1913663f084d880171cbc00547298e52002a910c627040b0754102437b82260dec1a45219837a47f60a081b49e5717149914ef38aa64c6a3c0c3cb0f011cae0eb872a9a3f077c9644cd583ba4a52633c61f0dbd12f631b84bc83f3076c0fc447788b211da23ec45908f908560ee8214842f077410b421383ba084a108c1dd0421083e0ee820e88f3116423c447b88b211ea249c45b0925097e0ef825e84b3077c12c425d83be097212dc1df04b52ce66d88ef28ffb0a84795434b83c20d2a3f6c1e123f91f760a292188bc716ec2f147db837e4a3a3b3c1dd24d907de14581f68ebf16ec9104699805247fc09f81848ae70e4c59c85730fb634843fe92e31a2a29e434c85e50bce164c28f930d0aaa156c98787d71a32345c5ea885f0906135c0d987ed0182141a34cca7925c6345403e85b1078207043af8bd50eb61d8409a930f10be210c2f087670fba163c2d98c5d1a36346434c8d170a724c7a34cc699018214540d4869119a91ff63ed8d210e1e347a3edcb39072616f42f285e114f2070428f807717aa1f6c97192c50aaa345468b8d190b5e120c26b80c90a0e1fb442f87d70ea21d6c253810904761d7a3edcb3907264d741c985bd14f2347c18c8b3900ee0cdc2f085e503822f5409a87db012634543258f230e02319a3edc51f2442154468b8d1909ae0324084875110be1d9c3f681a90e1614223afc1c126b2058a2dbc117032d15ce2b9933f16720e4c9ae8d1d26c22ce41c98a7900ee1ff468a85430b6e1bac67d813726424aea2dbc7fd1a2a16ac99092bb07e2162440e884f0fb61d7c253815b0c7e1c1c2db93551a354c862ea93208ffb16ac2e086610e0e1bac67d813702c61d7442d8ce90ffa4d0a9b0c7151a3d4d7e0a6841f0375318622e80a509d2318468b535d876a33a29adc61d0c0d) (ReplayFast.packedGroup 6 0x15542f34803808a04c23d2c8030f494fd62ad85e6a7e7102496853f1839a179a932d2650f3511ce243855309a50fbe239812f07dd4dee971855b26f54fbe33f86cca4d70f2493553eda5424f3a9f5c3c127cb01dc0ad532980ee4ca29e6c5c10cc2132a9e3c00f01194f0e20c8448a77f120c9cc53b3814600a29d8c0e30a394eb6184810899e302240e68cf09ce7155434886d299e34ec40448d21037e33c47398b4315062f7c6a481351a1e46643b592b927ce0e4a739d3e927664cf473980ed10324f3c9f2851f09ea187436f4e738e224eb2678ce73037e34841e486eb19e2351c5a18d4115062f7c9348135278e34a29d1c76b25720572678ce730dd60f240df8cf1168228a45a28b010baa49a459d8b37257e063c207881901da069c0638b3121af106452b4cf19ce61bac1e481bf1a42435c5408bdd1a8604d49348cf11a4e343403c9199031e103c3b4876b0f6e4ae49a5c15d2462058c98dc35307c1435e37583c9037e17549a592692746435c5eb8bcf257e048c98d53a387921bac93485d5026a4e8c9df80ed10324f3c95f93cd19d64f060c7840f109d4efe09a83c90dd649a49e193bf14ae150c03c93c107264aec20783b519cd4e8e2ea93a314e629ec3b4876b01da048c32a92b91032057498c849f279d4d2e5f08d11031e103c4278cf49ce706fc6908e7316862f7c09a8cff1a82348468791990ed64ae467981230746057a739c1bf1ce64d2c58053e98e222d1a9a5cb35082a1b9c09e8b410baa2cdc599818f274e0cec3b4876b0f6e19543d583e106e60d742ba4e73837e39cc9a58bdca7671c446a2534b99fa105437381351a1a33c48cc83a306764af2739ce73267a4d2c09a93e91032207407692b9273e4ecc09183b902bd4fa62ea93cf27ca147c27a845d0ae21fec076871127654f9e1e09302a6971c449a553e5a79e14f49f1c7111a6d4f863888ce2a7b7028412d533d8e222a1a739c1bf1ce64cf45e981370dce10245e7812327b30e8c9eac33b02be0dcc893c7a70eb539ce0df93d927b639cc1fa8427224e17549ea876901da195440c8571279e117428f84f4a7ab04d40d493d527bb0304348854f0a31449e893932f031e33e43d18ce6a24f17543b480ed0caa20642ba93dd279d39ce9ec93db026a17547398a57072601dc952811702461cd40ce8ce5082e07f41d48f2f224e4f7e02f93409ce7111473987010a3e1b529eec53d024633b29edca7514ee29cc20a812307464ac29ecc1350ad22a146808d110dce10548cc876b01da17d43f0881910ce12049e7870d0a3e14c433f85151a794f5e3f68349033a007c00880bea78304d49e053d5826a4cbc0d4818f0192342a24bc4970ded4f4e03d8108a773105c9dc53d18196142a9e7c5d50bb94f3668385431a1d4f2e07693c990324afa9d8c089039a022469093b10e2a2d0c6a08a831a5206fc5ef8135278f01e468791990ed64ae40ae812319e54f1618480c702114f0e09a83f508324f0699781a9031e031c66953bfa332341a9dec45f23a94eee20893b9818e06a2739c39d1ce60e4a9dbc407031e20640769202a7634ec42e087150e1e35229dac40b034d4ece9a58d031a26063c203932ea7633484044871512862d0c6a0893f037e2f7c3878d49276233fc1e486eb0e0e196c32f8606a76333cc3d1c13502460e8c0af87a30eb6172c0769300a75f011c0fd53ada696466468953a3a1ae466453b539f8e2233da9b6c0c9274614229a5c1bf17c539ce03b92bb1ce604d499ec1bf17a1482e0648102a36703240d15199831e4e7a86bc1bf148534866908b410b563502690c5a50b3e2d0a68ec0771ce515ce3ea877a811302242b985bf0bca15cc0e580889a3703640d94d178926166a68ac0c9261934162b8935909e133ee2ec922b26b215c2674d34b03452f5607681a69267187423b408981124db468e4371890e1452044c3710112347468d85d5022e167c2ba8655103624cc2ee4a7989ae1f02499cd150a8629e21b8c0891a3a2f5499e8d1b1a2a24cc68b845f0baa167c2b887fb0f4e0e4c68285730f0233a467d83a106761b641a381f508ee466486b84090dce1c041b8821f236524d6024847892674cf46828573126624d42e2878119d233ec19d83471a4205040d98185022a065c02d809f017600a25eacd1b0112345468e920b17aa345c9a6c45f0baa167c29a934d0bb92f5668a8bd51a35346630e847c97ab17542cf8573037a2f5453c8543257e206440d80ed18d219542b8845d10b2346424180c90a0e142c2e8870b034d4e9606481a6a6ff120c936533581ae0374014530789064dfa42cc54f09e9213695085dc8c43188423f4089a416347468d884d10b2022499e51c78a7a1772630c559274902262b98089010e31840bb93ac98c319842b98f2b19f624d44998ce9032e341419d8c61017e007c04f83491a423e560a081b29a4333ec68284090846420a630c6611e5602dc014813f068e045242cc5730112021c1c98a7900de17542cf81bd02e605ec5ea93ad1a424c1c68b853d0bba206440d882318d219543ac885918c2154c68c80c918cb040c052819c98c3319467483b70ae23e5463091c698cb29e405280bf0206027c632530797aa29e42ac9307266a14c468c8487244a145427c8691016e039299ac5d50b3e177440d88230caa1d6408180a5266a)))) (q (q (ReplayFast.packedGroup 6 0xd6c8d3501f8c0e1c3c50f8015004e007422883c9079a0d240fc8923042a269446a8989002a009c36d8a150262048c80f833b1381407e81390130432407aaa6c9d508be2772aa5c27b04de0a1c8b991531f2620ee050883a9deb154c77a457b8af611f2aa4c62b0c0d551eaa38cdb018e29faaa3c0d1019229c2a1bc0a3286d55160068017017d550e5698e590a72393aaa0c68f0c0d54fe4f0953d8e2227a2a9dce670e2239aaa9cc715158d54de38a8d10aa6b387c3888e22aa6754c46cf870f1b3954c638887151b4152ce02b94b290430754410552f80be022aa96d45f0c9d54ae30d93aeaa530dfca93c6310421549638c8ccaaa47063c99755218c3601040fd551f8e7e1de2a8ec4c7011d546e2078df0aa3318c402f8214aa2f35f43888d80aa2b18dc108551380ca083a6bdcd7b01922a3aa88c66f0cf9358e20184151ac5484e2809212aa1f00fc047550d8c6253d2a85c05f0425542602f820eaa0f017ca82c6310425540e07780a8aa0303bc029807ea9ff105c2098bbca9fb31e43888c7ca9f749f4a6d54f98b4e3932a7bc40307fe0fec60554f3a9e61de2a7ac213003a181aa79c749015153c638c8922a9df1c6464e54ed882a102460a54eb80aa5352a74c6370425539e1b58200a9cb015410254e3a4fa07aaa70c675049d537e35694dd8c4a1942a6dc05705825352a6cc66f0d4619eaa6bcc6f081e2ee2a6ac6290405534e04e9264a9a3027c07354cf8146097aa66c819279f167c9e754cb8406532632894c790221e1aa62c05b01cd530e31b8cd4a98300cc0f454bf8b8a1c1aa14c169285152f601791faa97701ac0328516a97300cc8fd54b789764982932c67505460c84932824ea96b015ca5a529386424a4c05654b58c4e52ce153832124ea080a868c5eb0be219f280ad015205a0d84868501586ae0d5480a54b18392067aa57c05d02d24dcaa56c68d091a1452a55c4c10c32010c23e520b8a4e482a682c5a11a0952a62c085890bba4a840d254a7817a0672a52c6e50c9a1bdaa51cf8f218e0a1c8c154a184b2097c050829aa93f010c30c84c108f55276a4e83a107462cbaa4ecb670752323298bc3a31c2545c6095857c9dfb322c3238c829dcf3bf41188225047a3b9a77ed171046e087c77e5171a2e23baa91dc393262e48ec6a5549ba09a417c10f9084a90b526ca428f8904de3df2a42c2752909526e7cf90f304da457aa4cd49904e20a0c86054999f1a09ac7c15497a1aa0f6c85b5495843e08948635493a92652548b382711f49525613982891f15524e8e8915704ea3e628a4c173011543268a490c904d645ea8c4d189292643ec13f90eaa92709dc13d91d0a31343248c4828522f5524689782b71f854c7e2cf931ea91f042ca46c7591045522e0e181b4a7db167c9f654898a9a1782a43cf6b04d63da263fcaa1061a31faa42c2872175520e02381f2a90333dc19d8d12a8ff101c2028be4a8fb0b4412c5171845642928a2cded1c8a0cec70950c3a28a430c8b8826321b5430e134826f218545168a8914504f642daa3dc3a121a151e6a3c853d0a8e2e7aa3cca3d0a7628d2a3bc1bf033551d63888c088a131424a39c5c90bb951c60df844ca8df1c446d6546d8daa1444366546b8096013c2be45cd8ab21b522dac76d0fe61dac06484830fc2173428343458b6a0d12a34c41326b9519e02280490af94d76344848309ae4d743865465836a051c2c9814b036e065c2be809f009200a2a31c09f01d14cfe2a1933ea8c31944a2fc8110ef55176839907707ba419aa2dc047033d51660088348a8735164a1c835906ae4142a2cd00721020d8482645738ae6119aa2bd14d28ab098c8b65453880e04f4968818f0f5a17d40d547a5837e06620a3c14703690d8e2ba87a506c5514638a8bb4a89f1944041882d8e7e20b2a26c5110ac5512e26b8508a8931c3c5d854478e1e2be2a22d2d1288750ec9d35441826e04d45fb534782964d1aa1fc35520613ede3448fb68b1b120c2c652f58b464bd42ba543d81c606da968c13d25a150ee2fa87ac9a0b176422f8d04a873402c1aa9000a5a3101c9685263827a498c901514f8676453aa1bc2e904b550d69258746a29f1014123914ea867164c2f254318e2235c2a15d42b286650c48a382831f0d50ce131827904ee3e22a18c26b04da3e3aa15d42b218e3de413890b4a85750ac7bb827d217550be131827b04ee457aa16c26b04de460aa15c26704ca3df2a14c10f02a14d260069348a84f012c0f94be797ce105c2068c0a97cf2f9c2078d60a84b104c204841517d1508ea118df7081a35aaa11c4131aea101c5fa54218e1e30daa0fc00f003e04c2a0ec70f1c85506619d9082a5cb1754972449b8b52506224bc569092e1fec4028655100e1cdc425816109361bda957c135255d506e026847ea67f01e495d449989064cfa24bc5690aee12640b0875b0e6e201c42a849689331264250880710921bdaa0cc5a30b622eaaa0bc5d90ae912c626184b10b355056317862d0b35502ea058516a82717542ba436387d60d8aa08c5371dc5503e2cf85a50b422e52a06cbaf0b563ab2a05c2f10a29502630b86dea80f185c30353598bb213bc9ac8574a80b384ca01c70f1c214ffe9ff9401a7fa1c546f753ff9bd61c3c6f653fd8e221c3c6f553fb826e4b429fcc13702bd4c6622f9318a7ef) (ReplayFast.packedGroup 6 0x65427b56558602091c162565383464db42e58c6910320fc2abfc76d01da1fcc40c8508a76b031c9da52e582464b9289fc3b92afd43fe7aa90ff043a44fab28c48d0b35593e90b81aaab3b14ecace530b8b224c2ab26d64d16460edc5ad564d87720f04640564b8e2232aab24d0512c8f09bc836564589f615ee026857aabb3204c3c34b77abb22dda1dec3b3077a0efc58e564383c207741cd5641844653aab1fc61d08fd58f6241852109490dd609e841106e94bf60b092fd262558ee09a921d034558e691f8108abfb57f40d356378bfa00a2b1ac543021558ce0c793a483e318540f8563180ca0392afbc45f2bee4dfe290937eac5f11b48b855698a9a55a428a562d8a9a17a2b15c0bd033558a605e84f897ab2f543e1560388ba580ab13c6910d9958962419614aa371054a8d55f7abee5882b11c4d72c1958862d185d90ae1573e8b895790256573ab0fc6ed26ad585606484d72c29587614795b6ac3724440c45619818e03245a856178aaa4a623f5d2870e8d13be29f80a70fd613bab0ac1a926fa5832b09c527245558460628722ac1f0324083560d8a4e141ab05c53909ae3452b04c5bb090e154426656078a72042a3f5c1070eb21faab02c7510211580e08b9560ac0316cca3395caab9301bcae455ff816a053a277c53f014e19dc27755fda47e041a2c2c4d70192149cac181a30b0a57ee4058768abf3135cab652bd98f20bfc1c95263a6fa512a901c13524c6480c1ab92bcabef1fcc40055f5881e100c70f55f3808e495280ad01521be46541ac9034abe3093410a55ef8bfa180433251438c02116c8a155ed889611441958426abd701ec29c864d1dc557a62ff86030cc9506e2fd941aabcf32241d58da8abcb003405f55e3813e577aaf0c13f0051577e02d80e4abbb2ca403d8a388c43013c31055db88f224d4026819eabb3117c5bd55d7839a1142785cf0b0211575602581f8aba7131c33555d1813e0392ae7c04903395736107821100d20932ae5d3212ac157262d8813502c113c60ed81df052513b627685c909e1571e20784151be55716a228b6ca2d745cc1ab916aab871a7c3248efca59312e496455c1865a1142adfc5910b260e52adec41904bd56ee2078415156556e602d808aa75f187c14893aeab6356c45b183b7165505261c8839902920d2a1c6c61d009211fa1c5c38d0716166aadbc0a1017d56d63b49522ab67103c20b8d70ab630ee41e08c88ab5f1dac95c93e6ab5b123c28e40e181c200a2ad5c32d0da156a62059522ab4f048ca0b55a5891218f2ad1c32d089156860638301020d567e195844caad7154cab5559d8a46398aacdc1b5036e027ca7a5599934e26a401453a189a24e84267559780be023aacac5190a3a121c2b3559394da01e465b55918a6a2b82632c11702b23192ac7c3eb048e0f8aac6d58d075a0ee46d5558d96ca0e945b7558b92220612ac4c6470c92298aac3c00d001e0392ac2c5bb0aa23d5aac1c4d70192068c9be8506ab030d2c1cd557f8bb24cea093c127025e00a219fc3f9026a548c90d833e90070664401819aaafb433ca06914a9fa73fcc7df826b1fa546be05a819aa2a345448b391af07ba47428a8d57d22be0f648a8557d87be0f6c8d2557b88b6166aabcd32122e11a662c98698aaef0b341658398822b04fc08a406d828601b2abac1e103ba0e5aab9c34b072d55c626984cd0c3211faab7c05b007a023a576c53f0a761494576556d8ad21764405556b8d220dc2475c0db0a3923a647488eb005150cea1981b8aad3163c2f45567829a107c0da550d8b1e145a98cc5d9263153d60a5810f005153b60ee94f4a96b0774a8654a587565292a16c22529694f9e2d893e6a8231684a084ee38b423b8a9f6c5b127d950961ff94ec9ac7105c6b15149807e452298fc5d5263d5036131942ca777126ca064be7827a4eea36bd42517cd13662b586d688af115c26c4841874621022bdc61d0af5522e0a0948aa8530174a145565808207ca0f6c1d303d9095e0ef8256aac703b499753a98b3e17549d455618b6615f2aafc1cb25d555760de81988f1706f43c553ed8dca0eb437b53ad80f24eb2998d1bf1f2613a48dc50b383924baa7aec45926613be67ae8ef9045608dc85951438d2e1472883c5fd0dbd3d767ae9143043a441a417cee727da20bc857822f1e0d556e22c845b0b861342aacc45b0e061bec2cd5557864e4f0aaaac0772575554e0f19485050a5262682c5391a095546a508294a8ab515486953a5881e4e924ffc54f2a9d27b628f93cd2a9e27fc291853513d927fe4ff852913d5553e22c84f4a2e316e48b8553d8e3254f2a3dc45909f54ef629093bca7db3b9c79190cd043a446a9e6c45908b64f329d1c18f21d1407e38a901ea34f171422d86eb028a166a874d3ed0349407e30390e90c0e407c4e0870f143e072446a89890db628542d28123037e2414451813523324e8c03b8922a03f181c80f90e98e2e278280fc6071312407c8748606a33f0ceca3d50e9804e0d2c4e0801503f21c3c50f869f233e10fc8d389a5083225ac34b868321bb4374aa790e906aa4702aa7c351069e43d28d3c9c10676469c4a183eb232a0e8449151a786ca00741938923042a25ac1d081fd223d467e00a81f908960f241e689a50676005401384092342435436d8361026240c286ed0dd233e)) (q (ReplayFast.packedGroup 6 0x63c0d085db03a210a438a840f02ba22e436d807301862eb42cf85d502762e9c9129663090e152cb3080c10cfe33c40d3876d0ee21e5c43496550e1a2d5c373968b28160d145b7413b881e063c064853113f1030e0ae80730342176c0e881a30e2a22e436d840f031e10a409a85ab23321da43b5876d0ee21edc95c879710d204ec9129663090e152cb3080c10cfe33c4b2a870d0dce030c9e08d5d1b565a2ca0583458792112209dc13b0a623a8c9e08de0827746643b592b90ed21edc2d58135081e063c87480c39bce4d2c03b8cc680e7068c38a815d11721b6c207818f09b622fc46d88d7175a2e5c2b4859f0baa150c1a292bf295243a440c881d0b1604ec09c80ed10ba1f043e5870d034e19cc06184570016118403984a4917f103c38a818f026a16ac8cc87690ed61edc95c88bf0a8601e4874934b1bcd22fe74293c11b9d22e60d085db03a205740d184290db6597436c80b7017a02ec678825d13de28642ac866124d64f342e6834716f2110c19588bd117e453c45c4a19881e063c23e885909ea147c50c8345174643a49e7813d10322dac07683c9276a435c5a84a19881e063c5c98b910b3e175406489f9a74a52a4a3949ef881e46643b8886913de156433085cd0d96111433f92690dc21c324f7d19901da20643b687570ed64ae43b487b70b5604d4b2e80bb014a1b6436d840f031e11f442c84f50a3e4f3cad089ef00f231949a58ddc93df27c44f78d830c0e0cacaa08c58868b169c0c78b7b2749057638a81a30e22057447088df176a4d6cb558ba901da14c4b2e8819279e06545d783451732210e2d38b7a82bb06842ed81d103461c5438881350b5646643b5876d01da4ae43cb88191086057475785d5279e4afc28f85311d1a3aac9129663090e5984060867f1a965954a98968b28161124666839d2605057638a871123321dac95c85ab02ba3a341a281171bde4c141da8ccc82bb46643b592b90ed21edc2d58135081e1c540c7807916f6058c0ae8eab2cc2352c6f783eb2635210e0d191990ed219542d581350342176c0e8840f031e1c44b2e80a5032a02dc05e80bb04ba210c4fc85592cee553c22e846f2cea28649ad86071d4a1964064853125fe55fa4fcc9f91a3221624fcc0ed103227e42a18b7b21d23a924fcce871d0614c49e74843868a1b740fd8e0b0a9e52b44ff92090c0e006c4fc808d0a8601e44214e0ba3321db43ab876b257216ac09a8e250a8601e45bd81630206378c1ce83a32d4e435c7054e25a33203b440c87690f6e103c0c78d2d1ba23a0c1f5960f07c650bc13490f298af161c3864b7b8a860324b504b798b821564b4e877683471c4438a81a3170223144618b7f26b61b6c5bc8b7b08db032429893cf103231a49b693990b125a7a0d1c7150342176c0e881350b56068c23686db1c4a38fc71387fb0b56315c6db4e278e2a03b49b693b91c7235cc91296632d16030417881a9089210541e48df49c4b06842ed81d1034604d42d5846d0b82156433093cd0b9a5a7436584f906561ddc05d869d0036022c239446d8e2a1c444e48e470ab25ab49b6846d2cee1fecb478e40834716ac09a87152d665ad40d18e2b2d6238fc03c93cf103a4ae40ae81231b6d068e36c965d017611f442c8e2503464f3c7138c651c6d068e0d18818ad6b1b6cb59c7150e2227247238e2d18ca5ab264dc077193558460619610ad63151c2a18e2aa4b70ed49814db38b1e496a0d1ce25034638dc99f8db2ad5f0f2486b4e258a62150c71241a3826a31a407693070346326ab56c9c726b638eab55d63323322ea2b54c7190e2a2b52b53c0c9018e3652b52c6370d2d5a8e38a8e631cd253362989399299958be735962f1ca55a862419472ad3f1c2c28553998a625a1299fc123263d15f60ce84f30af949fe93f8f3298cb120c29485ab026a01e4064936d267e4e643a88c64a67f16ac09a8079267e03242e5963aa6a314c406485a7257e120c40c947318d24d42b4ec6570dd21c1c22286d4ad370a047be5699804e00540984cb394d201e46594fd98cb61c1a7b2cf6501f63f62b4bca6f00f232e2b4acda10d023652b49c7151ce15a463ad8162a6db14c40768c692d0a1c2c9b6568f88ba59d2b46c3a9108d5a2e91282dd2cc53aae38a8eaaac1f16ac09a85310192583c2ee93618ea2172c9b0566980ee59a2a09c59f282501d603a812102b959a61d4816283470324298881901da04d4b3485cb03455a2630e84f4acd316ac09a88230eb2207495c80772cd25552b43c01d0046116c0728516ad0b31a407680c9269f06a40d38589269d5a0e09a81a88ddf18cc37756818cba5a02b0ec0472c395a0632c8606acff0c3c083567d891a181ab3dc5311c9559e6b3c8acb0a8e3942b3cc5430a822b52b3bc55909e959d62ea8570ace7151c2988e08ac1f14c4b075671861e0c541c9566f80de0622070c117263d036e06d80e085ef082c17b566d8f9e20a29b6c53126d959ae064936d0b12142ab34cc6502b9599e03c8004a76b063c9da566580f6129ab31c54b06e1598605e84f90a96596ab2fc079021151ce3b680ed0fe62064a398506a6b7153c42c94ad26b559562059654acbb13e42ac965bac8a0672b2cc1a7058a1e5c3b64ce98a62175c2ee881901da31a467451c78bae471ab2bc5cb0bb933a626b84f7819233a2236c46d068a) (q (ReplayFast.packedGroup 6 0x154c33494150b721b7a9d1c30515594db6051825aa5ff1f6c032820f05d6486277ed5c31dfa19346e745b78b7204b4ac544eb88be22e42db84eaa5f3063c09e8407035547262a796289ef30654acd4e0ba43206fc3d2814725fd26ee029802d01de020a4d1c60d1042119c3e7877e934305ec045427984f23de22c1c5830b12129a49cc1c70e1e24e46704985884206d249cd3f502ad24de04f808b022a00a23ddc22129cd17369f08cde84af0724aaf86db079a114422583f5128a095c196832b0db224dc49d849524d24db43d2814128ee06cc8cf86e10dd2021ca3189ff1c162164303867f08ba1eec2e689bf134625a449c893e8b9b045c37085cd0e1a218432a9413134226ec4b28939867624e23ddc985130e1c343dd88be927707241e68451065624ec22551b5827a4e8a8cfc1c90f4a05040948794928b1064403493983be07841f582472299095e0e483cd089611442e2955f0db206640cd8129024a49ec0fc8257064e46bc403893b2b9a05040d9818b00b655bca3193370dd21be434b89392b3225148cf877712da270c4a38924a33f249c4b789c5128f0e840fe833b223d25164c6898b0eed24e680f89390e2a261a49cd0dd0d461aa48f191c9069e46d212bc1c9079a114436c8199025207e4225819b04ae49ec08b86db2abe251449c83cd0896114449d82db05b210641e68947233e4be46da8df3193a43740f283a10d46439a97cc3cd25f2324c644833b21ba0fac35191a4a5f30f3497c89871bca36a46028aad203e15a409e86e70dd2336431f862f0cb614746e68ddf0b42151403d858ca5f343741f581e50d4643ca8cfce43199237ac70881e5233d251e38a92f92816251aa34c3eb067607948694947928e2f22a05d40b07d6592484a540b9b56379c9d3878d28254eae0f283eb20a14be66db8df5193e07941d0904e928f301c60881e507d60e8486f494583920f3422886d9033204a40fc927b0896171436d955f127224ec16d82d908320b4c1c98947128a1c542cb8d431a222a145f0851d0baa167c09d8d3c928f33cc6a38d0f19fe437419d83a10d4646724a2c715128a251c67a8d111a021ddc19d9415293524ee403842692731074198493783920f3422584510b8a0cac4038427033605040d9956f031524a60e483c725f11e56a3b9393036517362c885950dd61ba449b86611dea154c269845908ba010c30e860712561b6c23f893b1c1648942e685d50b3e15c433f8691125e030417d87fb125210141c98795058f07f41634937926e24e49d553d38a2a146424780e4a75b0104872c61b03f1431602b82a704053e0e86290e5044a429a13ccf83275a09dc13c8f9ea75b3e0c7c8828329453e0e142828704f63e3a7bccf83275a3de414494a2a75b09fcb4d4f83a19e3e0c13e90f29a2f093468b53a5837e41b29b8c3292a821b329b6c141038648b29aecc6901da13da996c54527594c6e2a1965ea63314f44268be6a60f1b941d58374a5ff200ca3b812f2b354a960e09322a41306a40d385890b16174428692d50e19453e40c8b909d7707040da4e2786fe389a755c4a108cd389e175820e9c4b59e472785451cd933661e694be900f0f340a287dd0f021bac795927b0fb3541c1cb41578dc616c466c8a710bca4b8c2d98cd727ee337429c845f00f2336c2b485d92c7a120c3eb87d9100e195445c8157090601e40d184a5014a1f7c39b932d032d37ee3878ce098cb0724225454b831e0fe40d340739bf627e438881a100e607246328e27031e1b6cb3080890a9638e49e785472cf24894b31840f018219fc0d3876d0ee21e5c43496550e1a35fc37086e71d5605147124e398e2a39a22a5c54f1d4652b42ff801310b211f4ab5854a9c4f26ac38a8ea31c4138961e58e2498cb07246324dfb80e607246fd881901da389c9d38e390b8a20743e589f90db63a8c755814507963cac31f914f2cf23aea8a7c6eb266d3aee38a818f1cd23944207859f0baa4c7ca5481172cde129a755c7151bfd3a8e4ff935a9c73265c6eec1450dd63772713c073039226ac4d689f90e2a4d6c7104e25a44a598c17782f1073137ee03981c913f21c44632c9e713d24d6cb4949f993f201cc63285310a86151c38c81c91c36392c73186611e5637ec9d3877110d2101c373870d0cfe382a6eec3cb2ae9319603981c913f231946ee93cf0e321b6c72f4ddd80e607246328d8313f2206440e80ed0f9637740c781a50b06162438c80ed274e37ec38a8f2b1cc618fc3308ca72cca392a6eec0730392319438c8e1a9b07103c2018e1a98cb01cc0e489f901921b6c63293cf1b06103c5c88843143219fc6ee8e0b0e325a8a705c5590cc21b2a6eec7191c99360e38c8e1c98cb206462cd6850e162dea5d1c6811c412e460d481a70b06595a5bdcc6901da59aa5b5c31527a52d46201951a94331db4abf87f30b02142a4fcc07303921c4450c8b510a6227e25a8c71100e6072438c8e6493f31c440e489f92c6620649e788430e3258ba50cc7191c4527e607696328a9748942a596870eee27be00d802101c9236e0a9807291af16b4a5248bf8b3e59d245cc5a126310d361c482df069a097a24bc5af092d16d629685b48f8314849ae47a38dce51a2339c52d260d11862d0937088af16943d143458b4a4a920d1c5211d75057603c934a8187024c00240738346) (ReplayFast.packedGroup 6 0x36161218d9f087e0d9421386db1ab60d1c19d8c79074246541f58cdf04ae1e945aa934928ee2a6405c807701163c9a57bc0770b4a4874a91424384862d5457b8443087e1c3c6ce832d18f2337c54c908b00ee3b6c81e825b20d609c41358f6d275e413a372c1170f49090e1218bf31ae22bdc21f870f1b3a0cb463c8cdf1ab607941f587a5284e437a121caf7088610fc12186e51b3a0cb463c8cdf0332356c0f28cdf284e437c1f58d708dcb192463c42438486359c3728af7088648d46cb85a30dee21243d392d084872bdc37182430dee168c4948d9684872bdc3878d9d065a337c63c8145088610fc17d88510f1247dc6c2922d00de090a8fbc8510f120cb466f8c7915322bdc17d807b0487090c0f28d5aa1fb08cc11390a896f344cc10d90ee95ef356c1db8c7895eb14e4230c45f08c105fe0e2833c82df05fc0b7859a95bb05dc56e4af3805e539493e91fa95bb00fcadc402bab9a0e140154ad18c260a1ca5c4ac39586440430890fc9587185430991f68b1b120c2d8858d10121bd439b92d2955705040de81b301ae03748ff955c952f0f2437583949503071ca3b819914d301147bc4a4f828a0e5251cc41d2b3d227eb59924115a1111e20e81bf088d1d963b2889f15ea5acc9978ad0913b071c9194765ad662b4444e889f07922aac561926b15021064195844f152e28e45348765012606fc1da8a4f081e3cba54bc6eb028a17141cc8395069649ec1048011011e0622540c89d2d662b4454087db149d2a0654b889f113a2aac56196b315a2102c0c7926b15ba2a0451c81350b5e548c3b4876b0f6e4ae4b5b4a81ad662b440d0893a913f2bdc3888af31586227c52796b315a242cc51c840f2b6a227457b871115e65acc568870f15ea4b8c44f8a4f1586103c859818f15561edc2fb8093150210640e68ede95032b0cb598ad1152e563c540832d18ce554255bc32d2bad227e44e96b30fb62b4244ec89d2d662b4444f90b315e5227e44f871115ed227eb59825715a12276561889d149e2adc203818f147204dc55583a306761b9c1b987ad0bea4c0244ecab7147204dc55583a315860cecb598ad1037e102437383730f5a1d8c44e8af32482480457b85930e1e06d40d98af5083a4fdca518802913b5acc56881bf14722aac44f889d0b561c4438a8af715ea2de43d28e0b0336200c08b9349283e1074022810f273a02fc0d985f7065a518c330946cad675accb55c71315ee48cc38b96ab15e95b062aa9364ad7f01ac10956bd8b7a5aee0e085e4a75757748ff4b7996f22bd49d5871715a15ae60a68ebaab87107cae155dd8286021c91653ab96f22bd4b5c8b7915ea4cbe920871515e52de644f889d27562b0caee8ad1037e07240e68a4f14722bcc2078711031e04d499785ab15ee1da43b58b790f6e4ae455596b78eca4d2aaeed3ab2bba5ace38c8af2a7575acc5408199284e2b0c55593ab14d15ace44e889f2d6e5acc57b937b0e222bcab5bcaf52d6e5ae63878af6ad6f227c44e96b2ad6b059cb4456b3817a067436c965b0c0e13ec27c819b0b8212e423884ab0dd21c1c2cd81752d13043c098537b8ab65a249bd55dd95864b8c56e81c10396577452756b18e5a1e42b55c1c1039607345278ad12d562b0ab56c4830b5e04d43ad873701da31a4997937f0b9e1c2440456aba5c62b74aeeca390b5e04d47a7876b25722aac1d885f702c54aae1ce845092232444ae54cb382460e8c9bc4b93a55620ca3e6c2e10c6233522fbc5f70ecb32cc03e807715b917deaee8b928b7f186423e434189c2127c233433d8b7e17a2124c6a52d5507661ac810d03b21f343b98765067a0d0412485f70e455aae2808548ad471b24258866aa9f7164c1c294faad435a7484683d907be41b2a39ce630e323a9a9fed3fd0e1e51cab4fc1450b86587ab4ec3d907ba41ba128c67104a153ee0f3821500d2166a0f7d4fb03dd1f3613787ccaa23005c007808ea93341dc10c9062a90b1c4458b503d802e003c0454f77a90a526414482731eed1a9e3539510807300e401b803b207900e680b803921d95a6eadc805b2432039ab49c17702f60662264c1810992024ab47c705098619aa97fc03125fe020ab3ac09d0e5603543a78790acdf183c0f7566b8f0e1e4cb32c203000e093a9fcc3a727f1597e09e81a8acaf186433452d38b5e4b4ab2ac5d70a7a0fc2b24c0bd28ed50f620e943cac6f1a44368562f80b6518a275c7e50caa13aab14d0092c1f1fb483f55e78836522aae1c14d01c606eaad0c4db0ada117caed8ee0ab373b5c35f8ee4a6f34de445c53a1a94a4e842b3558b89121342abfc023002a02faa8fc021002602faa8dc61d273552962e085bd0acd528e00c801f01d14ff69fe87170e323ac2a39c7130e2239b29fed6931cdd313e628870f189d4e8e0518296a5ff547c0f652d19ae24b446ad52bda23a333438a8ccaa23b1c443878cc8861752340834303a57a0c0c1858cdea217076cb1b81f88593486497f87db083a4ff4164843f065a4db488e947322161c446d493a31ab551ce38895e6a21744948858273225944763888cf2859310741fa80c10fb6447433f86e30e2236d46d48d5b0e1a21943cb93a3059209141238cf328170a5caf98294a74707f4644511da7fa107497f87db02821c446d48d5b191207f49d1911d0d12377c36686d10c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x489e144827520d9489624a808c9c2b3854912907104ca4252912c27f04d241b270ad06720fa09cc83b4c5f98be10f25b7c3f9031e2dba708d57908f1383e16a9630867b072c19e4dff8fde1da49a74de98db6200a0cbd373011a00f40cb4aab99ae543a4a2c0790a5a040a3cbd3470b3514a69618f2a858f48640de814103660fd4060955f1bfe2aac09481250a5226244c38ddf266a356c55689451b861f6c6d486e70d121c344328797058e32226d6c4830a5a142a4a2c4291556557c2948989130e06f40a081b3024a04a499a92191c061c5c6f584210fba0f2c375805b128914a62948aab024a04a46ff81bd028206cc90c87191c2a36b44bd8dbb266a1c4438a8dc71b8a198479584209b5b486420e87db1c1e2aac095811707ea1c4412b8de91c2236b4373870d1dc6218270ac979083a41aa707cdff1c1e37fc70a45299bfe14a438c8dbf1c2b1c4412b8de28a532aac0928129037a05040d987190e2214a470a897912f64cd46a84e15a432107412b8d5e8a53385429484831556045c0de814103660304344850b0fde3b8e32a94129c2b2aac09587190e22370412b8de89c231a246af4aab8f4a557c5558e111beb37d46e14e119556557c7014aab837a1e0490c8aab0841383e38c8dbe9557383c4bc897b1555383e38c81bd0f02557c90c8989130e38265558e089bff557c90c81bd028206cc071919501b237fc7078989130e47fc7044e0f837a05040d980d9232a1c643888e0f1c22095c4bc897b23fd38464c8898f23fd383e6ff81bd028206cc07192191c131e942104e07825655726ffd55f1bfe381c38c89869c0f37fc0de8141036603648ca955f0e32380c4c491ff0f01380e38c87131bd937fe0de9219083605040d980d9232a557c4bd89791b8647fc3c08df58e22371a0c2c1852ade065a49bc05b007a24da6d5c5b3244d35a60e385e4992b031c0d3c417034d21369da853d109910ae21e842b0915304603c92d3087604224d4c0792c690b164d48e11058a1c646ff4b6f87622aee09192ae935336ac55d8c11058a37fc2018b6f1c1e1c4c4d44b6f858a37fcaaf928116dd2aee0e082c51bfe48cc3898e14950304d41dd8af693531b6c70a42c595760b14608966516de2a043b592b92cca2dbc4d48e11039a4e2470192411c2a0b146088135192926a64d483f5058a3044b328b6f026a37d4213818f23321c440768e15103259547038e091c061b6c6b48e0f2ce643a2704c543279e1b6c7074d69acc60bc49124d01a6364b4c17d92aa992b563496949a9858a3044b328b6f026a10a44d48e15248238442d58d01192a236c225839d2606531a64ac9a91c2a490470882c5182259945b78e072caa325440c4d01858a3044b328b6f0eb632560768a81a33237d24d4d66516de1bc43888e11039a179c2f29389089a16442c98e0300f23254b5180930c9a3b924d3c1cd26a90b1655d89a9134e2a0468081bf089632541628e111c1e17541ce844d036a04ccb328b6f2aaa59cc29e943d1c0e59241984d01837e5194534947695030b14708966516de38247038abb2caa208c3ac853d037e10a44d389a90e2238543d29477014a01145408d01016a4d1c0d980c10206041c03b82fb298e1142540c7a528ee0114704841d1ad237d413082472b6e2a049d24e09883a35a46fa96491a02091c0df9477016e096c8368a8187d636aa162c1bf2cca2dbc4d389a9248238543718df51dc6381cb2485e31a02380ca3b81991502029405d80b715760fd420e94f500f235a40d98301048e030416288652b6a382438642c58bc6380c3ab8797020a0b142968e098cfe55a47044ee3837e4e2455d87a51c063b8c2c996ba9dc7045cb328b6f00f214e49208e150b621b8c0df89a7135206cc0da83f5083a35a43e08e0901b2037c0938e0f08be22e47718801246e129437a8589092d59968598e1104ae1c4470a55b5881a563e344870ca473117c29a88b91002201491b873724721292a63cc95079232b2a36c5c109a55036288869aa72b103420b8bbea703187caea4fd183c207741c84eab8c1a3aaa7e0c21b046a08cc7e08fd12a0e3b02922c6290cea0ad4b324833a516497c92285f110654cbe8ae913505663fc20f1c1e3215a08ac87f41e383c608dc87f5301837a06ca968c203298e193a92ec403026a585290ec0bd2cb90b1e18282c6a40f4cd41728146a3ef0194170820ea32b050c9ca506b803600840744ce197fa117c6014cdf861e22a2040c7d50e82020266dc64b15c5335e0a1885a892712cc0308492979b1a0c3448d3c82af337c5e68b310396055a5e6ccdf02ae07045e6813514e2336c0448ccf0762334c1fc8f4f07ce1dac07692b90f864b4c21e8cd706364b8c6704dfb8b5e4fe266dccdb2482338a66dc157127307343898088867f01e419f4157a5d62cc40ab85e319ae16bc6fd8ce10bca179c53885bd0a3e153403c8ce319b6191c24193130fae03b46349381179a24e438e80889bf74fd40abd06b1bf64bac0ab8b309bf748cc6fd8ce2a0d748cc6714f6d8cce1994375925c8d6f1adc90391dd0d42477a35bd1e123ca1adc8f34d859b0a50bca0691469b0b431c87982692175090e1218d70928b49a4047424398f236146b3841b17e6090c6cf8443128a2d5409a818f07ea2a6403b95230ed21dac36d87b72572356c6cb85a52695) (ReplayFast.packedGroup 6 0x17043308472927b1b9c1ce8847199e334c497c409241920962d58649826e59a2320c641083a0f5438a864928e20cac5424649883a0f3432488b7116a382a324c41d072601dc0df81b70f4a2b7476f464580ee2102320c3d5079210743208931125e382a320c409125a24ac70545cd87aa0f2467f85cd0812343a2e6c3d5079233fc1e68b43026e1b9c679839d2d96343c19d83730f5a1d8cb66815e89b30ceca2143d58726341cb7685cd2436448c6a48cff128224f432286410de63de4687840907aa10745ef813d031e33cc19d93f328a61ea43d587b709b2218c1f2870d0cea209439543d5a2465bb41ea921b1ef20e4c2e68d490c92567c6a34f7987265bb4683912319fe35240ab8f7917be4c1c3d685f51506031c97c8d0e9ef30e4c89196ed1a0e17346a486491a8e250c49f8f792435448eb768d0707260e74b6a87110dce2a1c8918ce306ea4bbc5f1437586ea50ec5f352efadda486c891894b1292341cb6883931ef31e94a3b80452dfa3de2891c7111a0e5bb4b6a921b07aa344c8918409083a051c1a494812105448e38896ed1a26341cb6a86e7073a2f8c09e8415274e1dac3d5948106e5173668383d12dda17344a1894b8e22252a2e6d6ed1292341cb6a96f925de0f541c985cd02ae5bcc0fe91232dfa426a891d52707265bf483245cd87aa0664b7683931a0e4bbcb7c89492dfa5b541e98e0b02f204942e696d3069207f420897012a4e448ab80d5cd22795bf621f96fd07a6491c09581772e025c0ea0486ccae03545441796ff8c2e5522b7ec7a5084d5bee0bc816b0b355be6b7696d0a5df5bb4b6883d50656113420e83f52dda341cb6a839d25de2f8c68994812def1b9c09e9443a8860dca977cd07083a5bb438892ef19e55b4e91d8be292935b4c4a4512383fa1c442099481224510162029122adeb154c1b856f387ea104c226832b02ad5b56b6a8cfeade32cd409e8b00a7d34fa45a156ef80f62bd2b76cd072abe0f4a3cad4770f2a5bae0228198ab931c3c69a53bf8e1e34aa97ec70f1a854bd622f80931ea13b9e22f8f509b57073404443d59a0e36ac04483d503964c926d5cd0703920f4a691c53d1a39341e1c9839d1b56486c1e387db25ea341c0e6923b0e222a0c6948b4300ee16b432686e3026a058c39b88550ded341e6d5871125ea486c1e38dab0726341c59d8b430e1e19349aa8b4516824fd45148b3d02ca2bd62ec8af49a0f4ab490d92470fb60f1c6d583931a0e348cb68923b089a0cacb724d079b564bd490d87db07260e742f392fd0a3e3b9c09a8393073a1b8c24b8d07081e2bdc53d4ee78b623b9a691cdab0b624bd490d87db07260e741bf843f277e179c28f92fd1a463b9e5eb86e30c9a01f4399c7330ded348e09a8393073a1c3c3718ee7092e348c9fa8d2aa5fb179c28f93550b620e4c1ce8d2717ba1c3c326807d026a350c97e93f71a714efe90d84190fb60f1c6d583932dca48ea97ad21b0fb60f1c6d58393277e4e2491d96eb08325bb4b724ee78b621764a0b92f5100a3b9c39b95c8addb1c446d556eb9b56486c3ed93bf271248ecb6883c70726113419587112dcb2d0c5418157026a56bc9dc53bfa4361f6c1e38dab0726073491d871116862a0c09a93e70eb603b48cc8d0ea4771c445ef521b87ae48ec0444bd597aa10f26d5cdab0112486c5a3923baabe4c9290dcdab02a60f5a6d5d23b19c60f1c5a38dab1a9216ac1c9839d150e01dc3ed8be3026a058c90d93b8a47736acb68832b08320f1c5a38393073a2a1c03b96e5085211346a48b47150e16ac09a816300e64ae469b881d2ca936ae1e38b4708520e4c9df8d3f150e01dc91d8cf12c2e36ac18c8d4aa47717949fb85e727125a3c91d80931dc94efe5a38cf707262a1c03b87db17c607349aa85e50bce4e246a2859d0a3e34b409193beadd303245bd96049b574d5494c8dab088a1554049866b24763c8a0b0c7a102c15b9e03b963aadcb1f6c5f156e38fb62f7ab1dc18f2c7514262d58077060a14c406581090ea21d5c634881f0a11243e2ad929887ef0fdc48756e18b4a2dbab6fc6e7027a0ff41f392f386764bcab6ec7131a955b6e9778d48adb35b549f481370b561c44689948117c61b9c2049202adaf1c4468956d58e22340ab69c711127d5b46b688d490e2a352ab68c70f0e22351a785c0791e164b4ab67c5d70bb95b3636d8d20a41f1d6c3d3920f1a1d5b2e09186db1a815b2638c8088a5df33fc5ef94451a1d480e0c7920325dd4f4e9e980ea9aff35fc38c8d9ca59313cc964539b8c324e6ab63c6270452015c15992d0ad8b0b5ca7456c38b360e1caf856b78c4a1944413928b056a2082040c0530062184424f834101ee0202b51c2612a55532611594c8aad300f404f956f05ba55a4b3180bea993189c25080310c22268c410867729915996838966528c95a6e023967384c207cab32c26129063daab23c261249d58d683892272091081602a862704560812ab2c2612ac9563602e8171011555a616c969aa997087c31380572995543e25d94f59c220232a63c70107ad489e13092469ed7489c7b78f6b04e63dcaa32d04920b609cc8285071a0e20a14b235071a0e209ac84a543daabe159a9d2c62725a14d3e0bb83d683eb09840fa530389c603f456c52aba5564124141906ca55709c41369050a44f489c83882712129)) (q (ReplayFast.packedGroup 6 0x34a41d78a8300f60cbc78d91752a1610945558184830719040e481830672343c14e8641028a052c59b850d2da21bac79587d90fb914365ef818f1506031c2068641029624a412b8d411a92168c1c98cf3248e0edc80a81171096218443288670caa1fcc2fa85750aee06ac2e48d3b0b121a24286484b8dc6168c206870d2b6a19fc69d85770caa212c37b864d2dea34a22bbd4170aee34cc22e88588307060c5414b0184ae5b420c1c29d0c8205140a58b01166e2f7c06382571a920e4c67983b7168248b40c18d29024a01ec1a58f26968306640cd927b2bc63f6a59bd5e70c812aae03d8aab0e692cd60a2927b072d2cce0448b0183921902421c0c910864e648a74a7b8dd2195c3834a718832542a49ec93d22ee44a410c90e2927b24f48658221215924f610d822d223124be09b968c925b0e8c26c4847837e113a39acf1b1dfe0864776444f8656107422746418c820224992884716861c5c6a3814b19e65b2c1d887351a4224b49348d291a1e0f9c81a934926e62a0c03c8f2c925b4c9467996cb0dc21bac67f8137241e4fe2423c6412d911cd636d93248c8310a439a8cf10db61cd40df842919e219041b293e9108e5b6c679484786ca211c1d196d8908f1b6c9cf47358c820d940a5844b0e6a211c49e892d0e2a33d41d19537084e0cecb0787a4925b24f4320841d072654dc1d485ab0e2a2f8426c8cf4908f24b40a5864106ca2d0c67983a32d96343c19d96288e6b24b40a584510c820cac1c992470db61cd45a18cf31506055c6a08137075201dc53888468e6b0e4c1b2873516622ccc0fe83a1068e2cdc80a833b2692083c88f4735872624bc66e873514ef175494d492f826e0e4c49780770eca29ccb46812314eb3b8c3d4492f872607f41d48365125d29c68938840925b052c228864106ca5b449f4832b07260ea4496933d27c201dc0fe892e925b0e4c09b832b19e6352454181570b6224b403b968d17be1eb43b186e5273924be76d950920c1190632096d50db610a46788b3519ca052c1c99247068e0ed4422d07f25ae422a320c92f108a1f6c91d8b010e2a2f8c5f086db24d62f3c5ee8bd7148619042a1931e872b0d2c1ca492f908a5b8c67f4845908a2d0c67f892f0db635046878cf3081e04d41c98a83076a2bda4a0d23f265924be6a496d10296435c496d6e50725211649688450e2224bc4a0814b21ae4f8420b8d1327d204d4388818f23321da43b587b7257216ac543839300ee4d2c67b49418852052c36d926b19e22d0469381351a1a46643b5876d25721d5c86b8cdd0eca031c680492fada21b6c38a8d42908b10a42b68cf1108a24bc49ec715168924be0a5844b07ea54dc0c7884f0e2a33d2422c14b085215b4678884527d2435c9f096d72b521da432a92ad28252116935814b0baa435c1c9884516622cdc59d8a2927964ed2422c5d50ada04d499483450e6a048c6738a7319d6150c422492dadaa1b6c67e81a10e2a0b14214814b0ada33c4af6492ba49a07b245bc5d7263122d60188eaa82a3007401381512af5101603c8483019614b408493110a150f56895823122290c5e87e8f008347117c0d141a983fa10120b2c03f0261052e1ea8165011249040a541658296557c0a583d524661c5c0d485bd07260e740e08317258a1b6c0b28bd917ae2c045ee807d179e227e091937882cb0f540a5923303520e742de871726ca147c0e08317258a1b6c2aa83930806059444f8a2914fe29f453d85a1026a01f4b56816282cb0e4cb388165116a2cec6928d27026a5a142d29690916b22d459f80c92d0a1d445b548b5826a3c2c0648d2f1a724de40918cee862f34ac5f08b45150a04d4969875b01da122c68841a9829622d41ea83930e2e06a4919936525c6147c2a88be1039634f418b8a8508062d14064968500ee581245ac14b07aa140e920808883535af41ea414b8296022438c81a9029602241ea839d127e250c5a183cb19e633fc28187c797be5b7c68745cd82ee4adc2684503a4323824239c141037a06cc90c812502524cd42104185828206f40c281b28353052c0d4808907aa33ccb65839d0726343c1f383fb08e610f43e392b902b601dc5414473ace22a0a0d4d6c902970f541ce83cd079217340a581a917a2339459a85ab08e64c143ad80ed233233e2239c1230db633f20d4c14b0b9a0f541e68473145217340a5847303520f5226cc4150dce04dc19d920283530f34214839d148606a408b84d88353105437381370b564acc98292af0eb64ae439b85cb0b9e03b442e881d101206a438683f109020304281867f0a3e146c685464182461b6c5ee44d98db633c40cc447387260e742398137104a1d6c07687a709b21904b468cd28c8311cc09b8393104a1d6c95c881d2caa0e7407687a709b203b45e98d090e2a10549cc8d1103524f7468544d9a74e2f3c373892e88e70f541e483cd073a5bc45808b330dce105426c8b36829717341ea83c9079a0e4c3208473166222dc59a88b5166607f459b833b037e382c3d2843f0fda28a418291132a26083c0a581b288e70f541c98473125604dc4129127127924ae1c983c9125a24ac6688ce5060a06fc70587a5087e491c83b87ed20960d54839447387aa0f2453a85ab0e2a0f541c986e7026e24f43d687ab0ec6218c5388a73150a1e9453b81172b6a4e7453f806f2652) (q (ReplayFast.packedGroup 6 0x24e44128c6b0f4a0e8c93c4939883a0fd43ad875d0f4e195421687a50db6045ca098d58908f1074121884710972d541e68450908f10746b8841b1ace356c3738a9907ea10b43d6876318f201dc42086db1b2d1f663888d5e8f4750c46ba478b8e2235aa341ceef044642a2286c41f2d71140e03c8b0088e7086c8bc442d826e0cec951433988be316a0c1c2dd0665055e0a093008297052c0c185db0672140c389870f011242cc3c5847309fe14342ad87d90bca164caeb879506561b1c216815701d6551c7db450d8306140c19c87130112219c9df450386721c4c0c18dab0a1a060caaf85e70d0617942c984950672052c38980890a064fd49fb8a7f2bae01e43ca832b17b603acaa380931d7d140e19c870f0a1a060caaf85e70d064d5424a8a8525fa34f403c854d0a06024cad046838672060c59f870f0aaa2d12286c3390306176c0a5955f0d0614343d187130dc61c3c0448b452bae073442546838306147c3ec85e68a1b060c19c85db029614343ec884701121b8c3878a852bae1a0c425c44b06560fd43e08156908f1c4c19c47d9867224e40c1450d8672060c37989390a191bce03c85ad026a4e2c37a893e8a1b060c9aa807909060ce42d686f10fb21fc43f987cb10ca129c25286f30c8e143442392fd2dba15a404487e10fb604dc1624847830617942c98ebb07ea211c386450d83064d5424a83390de22f74286845f27ea2f623ecc4830672060c2ed814b0fb21c4c387808917c2575c9fa832b17b2055c344937e8fb3060c2f2859306721bc42ed8ebb0366030428588471096055c20e87d8909713fc5e648478672060c2ed814b0e261a24044884702ad1f6698a80888f470ce40c187d9167a1c4c387878b0ab62d12341c18327ea29f2281d5c90673060c19c81c10672060c63183390d06060c9aa8d45168e140c38b8d4b27124fd45438d2d1a6e01e45808cf68a070ce43418b47030602243d18d4b0f164e246968a870a3e01e419c8683030617942c985db02961f6c75d81b32bae340c1fa841d018251dc17d86e702ae029428147a386721a0c0c192e31a5a2a1c0c185db02960ce4044844f02ae1a0c9fa8d370a721f6c9fb8d030f4634fa341d6bd0305140e34181050e1a21743a8433990960ce4281894b17c1140e19c81830b7a4b149718bd717b24d9436d851f0aaa2f745218bdb0bb2117c2d084d7090615c467d87fb100231a491b960d01de58f219cc1830b7a140c51492c50672022420186db1a6233b4940955f167928a62818a2912971c5c4a54a298fb2060c2de814b168a34d409a875f291217846958d3d0a3e16bc2418a8500f203249c5936f0c7e1c1c37085b50fc2173c8d945038a06060c4a584030fb228a436d96ab250229ca4a0c5cf0fc1140e36d8503030616f49b2920101121c5c555847300f2060c9b285bd2402022438b84731282350c67a8b018762227a4a0c1830b7a4804044840326ca155469c928119dd11ce0c1894108e52aae0c185bd2402022420193650a3e49744a396850b021d6c5558d27250233aa555c1830b7a4804044871725c6350c67a8a838762048c9824941a5c61554692450383062504971850303061c5caaf8b449283060c4a0955f167525064a081830b7a4d94aaf9201167e02242aa87171689250629c960b0fea1d644a0894b867202224a0c0c916d60e4a425c18317c625046a293552532252c6a592e30aaa156c6968a871a7e34dc42589471b55252e0c189411a8a4d5438b8daa929316bc9604941830615b44a08d4b0e2e02248598b4719e21e2c09a85a52712147c69689491a6e15345438d3f00f24e2c34086bf2dd125264a08d4b030615b438b8089216633c49c48d2d168e136c22f95db150e01e40498ee09283060c4a092e31a5a1684aaf8b471a262dbc67b4947890649724a0ca8703060224aaf9201039a2d1c97193f70bce16749fa8d2d1a7e147c69b80790906582c22f9344927f03242968483026a4e5c96948678b764802430c135018e25040d5484baabe2d1a3ecd55f03051f1ea3581f28f17060c94c8cf10bcd15de2d78079271514365f08be30c8e2f5a239c1831a5648a469e442d97c24b8c5eb4375a51a345a19cd24103070ce40c1864104ae5b2219cc1830c82052c99296d11292252c04483390e22072499e853d0a864f8c696819918c24eaa19cc183267a060c38896d106724f8c992808912962524320814b03921144b2e832b246a066405b93e11a8a1b7c08b91ff0c3a504caee88590ff634b469f8c6909061a249e8433989b64c940448183273e5b44320814b0e220ce4228832b27c20e4c21696d50dce0e841ba919f17c510b60c1932501125b440a5833908a20cac9f082fb08961c442eb8641028a106c68996d3031e031c64a884d0eda16743ab842d03150ce69928b32860707240cc42c98a7a43a20c1c64106062c0418181830c82052c16481c92bd90b2668783391a920c0c0c18cff0c82052c0a081c3089e055c3d281b30fda0b241c99513128d0ce618182570c810c0e044818319fe4c943208cf3073e052c49f8943060648643e343038b8a108c239878a8307250c49f86410296060c04493250e2e17146a3818594f61dda0c1c18302ae19040a5841918c9060e14e86410296343c206818301124c9438b85c50dd63cac6a38a7b0cc233cc1c992470606) (ReplayFast.packedGroup 6 0x1984aad489b879a171400a8601003a0514375926b0832023c1098b350311225e28586050c0217f444b889b079a009c1cac1450dd60e5244bc6050c0217f444b889ba03e0b1244bc3cd004e180400e81450dd61064109957290d33f047e547afa03e2792285d55f0a151616011801d2916050420e80e90365142e1d3850b24825af4479450b874e057c28592411192225436d89dd0bb2063c2c2464189ae063c46988752ada1da4b194585826a1612285c18f074e057c3d780c90c82247c92088c913ca04d429991b30eda1fcc3ab875f0a151ebe92088948c8349044ea450b93a2120c03c850b0d620422275c77110d21db43f98681081e315c28543a782be0e9c27586410f5e283444b88c10db6226c46981331e9e1da45148a13119928a60c795f894272844507c71711b928360af83a709d619043d7955f031e1b6c46993a70ed21c5c46e891f2bf2233244bd55f0f5f13ac320871902be1ebc47e84d7031e55b43b4963311451ebe38c84eb0c82063c1fc815f140a228c064947b2a9e029405e851f2bfa0c3c4a144eb8e320e9c0af87170f5e06f48d396bd134a009c1a48141085200542fe9219260210844c482e505b20cec2758a0528f602f44a181fb218513aeb5e81412602469c21492190842228c16c82f1143a149c22c9171142a176426b81412602030450685070fde13ac44b4a0d8906225e4f986610d991ebeb5e88d48c831c6448283a72abe22c21d3c719112e5af447e86050bfa180444b96bd203e28742b485a5074e057c4f9848307f6054c00a801d0f5e2694451808d0a5a01e4506841f000a157ca3d80bd0c820fa479c4a0d9146057c0118601003a25ac34e80e90d12032c76447af87f604dc37388090f5e28321d3c3fb08b2116c2e0866114fa13444d2806f026e0e9c37381630eb61e9c506c42d131127c636d8a1693db48dcb1e49d98aba4f324dcc6db137228244ec8a0293731b6c4dc89eb8db622a43b289d993da43a24dcc15f0046007429880c9108627e407393cf1f6a27c42ac8a16933f148cb67489782be1c6438b899f0916063c3b4876b0eda4ae43ab889711fa16945b78988912f1c5c9b2851f112e22a436d89d9142e27d43af95f91411225e971891f1372276444b84d70db655b4b5949d9826a032460849b993d61b6c26b956d13e1267e48289090db62844971890110f623ec47b850311cd247e2de92c491fb1b6c50a48d180f21e8a44dc6eb1509057e0af89d911361c64507489b933e23440af89d90e26284c91986db113607044dc8a0d11fa0fec540891e9423156caa7499f933e057c38c89d89307073475d947703661074a31415f930628340af89a7141d057e0af87111425267eaaf8a0e9307057c2b6910682bf1b6c506898302be267c51488fd150e051446889b9031e103c4278a10950f1b6c506815f133e1bac5428a0f145223f44c191a711a24f044dc4a858b7a55ea514c15f0fb6267a0afc15f14234904507415f8db6260c0af825711a1057e506859f0bb6048c09b83a302be4ae440e8a11145129fe838946494231c544f68a1094fb1bac0a6957a94e718142fe8601203d290e1e38448945328349e78a0e92db19bc309867b249a52f2185c30b0bb9252ea46931a909704d4372c3b9267519167f38fbd04663b1a2bbc1350aed163616a8cd4831b0d1c1a58149004e063220dc1af05ca577a1d6c4f31c21090e0df824286c719fcaca4243875a0d8c20e8243083612663888d9c88371c3c121c243075a0d8c20e86db2a62367a121c3ad06c610741218d9d1b32167c3888da1083a0d8c20d82c50dce25bc4b68d7307ea1e940cd8117253e35745ab813727b1090e38a870f075a106c20e83f51ace35c41218a991b2e367c373884b1ab6359c21687ad0ec6191463c43ada71212641d68363083a1c3c6c34499883a0eb49208d890b7635a21d6c94b0ad20d8c20d841d09320b1454d86e7248236848598b570bce04dc03c83ad0a3e1b946c7854d0b1a364a372c0790dca058224cc41d08361c3c51486e7129616842b4836307ea48cc8598b590bce04dc521854d2d2a12646ca4a43883a1c3c54e8b5900f204dc6c887a5022e52740b04a29a46635aa4a5d35506c610746cc870f2466366a0b0c5a102c222e21b1c363038e4fdc1b181c7129606cc4aac5932401252e20e94a306c6557c0e39355100524e676a8ed907ba3b72423c09f2bca518a3d1c48308be135cb1e931d0a0d1e2e3c58b1b00f231ca3c5c07700f62d3a1b1c1bf083a0d8c3d183630f16211c16381412602381c20d841d0f4a51dc3f68045024a027c63391070dbe17ec2ff86170052037c34e86cd065a1c446b58c7d28d2338a423c78b02824c0470383630836107412187a508a205dc6338c792a265024417478b86c6106c20e83f50f4a1e2c6b38b55026e367c1d685b10dce045c9ea8d5a8f171e9408b841b083a0fd43c58847026e16ac373871127b2357a423c71116b10d8e4238363083610746b0895512a231bc36d87a51ade045ca3b85d5253e4a6c5a6436384ae106c20e893916962c6c5a487a50db60e8408b941f16a617542cf938106c6097c598832d052924e61fa841d083624e45458a890db61b9c3d28765085a045c53a49398b56107420d893918da353436d87a500ee0ed46b281170baa056c987875c927316ac20e86e7026e)))) (q (q (ReplayFast.packedGroup 6 0x157426681cf011506e61b6818b11de0ff445881b9031649044d643fd916206e41fe818b0e2e469c46289c50db6247c4ec89bd12ee26d44d8850311190ff645881b902be00540138023003a0ff428587172b31142e48f899d13b2266c443848324ba557c46043fd837222c40c5815f027a0ff4285891f13b226d44d896251119142e0c5871713890db645896bd0373062c4e0836d116206e4471801d0046039c42185db0316057c22c845b0a16157c2e0866109a201bc47480c911dd23a647786db0a6226f49e7881910462dec3ac867f02120bec366450b88b21b6c29893cd11de03247ff89b5137a117c4d841b99162062c36d8015004e06e438c89b9135906e60c588e31086009c8d38349132a06e438c89ac8373469c1e6850b0371234e2e084d091a30344344841714324822421c18b1119161638c895886db22c42ed818b0c0a18042fe88d10316223400a8023003a23a44d888d31262097438c89ad06da231404680790b0a06fcb324585831622340af8023003a039c47780c913f23afa1b6c15f031622342988459004600741e6858522e2072407388ef137a032442185d5234e3ebc9a8836d132923a62ac93cc91c7062c2ed86050c0217f4468d01f1389069e06881a6919b1c644f248b183162722320c135019214c450c96528317181430085fd031619044588a2511c6407a458c6410316057c46888cd11d223844588a1f0b561164207919901da20644cf8a0b2a9e59dc456851f108627f2474c4592166287c8b88a1b115a17542cf813a919b19040c58a8b121922c646881cd0c82062c0af8a2925c64fd454289fc90f704d457b464190f6234447b87111162057c47488d5039a269c9fa8641119923a646888f71162062c00a80230c0217f447d88e9039a248c12f869d12860cb40a581fb14fd250e30085fd150d248e0e6832b2bae2406226841907a523ee43d871102be228c06489a5124523de50688e391a2062c4d3910691632344859887b02be22c4388840f2166072422c9171031e008c50a88e3140a234c12e96651285238e06484d70a4e55b46ff48b18e22228a43dca9910f6234485988b090f72a6450888d1031621ec458c711120921ee43d88b108b218042fe88e9039a269c9fa88f7120223ec03c88e30cd2193497a4a9994222a2e46881bf0c0228e4a3b869d1516553cad5957e951723440df8a390046097ca3b87a508b217f454596772afe0cb4aea82949517234401181bf1472097c3d28a290abe234ca138a7f02952a1e33486cc945323444c1c1bf003a260a508c8d1003a28340e68a11130717942c9898294231c3c4844a0d8c0a18042fe901f13d71c4450e49b982621e9248ad1710dbd23464dc88d091d3116400a845b003a16ec2ae89ea91a3062c48a88e90316234497187171449234646888e9031628343898a24941b1c5c47448d191d228345148a1103162344aaf871311c123460c5815f11a21c4c542c483141622b44868521113523462d7818b02be0704b5d85e726aa164c28f81b301821c4c50588ad11a2286a514c18b137227f2509c14d037528360c5891513731c4c4744915aa7a287a474c18b02be116400a86010bfa00744f4891b112a23a44dc89d1011e19a4296864d00f631747aa8f510fbe1cdc48a953f08b2156caa693552ac2071408b88c90782056a4f5c08b099926e60c589152a7a4b8c4f048e991e6062ca9f818b13d2246c44a815f019223a44d2c5b107825b9a48ac9e503161c3c4f448e9aabe2322469c459017a13ea44dc18f026a560a44bc6050c0217f43d74875a11a5a74841450b82be008c300801d0486107406586890d3a03a410b889a874f032429984ea82bb16bc0ae418b804e0d2c285818b002a225c4c488fd0ada04c40c5850b11aa048c2d283a713c221d40af8023003a1e940738905031e103c0648abb1f560d3c7d6489782be21d40c583a7002a009c36d8131112e2324469859f0baa04ec3d288b0912f16ac43a818b004e005436d813102be14c41d3889713ba1e94480818f081e58cc09a80c919d25a1427588191371225e2d585d50276225c4bd87a511cd225e298933e90eb0e9c44a88e910ea21ec121887f112e0caca3848978a16225a43ac875026a103c0c7850b0c0a18042fe88a3203e27aa43ac18b10e923a648a88e910f5245628588a3031621d4206818f0e2a04d44f548e98fb6062c43a840d02be221c37395b510c61eac216888491373f847f483691f8d225e30286010bfa407c454444f82960e56aa98f76842b407c4c6418b84ae08542e2850b074e057c30280230c0217f400e8895072a23cc0a0957b260206f490c80e905b20bc480f89e50d9a171400a801d0dfa1984047818a872b27842988459031e04f420390e922e2277210ac3a7042a469c4cc4215879a009c44b889b03720e54300801d122a085447441b9804600740e18141089e03a40dc48e9910e142c4d2815f002a009c011801d01ce23a420780c90a623f947e29399044e0884b02489b912e0f34285815f002a009c011801d07ea226c4d288870a6228342cc814124d223a4421899a941b225c44d88870a1626941fa815f002a009c011801d141a023c9e68559133a15fc4748585838616122bfc5d709ae14c40c780c91bfe33a42bf880a941b14c41e685c5002a009c011801d0316070c47488431336) (q (ReplayFast.packedGroup 6 0x31ae126950a98231c3c536447788ee0cb45db8c1098c34d54aaf8130976f21145db927b17c52ede5db8845908a31ac8408c6106b64e048264c6b86a20d3c1a990512702402a422d08b20fe21141ab93812011318683f908106ba401a62dc715058931562168c552ca930466458c1119121c3c9198c8c98231c546454be397c6422c828835f20152f8e5f1904f06c240225f1c35b06ba4002532cbe314da14ec5324be38a8e14f465f4bb78696004492a487590ea5a845db83db20d12f768db90eb17ba0d7c93d903a97bb46dc8758351234111de23b9233087e11dc19683272abe4d541e993890bca179c947858f0b22164c5ee4be1a72a535a5efcc7b0e1e31f25eec803033258ac00c811112c215841cd94e90a3911de193832d08ee31ec26cc71518f111de23b84d907922f6e2068413191d136619692bc88ef0cb426c83c9257a13641e483c7087e0c9c1968bdd26aa4e242f380930cd63b7c84d8bdb0cda29c434d940d0a9a3ecc23b9099094231cc0638a6297bb50cc9c485e70cd650345edc093213e3b7c84d86a91653564c59644d989b22ca4631924107a52ca621f84d9028e2ca46f483d296530cb45ed44d989b20cb4594924117b92ca65e48715178d13661ce8327065a2f741e6924109b22ca438a8c9318f22cac5358c9d17ce1b9c3b587ab085913661628b2d1916332464f85ab09b12f761e9955f25792f6e1e692bc968f53fc5a38c6c96531c549198c88964f2c9c22f8b288f731ee440242758a2a145c33f80c12c9e1c32056c287015909b61368bdb217a09d47bf4bdb850e09bc7c5426d9f4a43ec136916697b316bc3e592b9270a12925ebc0a301d1134e36286c709a52f4e288856097a3183c11b91fa979f19d415a824e979b0ebc5ea41b180c606c224dd3bb0936167c2d28bb2972351fc5c88bf6976f5a848404b91880e102c6a645b58b6a46ca5a6cb4d1e012dee1af90d496df00440474861881621825b5c0570c4e0a9c9684b4d969a44d25acc607041605220e2c141038a06d25abc2b3057644e2149c2932856052a5a9c2951b0a052a5a7c27902952d3611b90a896970b849b64b47882a2ee25a2c17b01252d0e0788b41855e0c8259bc2a916811c8e1128b368be7015c0ea928b0e4617cc86247bb854a1eea5a0c22106d218a41004b3f8546538259ec04113412ceeb368650966f189c8624b358c1e087c3138650966712540494b31800e02a258dc2a92c8105960bb8164934712844d14af7852a052a3fbc77b10224aa22a4c4670fee1522124c0f709c20922579c62929b62b46aec868a955714043a7d4db0f0a1d3c06a4a9984ca3e7a138c27115323e1c1398f8e95330a2413a914684e33e448a5827123052a2e312802f046e128c543d46123f52a161dd8c8c94e317ec34b4a298a86151c73c4a1b803a008c0724a198b424bb21c0c3810706166a50aca150a7e14ec56f4a1595b2151c73b4a11893e4c0a506c0a301c925c60d7844305b210924b5c53d12cf207c08349618032007c072495d8c522bca4acc1ed09ca47623fcc675056a53ac938824e84930d0424f92570ff2092245dcfa121ea0a1c8f344af87120d1a249c489095e124c27a487f90fe464435a919290ff1a8c354918e8b0b161450889708b0b25644b5815f117616142a789610bae21fc2a9895d0db6259c22f92bf1036195445f458592b225ac506858494232564388896a941b21fc50688bb12b225ac22c871112e2553c36d93cd12c2259c4ae853d214128360df88fa92b322ec4ac89f9ad82057a4acc9f9117625c4506871312b128360af8555038e23ea4fcc15f27ee22ea4b7c0791ea122ee4fc8a0d12b249040af89f908b6180434b85150aa2257443f8a11117601e400e8015011a008c4cd80e5141a25640e3896f0bfa25c433186471dc928464fc8a0d21662562506c71712dd27e6539896e93b3182c312883f26ee19424dec6c7289916662cc94fa93730aecb3a49a38062268a4dac09f274515ce01d8572936300b4a80441b8146106a4cfc5d71a4524462d98910868318441a0446b8c2a11aa4cec1bd2329266e8a1815e932b010492a4983852254aa4bbcf5d02bd250e4ff815e841b3f4410644ef862613ba498c5272b05248e142954a80eb169403a48fbad0e057a1dec3bd2c9911ae01d846a91ef4b546d648e98c6229c4a8c48e38dd218c4a5f481f8ea21d5c076881f1721231613c829b0295230621a92a69163183c01b946103d115ce30a857303d9221e02f96c49087108412184268a170bbca6144e58c2647ea056c0ad286a2b42056c03309ca03cc056447388e6142c5db823b04723c1a285c4731dfe445411e912a88e711cc2858223044a3cd2285c4731e3608ac8bc4473844208a41138f2287ab0f542398f83044208a486643d58a160f5411682352235142e85390a5047642ba239c219043e11ca238c52315dd0ff6a3c8a3b176214fc5ce436d8c2652f20e7d11d1999070e27c856508e213ea0dcc2e9299d062e1e685c50386215a0afc36d0372062c0af81cf135a0ff44e0871d138a4b8c42141cf8372062c0e787111381073e28581cf06da06e40c5815f1087557c4d8888d0a5a1bcc462450b8316271438781b886db06e40c5836d0e2626b21b6c36d03160ff44c189c087fb1c440dc436d831623ba0e7c5bb08b2005422d801d2646) (ReplayFast.packedGroup 6 0x3f1694592729f8306fc51c4fbd84c202fa65ac07719693ede01e95b8812b170404a4fb584c20cda29bc53715cd2b06560807d14bd2f0e5188b8300f62c8a57fcbc3161601ec57f4faf961a14e45854fab952201f452c4a379456034451b4f93818e1e2a5e1c077178535ee7c98d7b018e03445674f93949230940658bea996b01e465a4f9180fa2b7a7c6ca3b00f62e526b2cc431aca31327c5c1230b4a505a7c4c4190792112a6a1cd4308a13e1e5868b1108be2c2a7c1c3fb148d13de26b84f69ef33de461583fb18393de6201840f1c413dde7ae8c1907f6308a7aec403081e3862783c18f2bf51fbe03c85af0f964ae478344f790161da43f784f684cf098412e82669b2342546c890509eab3e4c86f8287237d3cd6879835123493c9e6de845f1b750c261848305199135163408d449e473c2c530807d15953c2e03c807719452e8e5d18e1a9e0f4dac4a44eff81820412776d097056a41b2771c67f0a393b8678e80ef1fad0906326807b048126c64d887789ceb39d43b64ed580f201ec59049d98d422762249c48709250eb602483ac909b175c4264d1188523442695c6eb1a5509260188248815b02640564e978d563a5a6cac45b1b292f460178bd0868300c41a04e2780ca389a764c04925913b1e20392f28f2b06fc3ca4ebf892a568275dc22b2d6d17360bc85cc9d57167c91c4e9b8b4a2aea0ecc03703b1226e293889a9d33183ca654e978576484a0f1c06f03c53a3e0ef920695030fe454045778a5a15da73cc3b3077e2c1273bc50105822bca73ac7f31be9311e38b8bb497eb5a9c5fa80cb188d395e6fa9311128938e61d8815a9a8f1a246a34e2f8dda5942287c50f0b3537d626b8df49c134b4c7454d958bfa3652593c45b164d381603b8eda9bff150cb334df58a424c326f4c71711b1375638b89c29b5b01dc1dd81629b57145c0af46d38cae1b4a6cdc70b08791e8e2d085210f45366660483b1162d365e21d91b69ad31554b1b43999ad20e626caca992762057a6c8c2871edd36163308ef49aeb4774877821f226535ce17d93ee9adf1984527c5c11de91a1e20083fb1ae117e634286870bf114a63758a4e84173cac1e581450dd60e6410584b10a5133866708bfe9ad7153428a4d698b360934b5f4d678906148490f44a98c9612a26b2c45f1871358612d800f03f5020679691bf237246ec0408fe29abb52845a94d1b894633e206fcd1b01be00a26a6c52d1cbd352e97d81029a9354ec38987191d59351e0658dac9a8b1494a254d4388960c9c213436381820d8a6a0d60b26fa58ca69fc6e7085934f62b085e09a771b8c3e0c4170f8134e63ab810a9a6f0ed49f24d35ab2a158a699c649224e24ba698c18f081e09d266cc5450b5e01e40648cd90aed23deada8689019623da66cc6a90a8a120c6d687f10fea1f2c3ac84a70d7e042254bc62b0e0d23a60a283c70fba1bac3c08cd924f623a454b4d2f801e097a65dc327197534b61e390d699bb052c66e8d29848e58d265dc3c9278530f638a87111d5d2e6e196844c964f14740af4a038e3238e2500c4f30535062e6948cbb187a06fc65d8c3d1a5e2e6c0ab8141164e3a5c5018a010f4a1e548d791ff00b6062c6964d2f997630f43ed8e050f4a045c6ea81371c5e10243738b271d2e16ac9ec4cbb99762c9c74b871104ae3a6a65dcb271d2e38bc0c7840f173646643b592b90ed21edc09a85ab0eca32ec03b934b1ba934b63888e9a9a4f07042f34b27964e395c6938d2e8de714b43794d27964e395c0e68d2d1736349c61e8d311d321d949718e7527ee179c747851f0de534c65938e570e1e34be9208e9a9a4f349c69787131cad34be696870f1d32071c3ed8d690b261bc41e98ab70f2934b68598d299a52395a695c145079655da694cb270e323a5a593c7651a5230f45938315197534a63898d27ad7a3a6a593cb270e263a6a593c40326ca147c38b8e9925c6155473a8cbb1d1e01ec06496852c092c965938b249a4b0e1c1c283749a470ed480a4d21808e4392688cd111509345e68b83b1073e2c7a68bcc9107462c8a689c3ff073e40dc8708359232d34461de83b1075e2cba687c7132a49343638c87131b3d342e7018df49a134054683c3bd24092a161de8b67150a371a681d64b195d34066448c830a6a321267fc26515ed33f60178cf980aa189ca274cf799ee0d64a2b4cf7a056098c81245ed84d609dc1b090228b23163c2c8863c8bd717ac2f6868a99eb116c28a815e99e7052c132cd8519e633d4132827f218133d68678273216933ce6c2942f050a55f2678c267029533beae38c0f0812306a50cc5d9143133b6007925499d3077c54c825e96ef2ddc5ba4bf38da218ac36a4a998d22057caa0428199d256cc2068bf284fb0a0413e9028850345ac13ec27d06ba0d4c8b6427da0560d3c8134271a95a181a133c271050209f41338a9884fb0a048af827d1f190a0613f828104d23e22675c6ed2b0123a64748396830b17140c24a97828a1e0493d8a9699d356cc60d4ce7a66a06da4a7cfd1129d1f1e2dc87c699cb14dc22f84ec99c751bc6d44cdda6da06ca669cac90e222b12668c6eb0731333e38a8db6992b50543344c8f8142097263ec6570eed2dee63e8b7b206131f61a88353203131be22f853527510e4e23b8392978701e45e14c6d897215ea4d8c73f1361))) (q (ReplayFast.packedGroup 6 0x139401b8ecb22ea12ec49a8567122206549aa51898c4a18a489a516d96a62314130914f017245b47a08ff323c6017c157860f105646fc045917782f64252415c6250dea10ec94e882b063d45b605c82610c260d9c0f684e5006e45d4765805f2a1d3b2e76581951db9453e764914f22da45dc7f991d922f3536c93e81eca2ef3b24309836703da13948bac039032a423a8b6cf0122623f0c26381ed055e1dd43cd831f087644945a29062a29f3b248268f3b1d8a07b415787750f36230418f8f3908760b7ca948f2c9c232d4c708955105ca451e38591d09c232d4c462832501720984861866f0c2642d4aa8829d05ca3fbc22e8e11223b0d9c27280010e4a53527f7c6131fdd4456a2f81ec9c2344c478084bb1c224e0a866c05b218350f404650b585c255427f7cfef06ce07b427291cb0002230493a94d486cf19bc1b34fefa26242d48974cf986ce07b23bcc0bd02950c9646283250d4f02f4860460984c2451a23dc6130d4d0c96192914686db125423d43258c1209848a790c3219a3fbc8f391e123ca43d4309836d0202128c01787790ef61dd41928cf90e7e20443cd8435087644e404186510642474c8e080510c460a741bf82169fdf09847f790f321e243bc25189d89fdf430c1308fef23be478c251860f17a2517ca6f511385c258c2866c60904c2453c86186cd16a6447453680f5219a479c7fa90f506da444c3ba91d30f364452866d0c316360aa4866877f251631ec3ba879905ca23048e78bd121d5453e8639183230a21fc4b6511d84c2182436688c5223a43348f28ff521ea2f4402980f5005e1de484b873f0106125425080b9032a159c8ed95cb1269433686190cd21e63fcc8f18b4125222f42866d0c3219a43c47dd8b410f36452e40a883ea19b430c1b687750f362d04866511d96a6447489c912b85c2533a88ed0c304c21824462911d1fde478c3078bd10ef62044a6f84950942546c8ec511d918a18243668b53014242a4170806501ca41448618b53222607040df90eb055a35fa7f7c26112d91a96b5e8afc8c132d4c46280a10c123fbc8a5814b223a45fc8c191850d4a19bc73b912b1fad447646286091fde452c0a580552186446c58d87850e7e453c13d866f21de39dc88e8fbaa29f477c8798101005e020c24a849f2736476288ec14b118a2d4c88e93daa2972314130914f22fe431c8c1914b2309453e02a90c3229e479c8f090f5020200bc1b687790fa61cfc1a0808323b612549cd514f96360aa43bf928b0eea1e64190810121de0db48ef4fef918a18245a98fef218e460c8a7916b84c2323a8a7d18522fe452e352896c9fdf3fbc8a3d0c111893fbe86188c50c121b448a38a6d020203d47f7514796a6451c3e69138a28f23143048b5304c2430c8a390a912da44da8a3ccf503be450e3189406a257447412d511ba3ce09ec87a46098c12446c860511d85ca1c2c8c44ad18c522b44a75511b80aa3b245a982612236431c8c2802f12b21dcc94594db29aa3f5c15f911322f5446e130912b0d760984895911d22863fd487a82a7223600bc9488958a2872c6c3bf928b0eea1e641b68b411f7544ae8f390f3163600bc93e8958a23b098488e90ed21ea184433787251635448e40a867aa23b09845a9802f12b21dcc3ba928b0f362c6c88a911323a5445621a82a5063d18268608609222a0984891911d218d448e861826114da03d48668fbaa22b2d4c3e69115222e1aec89b511f832a3eb288ed183230a1a8c4b650c38d761ac48f346098c1243066478b528c131a7c13091150c12445c854913722723f0c1b6929116811826130869f1d922d4c304829d05be430486390f321da43d4875866f0c2210d492850c1853a00bc86089590eea1e6c861911b81ea0c8288cc1ed23b1430e8c1896d230943067f68fd71fea3fac85ac1ed25222302304c609218e43d47dd80f5055e2962304c2610d3e00bc860952921861824a5e90cd0ef61dd4398879b216a433a861d527070e18c4109806900d6430c3808668a187130c2cd50c19d92430430a81ed0ef61cc486690c3219d44561308b530f9a445c854913722720db43ba879b118244bc889c2e52aa1433e8c192cd2309430e07a90c2a19b3fd44b68ff2a18300bc8ec91b922fa3fb4309843b2181430e0f687750f3618540178b41064a10ec8e050c181ea0c9285acb4101ea474c21a8324a15f2d4c17094a0a14f00f4ac650a585ba4286363940ca133130427e5071899241c21c9c335088a0e4a845c2d121011fae01680ef0fd52cee59d88b4a1070b5402d94632cc655ba840c28d27b541fe31882cb2a1541c6263900b2ba6024c37e8cd6a0db209c414928b0f9e080c00084668fd7536c3f580aaa0c3187c54c504f80b6023a826c05f201540d601794f317a140c63078627166a209c414928b0eea080c00091faa0570e1c2cd50298ef6204480450278d92131c2b35023ab1a023c25984c52d85402e01e951c8ae713842b945418a8228a629e8a2888e311c4574429f853e189c32888112cd52d0607a8b40a0131a84a6e482d937620b432850078dfa12b2800c21f1fff20cc3b981ec8a83150429d959095b3024c0bd8177033d1506574854115b139e604c95029b3339e46cc4fe98c324e6c92c819c9fc712542af4fe18b4a2a0a7edca191b993f2e01e819c9f8f3964733845f1c9d) (q (ReplayFast.packedGroup 6 0x8d48b943238ef22312124c2211e3a08845a990c7054a087488b8237230208cc8b991850ca61c2c8bd42218c1223140a580bd21860a944628249064643cc19290a9292a088487890df293e43b43328fbb107a1b4446090ee8ccb00f402d9192864b092419190f5118a00f486182a516a6017c20d86cd21e208ec86f857321de0c943328fba8647430c1528b53118a08c410c83230d063f0c89a9137293e44c441e86d12266230607c84e115d120f680584c700c2024caaf882b8a3a157a341cb53118a0a948618323045a08c401e805f08361b348f28ff1237a15cc8ee86658a0203e4047922315dd15ce02f803d2045106e02f88c516a6077c82695190c6233d4368950b05be00f4045955f14861ddc9fe4323843208b4118803d0142016c0458323224a05eca4c43238f9a47dc88991bd06fe4862124c2a5049243d41178f4284930a94184841b0c622d4c3e688c506461b4434190f321de3bbc7dd82390492437c87685990c324e6c80386648837106c777823d21e1106e118822f1e7d0c8e1528309218623145a9841b0ae643cc7778fbb0cde08f411c80f5055e43c486f8ec90ca643b48758611064515ce152830916a608c4117822d0ae63cfa191c4350646448c3cd4683845e08b42b9cf2d0ae6194e16f95288ae71c2c79c441b854a42bc184432581420b8412f43098d0608bc10c8f00854b182415242ab918a00f4adb8b52854b0a941928f1d118a052c15586d122fe02f48c191850d46431c46283092302527c8be84e1197d0c268c191850c2620ac8be8309105240241b3c4952a350c268c191850d46184c40a90ce8557231419282a51e3a00f48c191850d4619bc863830905563f5c1b386cd2302106c02f911705822bcc81884ff09cb12542b0441b8c26543c860917d092a40a40f643679d9241348be9179222d0c2630984db09e619f4495917c85570c941528f1d00b6231401e9183230a1a8c86386132a1e45f40f6877b0e62433a152c609118a1de41928b53118a0a941308e10854b0aac36890c3064a23145a982a521e63bbc01e90f50cde43bc05083091f7603e42808e7715d22bbc85484e12446017ca7a90ec861343bc18488c122da0d32184d0ef05c20d3415690eb08364142152c2ab0da2430c32982a50612478441e8ff486130aac32982a5118a430c184836723be44dc7f9862901f252ca1b3cecb0cde184c54d8cf9293e46241b384e5000200dc2b983210f3a1e64943880f29aa1a2c2808fc299f319bc67c91311cee3fb254dc61306ce07b427291d5006e3fba184c2a5118a1b448618b530612477c7f9883d81f229b2184c1df014233d401e83090c260d9c272803714da15ce07c911f1f6111ee6c78a9b0a4e14e46c992231b0d0c26309805f06ce139401b903f23fe022a152c8c5007a1b448618b5301420c248f391e108f644e42b991db293e479441e849520620a948e9841b212d20f601e90408ae713842b98ae9092a150c9c1955f1d3911ee8f082e1216a444a184c8c5007a2d4c67a86d121860284184847b293e230441e91e3226e40c424a9041a706573c49a48c185520ab4897841b20c520f6309866f293e462402d80a103be0d9c2728001006e3fbc1a682e52082039c27f868b107a203c943879929aa2304897504181c629a4295902120821254818434dabbe0d346c74fefa56e40fa23dc47b23b207b43ba879b118236768e888b18836425223dc47b19f244c48ea82a91fde0b94aef834d9a4e2442184c8c50da233d48618b5301421f348898d27222a0ab418490cd0c2a07b467c877b23be478c408849d29bd0c264628b530142444c69382e1007a077c02d8029069a367418491cc869b23145a980a12226077c01e87cd00b600a488d862511620d3495b92da916300f490c8a69236e023481d849506be22c288dd1cf0836424a88ac2e118f54336170830923a933e6309866f19f1194e15590c3064a3cf47a08f430ca63b1415780f90a020c843ce879924961d2c272800100060352329c32521860aac7a08f430ca63c0436888c516a6028488982e11e7a42d669383089b3b0b8403281df069a0dfc96d8217024e506a488ca9b0a7a3672184ca6514da0c2463d482b893a15ca329c6130cde0aa488e42ab8c1223143bc82aa88f711ec41888352516492c0f684e5226200041a1c2a929a90aae861832516a6231441591e721ea446c7a18613007a42d47fa90cd0d9a479415591390e461dfc3ba89108557017ca8791db03da1dec3ba88110f360d0c14e82ab23a6430424a86510ca6188c37a821706fe47021a1c34323a60b7c63d50cd9d92413426391db227207b415387750f360c7c21d9097168a470285ac8c5064a20ac7a18b53007a446c0a590f5218642d489c9175219a125426384bb23ca476c88a8b34a2eb0c944158f4300b623148a5d00b0d9920ae1928b53118a20ac708c14b2b6e00f4777827b1e8120ae8618325118a098405c8e1121e63bbc33791751f760abc8c890f10c1620ac86f91952152536c8a5877ea32b017c8c9c08b02f641428c8c2af209a131c8548af309fe157c8c7d55f012545d67088b532aa245b6172914f8e1643aa708c26121860c944628b531c22453c366916d1d9645d47f9913723c6536c74c877f212a12543ba81952a3600e44ac51758c260d9c4884ecb85520abc7e1491183da) (ReplayFast.packedGroup 6 0xa1e7f98f63050e3eea8bad0eb23a245ce1438f98822b045489b516da1e209bc8ae5159a3c643cc74c9136a18f431c10f822b1ddd3aee8f391e321e6457c7a091370c1e3aea89ac4452cc906de3ed81bf041e06dc5ab8242a2633fd4863822904563cb2891cff3223f3eec1378fcca237183c11b952d17a1445e787872b1d8944567878f4305763b12863d0f11e7e087489a4eed9dda418a15fd0c7057e44e41589160a18f455c8e982b5225d4026ab785532c5d3fd689a90a9046a449215fc2bf05724432337c66f0cf620fc30990f09f371474469855e8c7b4ad431e8489091a157a6c6cfa105823d8a227c299089d362e8ef90ef050e3e6a6aec4432cc92d5e5ab9139221a0aec7e14b579aba2d5c15a8ff49abb45841608fcc9527362c54985311b192d4e8768a5784de45622add15b04de43ba101d54528c6027c07285150b2e1e5208ad0a904de4432004c11500121f3c2ad82030ebe596c05e8a569183509c0cc42039182460470891830d6a2d4c8638d5d05d20b8c101829d1fae445c24a8e989183557c88a862b0c2e552434a802724524844b5e92410db61c044609699069609f438b897a8ab71f3c0048115222a402436a855b222a40248c092e30d3e3844101c2031ab9402636186172a92349c8044203853a557c8c1860b16a6231486382e305d240a449a91171fae45f4a4a862700ae3a6401d820309421dfc78e877526d209848fd4fe38b8a166a3d7c7af0c0d1f3e08a80090f9e38447f150cd80ae4e927f1c6f1230644545a990c70c26357414e82e305ce0ba488b8fd700ae43347f191810c561b643bb870108921eba7f1c6b51fc543366ae91150d1e1a440af87769fc752549d247cf801204543e78e1116a635741719117218e4af410f906123013b867708f8e8e53043439447cf822a446c0048fe31c221a440af829d0d3e44545a988c5218e0b9c17182e9089a445c7eb81c900ae43348c086d5043e189c74c8203092a1dfc2af80930f9e136c2798f1d116a45f2866d0c70d8645fc8668f1d01ee087415250cdad02024a7f1c69f0012445408a911b053a1a3c3488da10c2e384486681b923021b5446290c705c63f5c64791171d3202f47f14d2fa4aa34bca05511d82fa05b42cd511583b6077c5a95091a12a423c2709090a19b2d4c820d40b248d3f760ef877695e73f74579400980120452803d41f04bd23064f889c513ca263446e96e112111ebe80f90068013384400445f38e262792004c00916a623146ae8c8f05ce0b8c05e90410db61ebc920825708921c0486685f3198e33245968c8b14ca4cfa3d7d0410db223145a98c8f0172357417182e7014206e40ef80090f5e43342f98a6d124e32b43038cc3086a1a4c5e48feb019233023d7c62b250a55243808695118248a43d750419aba2d4c17182e70012410422681cd257a17cc830c62b0bdd41069fe9041219a17cc6568ccd8e263332820c62b0d2a48a490840098012597490e8a57991e520c5a9400980121b647088b53118a0284674400980120c2663a88c480131a7c88d829d20622d4c18481df191e06e417382e308522a641308a571736185c30e81c9032a0f4c01c8365001217ce2f98219044a43c22f9d0a9046244d2004c31f0f3a1e64925911d12b2001c00490a90be63eea818c1db20c10c2688d8691053a1a7c33f8b5303be323c17382e31532098430b86dd0daa40c4971955f01260f5c1849040a063157c24a911520620f5cb498308a063340c21a9030a22b0f5488a511da4964a1c4ac81ff2151446e7088d5c9a1b3434a8b51159182340a889d13309c244c2818d0eb239e40c489750cfa34643bc1ac903ea19b1aec35f91e2a1870744b3250c183f6493c2fd88590d39013e92a804f0b822654ac550b585d24bda857d3470365330e9a381ba8c832cbc3208cc2a12f07340cd4fdd820203ec7cd4fb183824e3a7d6cfbb1fba0d647d642ab85563ec2820c8c1194a32a46518caf2bee329a814d35520470654b005009953223ea803c9e50e3228727f7c0412a5d3c06b2a8077291d3b2e250917c9d8f053c1cb4e779d421c4474e47eb81321faa708d5f318e936863038d6baa7a27843898a1e816735ac2c79488815f02bc00180b29b2f039c03192969b2731d46c3c0bd2905337e66f89e499f304f47634cf1a692022a63bc0a3222531be72d8e691ca231bc73642a594de1c445354115822a0a9463ad38103392ee675c8f4109d23cea579ceb901fe36c2521ca431d7203c47624297852e33c254dc58f0a39290e07a80fb1ec524ae2d285d900f2068a460c4351b2d20f6aaf88670125126624c8da08d4f1ddc95a87070b1e18f2341c08f0126171466b467da50e0d0a031c06301cd199657c871115f9182625089d888cf4a84b2a441b8aa6057cb404325a4be4912155c0f51db90a96af9811484932ee452c8c7918ea533463b422188be3cea08ac1150d4e231208ac221064a45fc368824905560984462803d23064614351866f218e184c1528115222e525410d918122e6527c264958d22fa505401d84e10cfa20d492b8467092a4b0a08ac8c5049200f45a980a1064a33d411090c7054a077c02f841b0116023c01491810b8647fc08a813f046a57c41bc9172864b092411082a5118a0c9488b94952302402c02d883c864b088412490c7054a231420d85732302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c67e42bda3ba43bc11b8f3c812b02540bd94be812b022c049809503a10ade0bb94be812f1cc4408864f0c4e444c8684039812e00e2124c2491f860ac47e64249857a0adc886403980720cb4195814b28fa0e54aa294e9065a052ca3e83952a8a1b1c058832b0d8a092436d825706a64d045a64353872a0e2405f8011008a0d4a1c4c01f283e0d4e40187a508862f848cb424982960e5412491232a8a0a9401e808f01164e440e492350d3a17ec36f42a5969a0a9407b82039dde3d040ecc26f1e1d00e636280390336067422782d104be005c8a481b71a0653a45a641b78046003c0ef86d90db63f7495a941f2d6a18d47f141b182d6434c1a9901682d70d441af902e80731b1c0db8329040606dc05a80b906521b14363803903b21b6436d838d07122d3426789150a2606c40b581990c7a1c0c37d816f0b3606b40e8463d8c7a06360f0818c82d749ec31e87030df6166c087816b026118f61c88bdb239a2f7468041b192e210840d881990dd649ec2cd8703072d0e26ab78a4f2c5d07666b58d03169a578c02d95b9037a557491a91ff0bfe1b7a01cc1b701720ca4130908b0d8a1a7c0ec86db071a00e41c489150be22f6c5098be08be33fac89782b322ad0e2684586c5169a0e24997855b043e524488643898db216141c492b50eee18d42f88703214e166a2f8d269030a024a01cc6f108421094795814d0366065401c8639169a2454997855b12b2183c3bd87311022193c2f886270cf644da31cc6eb0116024c2e0885e83b3340c6868b4d265e148c2ad90a7043e44347e182b7225e1084212836506ee055c0d9808b032a01440ec455ba17642a41598fba83b3087c88691372242076481045239a1e3fd2101c6370d3a52ec10941b7a1161b1c0a580b10d8a0cbcabf95452a3e0b6c16e82d70d1e2a648cb87770c3a340c6858b4d03ca00f487990ed011613840ab8f76810300240408097a75e31d2040c00901020cb4195814b04b20e54aa282030d9609240db8097041e084c8bc85fb0c7218ec28e855f1aba465c5f08523070a4b1c36f45238896171c235c1c927bd025e196832b04b20e5412486cb2a3e55fc8c980968493551404f95d1017e01143d24097865a0e5404b86cb2a8a0cac89181b70492465c5f08b4d007a022c0e4819902ee112a124c115065a0e54aa2832b0d3e0fd421f84431246066402292b708d6023c04584950aa645c48ac8249045245b2235d13129f9080e196814b065609641ca951f2a8a55fc30b86c92a0a09c41018097036e02c45498d5d232e0a04291853d152902c62ad91de812f2d5c15f809f12e25bac05f40818012020419480970d9602c40cd819d089e4adc0ef825f299e005c007801f0046452423582130c763e6c681882b0b8e17341eb446b969a340c36c86db0d4e05d409840b18d96020419482610d3e20ec05c80b501621bc436c86db071a18f40ee846b29da180431186e90c763e6c70787970e06171c48a8609129e29a401c89590ef61cc441f911b23ca457415c91ce907f3d047a1883f1e7d253e4b8894e8c1343cc87a90f11dde1824876494f9dba446c8f2896d23c5171e2e390f11dde08fc86f45c78b8e08cc11a8f3e8c7b020419486cb107602e405a80b10c7a40245a69185122b31c438c8c788c7b1b645938b570c7a0e264b4871912ad02c66818d0d016211ac1c4951300ca33547079463029a17ec71786df1a1616e41eb87470b8e437a3a3c3bd1a220ed45c745c7a37a08dc79643899a1a0e2476291e522ba0aec7f8446ba7be5424a85805f011e0514262961e871307746868d6b084210941bf838902ae42bc9ef8195222a342c7d690dd202a0aec11990ba81632d348048b56812f0024040832904c2185c36494b519ea24540cd819d089e077c12f94cf2d0231f400780972a2234346c685c722f602c40ba94c6816300cc681819d24f64adc1c8894f01621d1c92b86df0ada11ac8dc95791a0d253e5dc90fd2661171e2108425029a055c64a85790b8d24563648cf5065220ec05c80b5122a1b6c63e86610df21c042df81e112b641ac4f785150b2e55d421082bf036a253c4a68957032a344a4adc51916ae256a48acd0d16ae0afc4b884210362066495b927b12be0e5c48a94c692bf33d42ca92dd0a2a41aa040c14b0102113c45d8259059a1c2c8ba495b92b6258c4b293bd12bd0206647814b2afe0cbca8f914f0c2e1b24b408c7d0c0e09c49cd93391a0618bc318919105f2467c0408157083e45f46844923a1be248c8df4d099a160d1c6844081822a430c8be815303324474040821b21fa3bba8cfd19f02ae4c9a8cfd0c32b9e1b7a8c8c6312a3e0cbcaa2957f013e0b6407380bf243229a40088199035a342ca638ceb069234228a7d51f065e55fc34f86cb23220b548a786db0eee0e3431d8f9b27be15cc0c2514f865e0b4c8a7814aa32f455c875826f23a146560f28eeea29f340c68581e5229e43d28c8d51f2a8a55fc647814b2322340c8c9c6d90c7b18f43bb5191822a0cbc14e8b4d2ad200f4047808b05f2448c24a84b3098a055c8ac842322da0e04687c229043e437a681cd0f1a0536366c68f84a313509c222819ea30b0afc4b88eeca2fb0654b324ec5a2f608dc7a18ec505863ce28bdd0f51f760b0c87550c78c4e183c327945f29712d368638b4ca2f30f249358db31055) (ReplayFast.packedGroup 6 0x409c2f8865b0cbe1be438086b905b61ebc0a483f70cf20c5e35e831722491af635e821d21fa437a35eceef04363cb21fbc1e1058a278c4e183f713151ae62b18d3505b2038c0a483470cba407c26a867992421c7c48c465d9ef20b148db912f06d246822f8c00927f9135626a86a321e644dc10e8f4089ab44e487a821d1e85025e3e780091076025c26a84f48b2b142c8ef86b523b9142e35c86bd23c513d69fe85c10db60e3426784cb007a16540308db3012a022c0bb819889ab1f3c41d8381012d124e24991e10d46477a1c0c0090f9e4ff432d838105ba4d9c34a438180124ff432d870106e233d4a03838123c2477c8dd86a316f224921c0c38109271abc35c91e6870351cc4528527140d025e24982130172098400493fd2a361b641c08097169a148c049808f03021bec66b409780124ff4378829d012e1a4c3d789190e2e249204bc6950a56188c89991df158647748ad86b5012e19c4b3543818d6e17c4049956f1e56055c1c04493842602e405a80090cd6185c38086f90dfe199c94293090c02180c3179347029e1454031838188460be2109c009066e1f3a004c21300120e042ac84f887030024b2d82138926077400482130ab2553c3e78381065613543c586ca89ab0024109855909260774aa796808927002405e80bb03e6002405e8c8f0f9e002405d80b707020cac109855909ea142c36585592a9e59dc24984bf0cb2197434e801b2722039404587db0282095c26a46598c0618cc2cd805d2bc2022a285c009017a052c08a84f506a6189c1c48213092a1f3c1c0832b016e1a7c42f8b4d0ca2209c94594e506ca002405e814b0f9e0e041958a7f088606fc5a3919689eb00241098559017a052c3e78381065602dc285885f098213d2285c00904261f3c36296630cb2156405e814b0162553c1c0832b280e41ac8918b5701ee21f2109c009017602f40f980090f9e0e043ea80bd107e323c05e80b7029602ecacb832b10be0d4c33c86c70c6e545428580b104261f6c89184a301ee52ec5488adb01a2292a33cc35307120cac26d869f0d96153c27986090a26448c45a84a10fa620dc44c82370cf122666398cb10196298a33cd0f3217619c433c483f80121f3c3ea81dd0d9218c4aa794068fab1f3c1c0832b001202ec05e87d521821f3c3ea908b0d8e1b141c08009017a052c19584f50af61e940cc8443088a465c2918be08fab1f3c00487d5070120ae2218a7e8fab0cac05e814b016e1a7c64793af10561b2c27987d5012655bc0e4819902ee148c41f47d589b62d343ea885e90574ebc05e8c8f0656052c05b86c9105613d4049857b10be0664337846f88860afa1c0c0090f9e0e04363954f08de077431b82d70cb911d60ca8a7e88df002405e80bb03e6002423a87cf07021b1c27a846f211602f40a58115065e1b141a986c70162125434f829d05ba55ac16d8a992246465c0f08e9921a642ec1ef8889136e14c44df478b8c6e19769ad869c88eb002405d80bd03e60e0400480bd0f9e0cbc16b868f05ba422c0a591230f9e422c3638009017a052c058954f0d8a02ec27a8d1908ea1b6c30382a50036023a1c0c00907021564365865d0cb2198444c878b03ba368244cc1df1b411e2e00480bd0f9e0e042ac86cb1306052c08a87cf00120e042ac86cb130602f40a580b1065e198432c865d2a9e598c3038d0309ea13043c5821d21ea22647dd82d90e16465a44cc0f70a02226241fc0bd0296323c41f912300ae045241fc0bd02961a7c647892306a604545ab86f507124e923eac353022a144c1c4862709422cea1c0c009107e1b2c27980bd029602ec26d87cf065e253c0a9838105a60b2c16a959703e600c68cb912306a6144c101803100a6128445a87d50e82021448ac2370e1643d21c0c94f001220fc05d8915011e55bc03083808a473fd429191bd043643c21c0c157001202f43e7832f0296323c17c93af08460d4c7958d030a4606041c04915922a00224a7c009017a1f3c197883f0d96153c0af814b016e02ec4a781dd05a60b2c16a8cc32185253e0048093122b02f43e7832f053a20fc36584f30d3e07660a58c8f275e0764289485f84b6080a41fc0090f9e1b2441f882baa9e02dc05d861709ea16fc2dc86db1056595c0a1813f0c0600a241fc0090f9e1b2405e80bb09ea16fc4c1814b298e1b6c4918d0b0e8e340a415c6db19291e2e3e78983001202f40a58c8f04050b0e76291e51fe20b0c8e7466f8f163eac515464f8c7a20fc32791e723c643cc8af8ff3094208dc15d8c728c9f18442ad463d906220d492f924b0c7a193c85d915d046e07b2327c64f17a243d43958fba8c9f47943958ff08c7b445c7a1460980ca518a2f8cb4d0c1217c48ec91db12da3cea2f8cb4d03da18543bd8731107e156c8f184a11d75156e337921522c107661a9811503b23aec2508f4083b353240ec8eee8a272d4c8ec424988863daa01cc03923ae128c79d4081849217c201cc49d093e3cfa004c00900720202159c11506a60e2489182b321990e561a991350a4502b65a68395015a4774877851322650e567b18fc31fe2431c7dd40ad969a0e541c480ad1efa42a477780f3005a346a056c513226e02b47c24513a18e189c88d8eb8872b478c87880ad1f390e26305860f21e50d4e8b691e285670454891932f0ab60acc3078f0f01ee)) (q (ReplayFast.packedGroup 6 0xb3c593806303be084c00483270db24ad40cd819d04c21bc469a82a50e0202b401f8094854b1f3c018844f059e018c1098009059a0c9caca8d350db21b6c0ce8117164e077c35383810a56490c63742138f9e00c422781d9859e2c9c0ef819b033a1b6c36c825d030f507c30392b50b8a059c0ba930880c7018c040c00927fa00c422787cf0336073c0e4844504be40f418b406380124ff4018844f0f9e0c9c166814b22ea1c2c45d40318062361c04040318f9e002404080bd00c6061c3e78063006204543b38b27069900c604080bd191e018c04080bd00121f3c018818785ae0cc2018c06303ba020405b80bd00121f3c01893df2106017c593833723fe0c0a018c063010200243e78031017a052c10180b701760cc40ee82d305aa465c8918b2719860d343bb83530c76147448a81d88063020405e80090f9e0cc400480810cca02f40a58203030e018c26d87cf05a60b540e79123164e01dc15f834d006213cc15e4115816204520ecccc114da03245e44115a3c61a8c8f24063810202f400487cf0662020405e814b191e04540c380b70176136c3e7829d00c61bc412b86d903b20a9410182c306a6084c4d1859509e6144a161c7cf010202f405d80b7191e061c03182570db20764152814b232e045421487010df20acc2258149062e0dac0df8a5d177a01cc64942a5aad24d0404982f90036007403085c10cb2181a109c353071204545a6820300aa4e920ecc1870f9e020405e8c8f1056052a031c081017a052c64781150012076403183530d6a43cc10f92bc80c71f3c00481870102076426180bd191e052c05b80bb2bd2185c2f7866b2bde494c316968b09624d1c03185f083b3061c3e78081017a052c6478009039e0e540048081030e1f3c0e780bd191e052c30b92530be255a41fb4187810202f410940818f9e4ebc04040b18d521ad48f340818012061c04096a5030e1f3c058800903b2020419880b506e234d20c3c7cf016200241528080816302040ec87cf001202c43c587cf001202040ec80b12d4a061c3e78009010207640588331016a02e414683710586095c9ef42c38f9e0024198826119ea1b6c36c834d08fe1464267852b0c9e47520c3ccf50f9e002404081d90162077400487cf066202d405c837105864f7c02f9509011e170c0e491ff078e053c0c34371aa261f6c70742c380121f3c24c834d039e0b0c21f85c6869b07748a140b1864e0b5c16582d50296124c0589123057e2be423892230a810afe07b820308d629fa0ecc08100121f3c0ec8335054b0b5c16a8d3483b300243e7833500124ff404081dd0f9e0b5c16582d519ea124c36d86d9071a181c28c863109ea14ac8ef80b1158647542ad863d012f00f4acb408180121f3c04b82a503b2131405c837101020afca528567098e19741a6870708961ba40e495b913364d0400d8776869b0d343e742bf80121e2a040c371012e1f3c262828d01720764152800901020afc2b384c70a460d36222846e810311dc63d81c9088656e404042bf86e2025c3e784c5051a02e405a81d900120afc23d834d0cf202021a6cd8f069a35d426a949f088a424223dc6bd0cb90d364888d8e857f0dc404b87cf098a0a3405a81d9054a002423d82bf069a35d438084d488f710fc22184d51dda0d361a6847a89ab2de48dd446f84ae1b6c0cc934926810dc604b87cf098a0a340ec82a50d7211bc26a847708860dc44de808109b10dc61b884d889ab142c04b446f8f9e002423789bd09aa11dc63d844301011ae60ec80090d721e2e24985950d7b18ac34b46b9812e1f3c26280090a1611dc66481c9032a11145328b2d207e3cf40ac91ba8a170fdc3e7446f8f9e002423784d5862e1c045a6446f88ee11bc63d44c58f9e076400483308567454c8df826f21bd07663e78097064e5514abf951f02960a9400482570db6323c3bb838d26820acc05881d90a1618ac24942b38ace196c9d041d98eee323c0a5829d0de202c40ec96ff05ba2d3415941d9991e052c28981d904061c0432d849f062e32da1b8c2bf09aa0dc21fbc317088a418c76e821d20a10dc62218476854b1f3c0048097054a130c2b1856706e220ec1fb8bdf0d262d3429184c5088a429c0cc817715ba0f4c69a8e2f0d2d1a4e00487cf204e185c92984d48987124c8308594854b1f3c41d809700120a941b8849907ef158c2b3848706621a4c05a80b90986185caf485ef2bde494c31683f71a690dc62b18567090e0c9caa28371257a2d34291803d011611142e6819886e30c9cabf951f0ac6159c24390272dfe23ac05f92bd008a0c5c2228198854b1f3c41d809700120a9424c83710d270cc405a80b90cba4af40408b4d0cf3016c04592192bbd197621f84430a4611da1b8c617066219ac9298371057e2d5c21f84432c5e0c5c23b42a58f9e20ec04b8009064e052ca8f957f2a8a02c432e867922460a9453f803d0392022a33cc3272ad22d3495e465d90760c9c0a596ff0cd60dc42f8809f05b2039c53487a48be320ac17c409780121f3c04b833485670acc05843f78f2e1ec2105c5451429025e00487cf012e159c2b1865f0be2529419b80b90db61b641c693a10cba34d416d86930f5e006c045820b0d720fdc29186788cbb0b64adc80e304160d1c35c8523297e19743748679203d1ae60b886fb266d197e00485670f9e) (q (ReplayFast.packedGroup 6 0xf349ff83cd078e07248598c5518de101ca02833b187a3ac457d8ccb063241ca61ed405288a313a203c3cd078e07248598c5518de06640bb812b18b60cec1b88a63187a063c09e840720e63b6408090e8992751145314c559242311e6238e42983302e409494b098171b9c62a4a6fa76e5952320c7110c8229ba46bc1350a4e5a14b0a875b0b02058a3c4cc1b1816267c60c41fd91ae21443c481fc98f71c445c04c739c82156c6394bdb86761b9c5ed842c98f338cc4cf8ac696db1c545b64c75ad2e566a503c76515d62b8c5038ee698e738b475f8e3496532ca475f8cb698e32ba4570864d00fa1182637c7ed0331311e3878e4498231b9c67c4beb84be33b4a504bdf864e192c6c44a9395263b925edc7a9179b1edc1f24bbda33204d4ad74bb9977228fa1c0c38907012ee63878a3c96f3495414d4b6f92d22ab25b5c5bb2ae12d4e5a98a5296af30445374b538e1e29525a8c5a50ae926d64da95de968f4b641074b3b826a2bca58cc07702052bce2eb853d2aa92a5687583592341266e50d899a95273bf46468def0c963742548d27b06960eac0c44a8393721c321d5c01916dd090638a8b1483fb0eac18281fd0481298e388871518a5297638a8a528f731ee4a0944a980f612a2209c531279e206442e8412949f14c406583050615290e7798dbe8a27151c2894a158a62398a509c7111591051e20e8146940f562466d49ef8dd24d5a490c715124126f63888dda93071c44558496d8bb650024b4c715155d25962a984ce92c71a343bb44138dce104cac741b78bb61c540db495f8e222e3a475c5db0011149629e88ea8a131a2428444618bb21182277c52509dd229629388a4898b016c262465f8cbe17c2152c22505492576021950e82d70d6c0b5495b805a39e2304c2d50c11019617580648a530f2c29449598c0a36524a7c29d19b917b62f68cf6925f1ba49844925844a2daa491c21d12b9038e071815f266924863888e46922b1c4473244058d121012488c409081e303a35cc3fb0d7123de2cf94f88c5b14c408442fd865e0bf431648eb8bae029c18548bb8a8614f472444ef8626029c06484d7020e13bc3a885cb26b910ae1fc842a8f1b1e3450c48b59ace1f8a1d4c3a900fa24bc89381628fa71f4c51e41a38b42068a452c0c92d0a1d44053967e9133449c216485b8b5e216a43ec0c91799217e6238b8e90b71764091845f24922a0a41fc58925a51fbe3f78755107701e4b03482b8c7e4dc228dd3630a351f56375814507960e5a3e9cac7155e5b8452947cf8e1e394a3d8c93f1eb215da3d7ce852dc238aa33cd4f70cf11e2e3898e8c8efb1c3c5bf47058dc623da258c5a5259d065e258801d032d12c60cb84b1001a006c02d90ae8dfb14cc3be46f99cca0ee46df46bd971a39c41dc8dc48d73103c2068bea8d4f2f042078c9889d7063c27581aa8be317c45244693984e103c70e467996a219e2332c665162d051e0a38ce68cf350946064665881e2e0232fc4031f0519762a28079000a0ccc790465980f22ff2327cb65180e46646db463d8b62569a0d1c5d9034518b61238f0c8be3103c55f44978246125a2e3c24d0b1916560e093430bd1156e2ad807700f62e622adcae300fa28fa291d697165d144e29d8acc8a17298c58c8a66898b05340a29587011500e601c84c4870b0e1481544f588e22be226cc7111ca51356293853d1cc1044e0898348839f073c6bf44c5a3ba3cf425091d483f301040fc406180c2132a261c195089912d622d8daa88df11bcb54871715a5061e0c387130e323a7a258c017278d02b605687130e322bea24cc661011d124e5798f1d1f1e03f48bf4381a8922eca1b8c38106e111ee0098025026111beb548af888d716ac49640e7acc6039a1fbd2ab1edd0e5601f8cf087131c44a2843818e2a19921b8d44715f5073e38b81ce80d301a438b871919910d4e2638092806300c4a93406580ca06bcae8406b898e0104acb40318c6254140358030869b010402f8fef2d3e023a181ca431dc10be67f982691f990b0e03c8edc85570aac83b42498492524a15fc2b112e2474215ed1d1054f25c484a405d80ba216a152c2a724ee1c8a0ecc6f90dfe0762109c6fd0e0a56340ecc4b50d05073e38a8d7c836f396c38c8e9c830f39643888e5c815b2b5c3888ad2812b157c3654069995a1c54655403180d23db2004c0310012020663a844e80c756b42b240098062002403187cf05960252031c03118ea00c422780630012084c018844f00c600243e7832705a20762031c081001200c42278063012b061c05640638062113c0ef800900c61f3c16882cf022a124c59394070cbe196cb2d4009806231d43e7800927fa0254018844f059606dc95e409580124ff403180310f9e31d40cd819d0886111426192bd0a4602543494063806231d4018844f00c61f3c1658009066a073c109c19d0db6095c80341cf80121f3c0318031089e0b2c19a81cf036f066ca6781c9088a266c12f834d207a171a031c063010300c463a406380621f3c227806305a202040c3c19b033a06dc12f40818f9e00c4227806305a2020204ac317089605cc29183170126131c84c40638062113c0318095015b077c0cd819d0db61b64a67825f164e061a04ac0630062113c0ef87cf059e2c9c36c8777256a0254b2d865b2b4902563e78031089e) (ReplayFast.packedGroup 6 0x115a429c04f039246bcb15844b2a660dc43c48427018e24a44cd81990dbe17fc53891ff2bba159c10593d31fcd21461b887892a66031c9ff92bd060a0ed403b8fd5136a3c6a420c90f26f5159605e96610aca13e2415d4150c0d1ea636c860718fa06a4366868d0abd1e8625a8bf30eed1cbea35946705351bde02784272b45082e514820a8ccb58e4b4140c382a601dc061420b84163a2429c8e9c8c83054c65a80c28beb02e4aff45d39fa22d622d3c18f1b9a21846ad4583819235122bfcbb50ab631c2273c65516a111de0278bb6888f013c193844688af44a48e2822b1e65110602d91ff126d106e7839522880f116c22c84ca87ab11cc4ca83d4879b34bcaa842418b8227ba0d4c6e90b823f620a3c3b51fca3cbcac395b880b311dc228804f809e06fc0cd91af017201641e687a5037e1b6c38186fb0db2200cb4c8025028e42bc3cb967d294505de5908b25163a2c7c19d91b080b3013c0df91af00b20cb451c815184be502a02cc04f0fb60f4c02787a50fb6486470390b302ae05dc21f841d18ce544ca04882f2579013e0d48059065a487412083c924821c0438186fb0db2502c36a86cd02a2077c54c89630eee5544027855e87cb16ac55e892d1425090602c921d065a06a41ce840707ca09046288b13187e2f1c4818a51120a502c60282f718921b743038bf308364dc45f5441b8a3e01dc2d889030c7e106c9378c3510a2214c91b87630b064f9a17bc1231f161e849f542418352016420383e5243a0cb4120940b03be115c220948509ce1b743888bcb14aa310c4868c0900ee14f4b2a8607103a208c95c87591a6e045c0ce80a5016a040c674825f01820bda273c6df0c2e1b5428f8711189a4cfc6044407865a07341e9845728150f9602c921d065a06a41ce82412816077c122845708820f94203813509ce0d1436e849b09ba332c74f8a1f00ee103c8cc860711ae1dac5f98ea92572154c70444dd831e16c45de840f23321374644449b826a391464e89c10dc616c49f3875b0e6e03b442a93b90dee20ac6b84345826a126c2bf85a719963ab474f8ded00ee048c2ec83448b4f063c5de840f198a2aec644457f9c7a38c4722913f1b69139e57d8aad158a16c40c7840f2332137600485a7255d101ea05824503be48741ce8b2b16fa2ecc51d8b9d11aa103c0c784070dba181c5f984dd26e21b345aa867f018e0c14b2c44dd973a2cac31f841b06a63fa45ca8f8d0b5a3d2c7598f4524de139c26e85d2880f2df40c78c670dbe2eacaa886170ad2176436a86cd0a3e1a4427b8ba487cb0164196940b048a077c90e81a9073a101c36e87110afe04d42d585f50c82063c207919900124abc3b480ed0f6e20641f2965506ae376a320ce3515e632822facab11592063c2079199256200242d3c76906ae2f322bfcc7b06c623845978665147e2e840c782710aa6181c29e85d71732156c34694a90b4e4afc366938d1039115e8d795bd1735101e02c832d281648740d4839d18ce1b7caa886170daa1b3428f867f0d220b8c3888641105e01bc1b1813525760fbe2eb85d503150d8e63d8665175228fc2bf8ba0848306a41e941c39c6a32844cf8df680b306a41ce83ef079249040e180590db60d8c1208b13178e29446078c051892244403b86e711322102120c24114ba316c09b871517922bcc6204363880e291a02cc3ef038649041e481a9073a098436d80590e5e571c22b818f06c646643b587ab0bea3a6c69f8e0c8beb379443d8c8886c7063cae38bb1173a2eac5b68b63027a1b9c19d83730f521eb43d595f90bea218c5d292f906c61c3222bce3d16fa37cc22b8db48e5f1cbc38a840f058a04f437393a70ed61eac1b9833b1bb22d944cf8c8a8e5f1cbc38a8c9f18f20b12397c71516fd01663b295bb0ad224845738ac514762ae4556818f026a16943738bdb085a1ea43d687ab2bf217d4397886325f201645414921ab7654e40c789211d3625a2490c71514791e265318c4e8e371c6c2358c47280a571c8a296f688d7248438a8bb508d60b1238dc711188e5114a0243ef8352070c1f7871b039a4d542f285e70b765a3c41e89330cda2d4c57f8f511aca1c3ca108c4108be312a38dc3ef189e298c1f7c1c303521e241f781cd26aa17942f3859d0b765a3c41e871b16f211dc594870f18ea2cba594ccc7165232fa5bcc933073a2de42ad8bdf1d423abc75f8e8c97bf31c4b1d8ee52b36031c5ef4c7197422ebc5cc864b1dcd2de63878bbd16af2e7c5d68b9700f61934773471b8e36327c3878ca08e371c6c3878c728e372dfc71f8e331c5601dc75f43efa57a06a43c481c318aa1c6c1ce8b571d622ecc74f840f063204d48cc80770a7e21ec3b5876d1d5a4ae43ab92d3278a042c7458d9f014a0fbc1938b7896af06a43c48c55177a0e0238dc1c3073a4af41c4c3890e2a2ed459d8ea087131c6c1c48b3b1ced070eb1581cd03851e260d48371039a4d542f285e72c561d942dd968f0a3e20f4499878916ad30f63b287898f122bf42ad8a068f131c3c6388a3c838702f4b1584452cc2070c5bc4407977e1e2458341a9879a0f1c0e481a9065a2e6ca058427246a0b9cb8141a9839246bc1e38c6f21660f34203843f064e11dc62a93ff187a5014140833b06e2313ca9980c70352383c7ef4c3d987a508ca0c8c5a987b324c62d4407a166)))) (q (q (ReplayFast.packedGroup 6 0x519ca3586dd025a0934008800f05360a6467582cd04bd0936126860683c7078c87f837d167104b60a58145025a16dc0e586db078e09f400483ed1a1509f60048d0b07d654d2105c2731f7107ae0f58f6105123efa0f5c28505063d9a0c6c18d050a0a0c7b9418d9ed20a2482d412d8b7204b20bbc27927b609920a8d2ab290e0fda09bc2d1059e2c9a096c12d2c35037e09b83a880b323944738028809f013c02c95c1037e037c02c832d02a232ec1e6415181be016402795a3065a490437b921d2816077c17282e70f422c9c3d4405981be054444e804f02ee0c9c0df82570fb659240cd87a51c22016405c86db0db204c49a4847b2d320e540878607041e06a4497856703861bfc0f5417782a2013c0df845082a3037c920800904ae013c0bb8cbb0db6266c0a8838116de082c9a4941f01ca063470883950db249ec30381a904be15941e085670882333c13e844300b219141508f1507ba1ff2150cf9315fd09f637595bf029252d4383418d81be49040bb815116de0e0465d899b04ae013c36c8607035215940c6420b81be49040bb815116de0e0465d899b0dd61b6c12b804f294e082c17d86d90c0e06a41e0856708820fbc13e82a1296a1c1cadf844303310a860278391072e110c2fa819e84fb024c150819d0cde17dc57f80a5018e503c185420ba94e037c920817702a22dbc1c08cbb1336095c02786d90c0e06a40c6c3c10ace1b644cd86070352024caa88db124aa57cc3378aff2b0e031c7b2415181be05dc65d899b0dd61b6c12b9241009e054470886d9031a4d24a0f847b072a49ec07286070352097c2b28567038649fc337820b296a1c1cadf84431089082e06f86eb009e0e441cb84430b2601641c4864521ba0b0415d910e8387082c2a08adf0a6e2be20c6c0df009e054436c8e1102ee32ec4cd86db2482002412b94a702d607841a58607003200444b08199035202342218567031a18ec28b852b054217dc0e19045263e0a020e1c36106ba438a0a8c0df02ee32ec4cd86db04ae4904027845102a2507c0ca825f27020a4a0a8c009294e1b640a8827d02d6076c30381a90ace0f9410585410d822be20a8c34b003e05420bbc0df04ae05dc1938e1105be1b6c0e142df81be4904a53804f04ae0d1c16f817706c60ff40d4856707821b6c4998261085200241f987bf0e623844193819d1586109c5b7828d0882333c1b48b9122a25454a6c91ee88832d8c6da8c050b4e37aa1b4c42718b6333c5c891ab23860da489d4363910225cc4c388bd12fe267c48942df82ee384419380df068e49040048257009e1b6c0b581c3a83e097c0e141eba1fe078c22b82291e09070e14c8195038505de06f924104ae013c220817707022dbc0f581170db60ff49a481a926e615941e08567000a0b7c2fb931f06c507ae06f9241088205dc1c08261085200241f987bd250e492c0278449068e0ff470881ea85bf2c746448a5b1bfe320a0f5d4a70352159c1e086db1266098414a8ac305be0b9c49e81eb21c6432c85690d9166e440a1fec6d904290e064c387151315085610a860682ef110402784510892037c1a382572482111c08b819509e21b6c36c96992692181c0d4856512664dcc2b3938105260b7c0bb85f70eca082c00241778ace503c1fe940f127a4c7c0bb86410701111e1a380091c2205aa1fec3fd041615041c04441809e109c22443e587ca0d741ab919a87cb40cc1a7903882d740540b5835d069e404a1e0c20b0a822ab21c4c6e9152d0d8e36c8987131201ec6e681a90c0d0d161d395228387013c6a141a7ab6a485c0d341478bce4e242b040df809e037c1968ab72b4657041fa81bf06c60d140a38ded1c8a3144a91876b0f560f34aab8d3f1c25051e1a28363009e037cae081bf2b460fd455b832d05da051caab83890386307c6218c13181630220e1c2ed0386338c4de8a6f1b71070e1a385ab05da38440e1829b125a06546918c968713260c1f28a54868b0d8c06f804f2b8206fcad183f5156e09842d881472aae0d1c38886e307020d146028c1b181e0ee49fd813706761eb43d387ab233a1d8c424886327ce4b4c9f689d90e190d1606f804f156e57040df83630b62051caab82ed0e220e040e4832d281656c40ef8245068a1b7426e849a87032ab45288ab9125a2b121b1c0df009e57040df81c9156e0bb40a39557070228fc5d98b8117422c5c5b885d706c64e9cab580ed27922e621c0c71116fa2d8cae28b12828f037c19683cc81bf0bb402780df039a42cc2f389a72712016428f95db028e024c33583810ab60e2470283b515250e263358a0715f90e06049866b0782381461e4147812619ac5dc857f0e1e2d5a06fc04f27fe037c1939557088e11443c481c90702051c38d846b262d0bb605e94a709f6187417641478e2216c4a0e892d2805037e9ff80df08ee11040df814706e254cc3c480c70702013c21492bd10a201dc1da844310a60d2cadf839107120a047978fe5098a31aa1c4c0730711214e00c801112c2022c761414786e254cc3c480c70702013c2139423257a01dc0a344778392110623b93fe81bf4ffc06f81bf08ed037e06f83812a660dc43c480c70e2250744d292bc81bf4ffc02781c918320164b1591af076e214c0a087db03361e940ab8e0718de0494a899409220e1b7c2ff91ff01be1104aee85630a56) (q (ReplayFast.packedGroup 6 0xb149d3876b25722094645413783422abc5b2804f0852176c9ff864f079203b440c96551bb201cc7c4833108a104866f5923300b31c4c6f74027802a077c9d9401d83e6011c14b4015803a009c00a89c913220164027814b017b0fac004405980b200760138015003a02f4512871713d1005600a801d017a1c3c2f940158c0a18042fe901f13d6005402c401d803a585c0af40238382066a00ec01d02be008c9fb8555038233d434888fa8047008c02cc0271ad5008e00e80159286005401185fd009e02fc12e947700b20cac0ec405982be116c0a0401d82be016400e8a092cc227140a5812100120fac4c64121938a057c4548027144a15343af955f017a349c4fa88dd13ca0cfc484401d8c0218142fe901f02be48a40138015003a557c04680bd024259842a6814b04261c3c4fe88ad0cba2382090c02714161c744ea40bd82be0054011804f039a179c2a6812080b3009c0af80150c0a008c30085fd09b6016480f92290cc6557c38b80bd009e0734090c0bf033502f600a801d011a009c22c89e913ba274446488950c8e117c4b7405980b2057c50e8a17245227d422f85fd0c02009c3318a250b46116400a801d2abe22a404688dd0a7201e47a886f52c42200440292370e6e20fc19c4059804e181430085fd0bb6407c3888a24804f057c05e89ff017a04dc02c824b13e605a45028121004e278447e85031311092e4fc80bc82d3016405e815f2d82228a02cc71900b104de0af84591add016609b81210b5602f401380590046225447989590db6250c2c289dd13aa14f48e389ad04be206440e840d10ba1f2c0b4867f0e1a161c373899914fa170419c89d082d322542d591c710461d640af8459002a007459396f5018202344e8807908be4c6c78982a31ea504de09085ab017a009c38c8895128627548e3881901da46644d64121817a009c02c815f11925b0438c88d4817b016405e8027141e2322062c0c70cc902f60b485bd2d7602f422c815f02d2096cb0480271336031444a89d100f21514002854d11e604d422c815f2c1227442d786db2a9a26b479d91990ed64ae4918897a818b1c5c05ec45902be05a412d9609017a0984013845313ca21bc45489f500f2249c9b283150776147c2a68a0913e2117c75f93791e3e2f640e0812102360cd409b876b0eaa242414e8f132332042c084809b04960314b58426d893a3d2212dc059002a00740454215824638e20b4ca73143a009c46640bd82d217f400a80bc82d3009c0a5957f12ee05a444b83e904d905a6abf89770011050647d8a1b0a3a1b1c0a040bd83f602f20a0c04f029600542fe8168804f013c011825d0282009c0b8c04f0296520c132402788b2057c02781412afe216401386db2482016430286010bfa520c00496990696200c10a844502d5050636d80592d32067202cc25704b6469c02c814102e22612136c7191381096e0de81c900b1085e21c800880b3085c02c815f08b6008c300801d01ca23ec12f851d0d2e1b1c14b4217802a009c011801d2216096c8d380590536085a12dc059004e0054011801d026e442c2274217802a008c2fe814b03f6097433c842304d907660a5816983f650aa05ec14b0046113c13c813704b501662fe8059017a00540fd8c8f02d2052c10b8171234e095c33c8423211a414c135906e82d3057c2e2805902d2085c0b8845922e2469c0e481d88427337c1898311112907660af80bd0296553c28f854f03b225ec4c4871f1319076633c800907da084a0b4c1cb2c590166aaf81d9042e05c40b48b27018233d428f8023002a02fc0528027003a0164177898900122214217843912cd0bbe027897a83b3085c0b8816919ea147c0118015017e013c22c9171014a469c941867904260764004421393c223cc4cc89dd236a26b20eccb27018233d428f8439066e0f9c08389c1103e23ba0b8c015004e1814071815682d3085c0af869102d212d40ec84592ab21c04aaf8171274107669418023002a02fc02791a7084619e40138349065a008c013801d002a442c5ee816b032a2eda0b4c2170046005405f8459009e057c288833d065a0bc417782dd0d2217148d38015004e008c30085fd003a19e40b4910b03b2199c04781c323da20bc00291e9094224720ecc459002a116c2038213099905a68d380270692171422c801508b60d8c0e18407099a07640b493ad02d62f721b1d1cd23560d3c8e1432d93121c644bd4217842e005401185fd065a02f412d814b03f60992196c217128602f412b8332842f008c00a80bf0b8a057c22c845b003a0cb46c2808f042e0d8c47d4337910a0f9c446421782be171422c8023002a02fc1968d852abe013c300801d234e085c013845b2216023c19b8363828206f42cd86fb26150cde00e8015011e057c22d802301ca147436386c3105e53c448d432d809e469c4cd842124310c9e1938be9080635b2193c41708023052150c6e7027a34c214cc1c911d10a5605e82988113099414a808884fb14cc2968e50825704ac2dc81452c3d04b635186a923e104ae150892904fa0cbc30185fb066e2a640a28601025a16e441586cb0b7204ac2be957885bf450410e8f5a84fb04b413e42a185421f1c5a782a10f8e323c67942a1825a16e40a2961f04fb04aca539578849b1ac435d91f8825b1b7400a80130c0e16e40a28013002a) (ReplayFast.packedGroup 6 0x2f6027814b017a0162203c059080e013c0a580bd1c85101e02c8e6d04ca390a1fcc3f90ede3d3a14ac29502951006130942687ff32243888c8c87fb28bc590807b16e90fde2ad852287e71df45c043e5809e491a192d28b064905de027817724ce007200ac0150be90f8600a882a87bf00542e940db802a036a1eac01512c50f1e00a8ec6878300543cb43bd802a42ba1ddc01519850ede00a8c7c84e300541384185802a06121d4c01525690e8e00a934687430054747439b802a24da1c8c01526e10e2600a968087030054534437d802a1a62093c015024d053e00a814e86d300548ff4363802a1dda1a8c0150c0d00a600a8028867f493c27d4337908a1fb45f143318512439c85882271ded0cb6142832d1e6e086c784432d84660874896431186220a1475e82331f2d0c4675b8f75044e3dea17ec3eb18a906366c5818d050a0a247c04177809e05dc0a542f187420edc700426f850a0a247bd42139a2e0e841d783b516d108361de8d11195d0786b3c8e2515a5077e00a93470369063688082831f5103960c68d90817f02fc00f834a804b039401281df0a4e14c474e41df89ea039657680e50a5e14cc57340e595da2b942a38e90804b3a9c238853d1d25008690081cd1536051a00dc01504821dda009c0e5004a08344f3802104de077c47881e12432055c21082f105b21c544f180130e021b32009c02501ca077410689e703c2077c47880212432055c137842105b21c544f18919037a1714009801b10ae12641ea41e181ca009410989db04de265c4bc89ab06760784463847b0746048c1e7902c84270394012820d0db6279a0efc02501ca09bc10689e712f2008410989ab081e063c4cb833b05fa077c3dc83e083bf0bf44cb813d1356103c0d0833b03be076c0f084230dce525c1ad8a7506e50bf60d0899713560cec0ef81db03c2045c17e83610846525a17ec9ab081e06844cb81db03c2108c5bd8c1084df039401289ab004a039410689e71bba231c37589790042077c00981dd03c2006c13788f1029a0e6c20f891912ae224404587150a1201dc4f189d705fa472436d89d313b614f499f42fd85fa052a137c18f081e0094072820d13ce377436d802501ca231c0108979109e276a106c7110041009638c802181ca09bc010820d12f20094478955f118e26ac448818f026a46643b4876b0f6e4ae40ae89cd25c648a44f183a713ad084e36d89da841b09bc012820d04260c44aaf88ae86230c4438b890686230c44389890a86234b8c47a887703be076c48f923311f2140c227902311fd084e106826f0042092c17d821306221c4c17789c7123e5b049b289b3136e15744448947135d0c4617d955f118621c41f3818f0e26237cb6088b310fa233a109c20d04960bec1098dd505df0ec41f3842a842709bcaaf8de8841b09bc1068713131d083601288e504b6247cb609365250615744bf8981117a25f44a38880804b009400982128043005413783f501ca009400980210bfe0bbc4d58409081e265c478820d029a590c3758c6307ad0bbe200840307fe0fec4a888ed0a1a264a137c98701ca277c4df826587ce00220d8c16b0361096e38b80588497076c0ef8cfe8427057c0e08c6081cb0394027814b04260fac12580088427084c0728265088609bc12d89bf0e2a270a137c5ff24664d5436f4265809e052c0ef81db04c9096e027814b03be076c132825b0012013c0a581df03b610fc137834f06aa42e414dc27321cd09be027814b03b6078448b89bf03ca09bc131c27321b5096e02781df03b62104a8f844e8427039412d82630426092c4df4263809e052c2ed80bd11d6098c137c889009e052c0ef81db0036113c3888917138e079412b88c3268201dc774426383be013c0a581db03ba09cc135826521f642c419582b112a1096e10989c304961c544df424b8bfe49044d386de84270394027814b03be076c0f083eb0426092c12d90d304de454212dc24b01ca013c0a583eb03b6009400983df17ba43ac22283590012318481d424b81ca013c0a583eb03be076c012801303c2453485d835106b2454c812844518c20022109c0e5009e052c1f581df03b60784a1582132176130c2f6421383be076c10983df2192098c875421383b60784a2a40e581ca016438a89870e1e49044c740e592ea013c0a581df03b603944a6832b04c90396440804f0296077c0ed802100360a7412383010426239407280c708163f3c7e48fb9087e21a44894213809e052c0ef81db03e706fc53f41698f4a005470580150fb6210c163816927fe07cc9a3804f129d07ce36d941e82d30b1c0e34121a35e052a02cc121180e04dc6f581691b8a5aec2de805882d305a40908c07026e37ac4c581c7838e4d5400a81c70bca164c2f3804f1c1606cc401841d0f2a1534a51412183e604846e241f3826e37ac0e6821316ca07cc052819a842704dc8598dea83e72abc09b8deb039a4d546f388671b9e179c0a992411bde013c03c86f31bc215346ec95db08be3afc9b48f7083b304d4b4186650ed610ec995412183b204dc09041d9826e37ac0e58b65155e36dc3898def0db6379c5408c8a82d304dcaaf8dea82bf07040cc4137826e1c646e24137826e095c4b64141802a382a09bc137180e00546db81bf009e052c4c58e0b0336090c6478d28826f2d9409b8aaf1b6e))) (q (ReplayFast.packedGroup 6 0x4fdc01180a526aa4bac2f28593036603040c9856902be011426685e70a3e167408b869f1cf62b8c4fb89fb1d06176426b81911c590e8645c87fb18d237d45d481b580f23afa0c9c765175e3a1c0c58e571d490226420804f12aa115a03ac023014a070491992a500ea022472988411cba318c9fb9355171e39944958e6a8113022437180750046029495281c11082179463193f726aa164c2ce84ef1712062c72f8e4d036606d403c848309ae03041fa85070fe21fd43f987cb0eb2219425381050e1a18fc6b940898b4615a403a815f004601140528117254a0704420869f011239244e789cb0bb217949fb85e70b26392c28f81b309ae03042668e170323505c67d93590ff611942318c6914f2588ca25819103261214342872d106e19ea044c07502be045c0e0884127ee022472a95eb194d02260e085e50b2606d401181b30bce147c2b6815f008a029491988410a6638643828d7907420b6463380888a67168c298c45f19f501d601180a5038248cc9528841159a2b5c56585ad18c64fdc9aa8a31159e01d43b2452f860e1012295cd6d0196386a28bc21f1e05124e0238041092513be6a68e4c898b48bcb0c8b0285673c8c5e1429b85660a6c85c828522a90a6e135829a88171554348840b0a3509fe9b98fcb011909ee1068a8484ef09dc13d84c51dd509ee13d827f1ddd09de7928ef704ee3d02276c1cd27ed13161428f1c88170b3c6b4431d80aa0c7458d4399828a0f2c37585c5073108363a3820c8217185c64a40b3826a054c738831309de394c66c8e650216397405994890a9a163c26285172706102c0c180bb00820a4a085c54500f20c4c33b80a702161d4c3aa87e52572339427689492c0639aa277d2290ebe39942778e5c8a531bf43a880ed18d219ca291c49d006a183427185488a431d94565845f1599144e55f840d151d13d635c832685eb0de45a342f385e60bd21f8c37f079d038e07183bc83c313d41f881e089eb13d4569853f080d13d629e853b15a90fc627a83f12cc6144c72d43f187e2285456a44f5880e3964b3183f0881305bc0e843f187e239842998ad287e3151c2978ace87c305147958529079617143308a9085e70dfc17943c78e2e370a19fc71500b104be1638b5b257e0fc46dd85311485049e4a592be80cf04bc09383bd00ce0f02110c59f0b562d8205ec02f03d100860108b8d0e262ed438c84070db62eb49b28147017a2c545bf818f080601641f3833f073a2cb418a8bd501922e9c2a8854d172e024c5cf893300f6088219fc021171a1c4c5da88d90e32051c36c835103522e5c0498b2d00f60ebc79640bd80422e3438c8407038200845c6871324662ed2010cb7f0042176c05e42c986960f1a150d55f026d09861f683eb1c4104de09b8261080e1c649fe86db1cd1098620381370e3238849fe800904c20a841f58dc48543388416284090592278c09084771cb60374615818f027a1024373859f0ad24e9c874876b0a3e56743f08481054103768fe81572aba108406e8368859306f456a8c2b00e604f40c782c91cb509862e289e3028a3cac36c83e0826f002412b804f080e0bf409b401d84c2007205fc261017d052e130833e802b00540a544f18e5e052a1e6c3cd02950bb6176814a89bb28040a5404f809e052a266c26127251316130865c89870984aa244b584c2462224dc2611ac111eea05814a88ef58ac0a5447184c24f6a235c2611695116e130884688b30984ab4445784c21e520c1c2610305114e90e814a84b3098412c43918722052a223d6610295110613095b688770984a90442ba94e052a205c261286d0fce13093d6866709849b4432f84c2347a194c261102d0a3e147814a85230a440a540b98172052a145c28b02950a36146814a84ab09540a540b5816a052a0fdc26103f50976130832e838f098419941ab8652052a0d2c26104b905561ce933a828f0084203814715aa294c38986a4828f2b543898afd0236557c0d087d282371b6c3b240758dc6148422f85d90ad2068c91587e30fce4ba43ff8155117100862038867216649040e3802100ea2e5c7468e2b177a32da03ac4070042071c4d390b3248201d45d68eaf1c7e2ef46634075880e00840e381cd0bce147c85992410852051c5da87211442288c09a807910d6391c8cc876b0eda4ae43ab894900ea045c08d96111072067a0a3c021038e102c0d28147026a1b9402c4147838e008420581a510ba07342f2859d03561b8c4009237085607342f2858f2166490402784db028e0fcc0cd8199081e011438693931dc5069663480ed039a179c28f90b30b9617242ec81a5173e153468a8ba6834b07342f3851f10ce42cc027814b026a01e40d283f5089611341ce88c105f64b4c0498ed10ec23b741418d38881700840e381cd0bce147c2f2859d0fae1d6c20585d9085604d403c894925a615bc94a442b804207342f390b3173e15345d38c5d1659102e3fd81cd0bca16740d5d2ad0ae900860e381cd0bce17942ce8867134e42cc9208a3d15fa1d9457086e3026a102c5748ac7031e103c01087fb0c7a0162010c0ed10ba06ac38680c10cfe0082205c569026a1b8c2a68aef158e120c3f0876b2331071e0e685e70a3e17942ce8867134e42cc920801300b2071c5298b1518a6312c61b86e30772048c03c866d0e650ce631e8ecf0671) (q (ReplayFast.packedGroup 6 0x52e02d827e828316ac2d48b66817f2a2405f804f0282106c6ad4141817e013c6a88141023601620a0c0bf009e1c5c6a840bf82962f946a7833f02820964009808902be07040a88059070201141898243017e071ca2e4151867e21040a58be51a9e050400982c7038202ec05b8b49077a178c0b493831aa635441f482c28297054402c83130296354419f825b0ebe42cc6a98b4900f204d42948d570a9a4fc212dc14b1aa20cfc0a08d55039a557c43393551692354c19981b51ab105460a58d51067e557c433924109da2d246a98d5f0de6355a0a5c33f0236096a0a0c33f02a2052c6a8830f028235540538f8f0236071a0a8c14b1aa20fa46a7414b828235540538259039a067c08b829705f6557c43393551692354c6ac845f05e5050612c81411ab621040a58293038e09640e68150867f356c0a0c41b00260cfc5f2824302810cfe00981a1067e1f6436d8a891ab2167c2ea893b169204d46a7818f081e04ec8748d570a7a3a8c6aa441b8e3235421fcc437001105c60b88296834f063c0d343e38a8a12a206fc5af01bd0e86a508cfe86eb004c0a041f1807607c217fc1a5009d0bce29c87ee853f149c27b4245844a0a7a0f2c40f09d5076625a804e8347149c22f81a301f603d445a922a83271c2c77c4163900227b440087e90ff631a422f85d92c2603bc6fa411b8e26046c0f28163032607642458ac883b31c4c08d840303ca058c0c981d901124b8c571884115d62bc410a83a10182120c2d781350ed21db43b887b70fe64dfc33f87091012173c5588ac9076224b417783e71d6a2af417d83e3048a0bca10ace752d0507664208aeb25c62b8cb0b876510b62ac20c9c16302360794201871325c6064c0ec961708c63a1cb41876b25723f846e841d98e26058c9718193108239ec08d81e5026a100c74185272d0a49743ad85811b5a32e20c9c163023607942018713108216bc03c8193042a3a54064852d03b1085642081630e26064c0f280790236100cb0b818b08c65a0c3b592b9042a376a0c9c1e500f216bc0b1811b026a100c3898539128e076406081931bc60ec4969875b01da122c71d416382c6079408d840310821b6c3b282ff25022a9a17fc84125c6046c0f296c102c61b6c3b282ff0ad2100c2ec84d708361b6c3b2928115410bfe56d8ae510b62aa20b1d3650a3e5b040f2811b08064b8c42081630db6062c17f92811ba50bfe2d280c92d0a07643ad80791fc237220b1c11b03ca100c17f837500261b6c03c85af0b7a5b0409a86d906a229ec1ce81630eb61d7407686550916286471b4375ad824b8c36d8e7d2502372a17fd3650a3e046c0f2840325c6557c064925d114a5a0c2c0876d03b21fcca25868900260edc36c83910cdd0796389955f03ca28fc9718b9910822e8429c811b08522e046a08ba90aaa024c59783d71a22156c79941e58236100c97180892abe10a442096c126ca1b6c28f893303ca004c1db86d9072203ac2128375146e0bfc7fb4375898a3fec7fb8feb16ee10e40c783e72bfa13a45ae41e5ad82046c201955f108207944658871114a233a17fc765146a117c51941e59082557c08d84032d820dd41f692e30db624cc04484290db20d8c1db83a905fe079422b4375945a2d744528b5e85ff0bec18782ff0d9a1a3c51541e582364b8c42086db2abe2ddc0c785bd14f60e74b60840307f210f409987c306ea166c3da849107c609fc1228b25244e0794101933321e1115e36c91cb23b2109454c92270d9a43b41668a5682371c4c97180892abe2104232811b144e2c347d78b172d821b6c5878b111f0e168422b80a719f5115eaaf8089023622bc3898b17160a4b8c42086db12663e1c2148b07076e0fec1f386d9072210948e5411b8e26022422b848502362952242c45708ca1c4c0448485094a313447f96c1076e1b6462283910a5e2fc2252d2e30112557c214884120521b7436d819d1b32310c60f8c0924b20f9c1eb9330890b119403c871325c602244208485094a40a436d8c43183e029c1f48eb8894b0c3c22b84650e2602244208c4d03165b040538c451076300c3a8875707620fb463487c91b364dfa242d2e3231d115e2b684650e264b8c044955f108224cc242845700f20c3c25284a70a72117c053883b0fde1d5408b8bd9033a10dc1998f3a894f21045ff44a5890a0224389846508ae01e4971955f1082140c1f68093178a489c8ca448588ca1c4c044848508af295422b807d1481121697188410ada24cc23285af0112557c03c848517fe14e422f8a191002201491b8737094a16240b1843701263cea242c46500f21c4c04488410a0608540098c430eb65b0436c83b718d230ec1c88d4717dd119638992e30112557c4208a4b161630bc47a8c392d821b6c6188c3317fa16942ec83b10246305c1fd83e708ca1b641db8f8b26760e443fd858b17da2174ada44658bb20c3c21e930f0f89068e3d180f10345118e060819288af210452686db0eca2c0452243bf8a7219921d0cbf515e229540688a9c84f35584b0095cb24c209e427841938aaa54342f0419180f20efc6a54089832202243898074832321040af8023038217942c981b301824a9497581970bce147c2ce93f726aa022403a80a5022e48cc0c9819107422bac2988af087430e845d080790586040c21b92fa8323210495281c12466) (ReplayFast.packedGroup 6 0x1cc03e80d1009e037c9aa825918ce03160a080d080fb0344161807381be0314068807d0486049c05f832b0832435c696844d073a0ffc0b880730e222d9c59d8dda82e301f40688127017e037c1ff8d2d018a2d8c6f68bbd1b69049e06880df018a013c14e81271252319c12c80d1024e07240a0ca7f009d049e03e80c701a2013c180812702e2050429289bc82e301f45b18ded026a4ee43b592b927ce3222093c07d018e0344027829d0486004c09340df818a0344027807d0486004cb5780bf018e490406f81279d46597412c80eb02e25a6cb328fd300e6110c004827305023f3a06fc0c500fa034492096af017e031c027830124d6004c36d816901be049c5b184171b9a01e41df412781a2013c03e82210a49037e068804f00fa37246eb812716b9031606880c5180a490406880c5180a219c0628c0501a22ff44d38bbb00fa01ec604864d018a30144208bff0a72118460140c581a203141e49474818b034406f832b02ee03142218b05100e51d20bbc0d1018a319458240df81a2112420c8176818b51d4068807d24d6196406887db00fa013c93596af17fa02fc180840501a2031406f8fc1048e03447e09441065601f42a1849502a6013c049800505e60b1c46d854f1dae0c3464342f381a20cac03e8543009e175cb2a80a725762064411839d01da1d6422489a907ea548c63f42c79b4e32144128d1d082a1d6c2e59562848f01f42a1849502a62fdc6008093177600144cf854f17fd037e068807d009e02fc09380bf01a2013c06f81bf025f51dc238966481bf2fdc06f8bba818b0344062807d092a054c02787db2d5e02fc0938c0101a2013cb5780bf00262fe412386db04b23a8c4998ce101263c4a062c07d01a2013c06282c7024e02fc1958419025e1132093c1350602031c093936126350b1e06887db28e9031606880c5058e3f04a3a42c7818a12540a980d1009e1c4460481bf28ee36e4637819708e224e2062d46f02a60f4c03e854301a2013c06280bf06561144097c07d048601cc3888db91bb6119c8cc40c58602104406240d184860b1c6dd82671b8603446df812f00261b6c7518dc1269a36f2163c24301a236fc09780131ade19842a985c11eae010c36d8ea32c7d034612182c716b6099c6e180d1017e01f42848c80858f034405f807d04860b1c5fd80c705e636f41338dc3025e004c0b480731d4610946b180eb1f650bce121812f05e61b6c6e042f38486099c6e1812f01a202fc03e80130b3e0b1c5fd88b702d23692133c243108236f409785bd01a201f404496c126ca4a0c5fd8d7b25c636fc28f8b5b1b7604d424185af0f624dbc49886e1128104be03e82431b8e04bc6e182671b7e0bcc5fd955f25c62d6c3798dba84cf090c06882f317f6109413342f3848604bc6e1824300e9099e06880bf048604bc6e184170aaa21046de807d25324b8c6e08dbb12663c9c29c91e8825f176c68540d180fa090c0688dc310820224aaf8dbd17f64b8c5ad8dbb00f214e40978dbf0906226c6d7412fa5c6557c2aa8691000a052c28d40d1848603445fd807d0bb6342c36d8dc1025e11b46df412f8b3e01f412180131d4636f48e3881b0caa55ac50c8dba81a30b1c03e85db0486004c0688d0b0db637042ea812f04ce1b641a88a990da5099e4118759103a4ae41218b5b0b5601f417d8c8100ee19246d295c326be36fc060862c81a3176c685851f04860b1c5ad85ab00fa1b6c6e093cf103a208c95c875901a20bec640864900ee369408480c126bd034600986db04fe0b1c068819d283e099a068c243058e03445ad4293a2d633fa068c51f04861b6c6e093cf10461d642ea807d01a24d7c6d28d1d19010346052807d0486030458c8c8080fb01f4522808900fa29141218aa3009e004c0df8fc101a2006400f801126a603a4a3b8ea3099903461218aa300fa29140df82c710062ab436d898280fb090c551807d153e1b9c0688aad10824b8c5538aa5058613b405f87c11551034603e801301a22a9c3888ab10db61d949a68aa50526090c5518013009e0ea4934922705e633fc1f98445087e21d455042f384862a8c00983a924d20bcc222832b2102066a179c24315460a660279227034f013c8b588c481a3090c55180131d462aa4550807d153e1b9c0d38983017e0edc36c832b15321b3203ec24315460684027801305e62ab41838aa71d462a84554965d22d65a6c05d8cff13060cac14c926b017e03ac52d8639145a2a9412380d100fa3b02183c24315460bcc55681a1060e28b449d8982860f0bcc556824315460c1c552926b13050c1e1798aad0b56175c29a85dd103203b48cc8aa085e7090c551884125c62a9c55282c3248213b405f8ab11a762aa2161c32b21660734920890108a10a4e2fd836284871c640a84169879606120a8c11b0486046c1618da9155a0a4c0b48c0502a210a436d8de51b6a10941f08b6315023222161c293017e046c0b48c0502a22ab40098be70dce1da432a86db1bca36d40d386d908a6377c1388dd70aa63f6a149c15104b7004c13f416982a2004c0b4825b04ff1b641db839082d3046c004816902360b1c5b1801302a21b6c6f285a5017e2ab46448d331b52053403b83f9060e1b6422983511bae006c6e689330126101422f8ddf1e621c0c717425b8236090e004816987d236d20a8c11b1c05))))) (q (q (q (ReplayFast.packedGroup 6 0x1514725402981b656b401440a7814e06ac20093af0339011e02384cc814f03440d5818d027202fc0c48203014e00f419581931e5637741e586eb0932005c00c82090591080e1fc8a7f02f60a6a0c4c18d03560024195818904ca064e00482472a69062609c80d1028a029c2e283cb0fba06540c44139814e0cac0c68139035607441838a7e8273034405381ab029a0cac0c6841f03760b54144801303d6064c19f82b300e604e414d801b07ad02b60c382fd0159064e167845901c9063605381ab1082557c261934106564b8c05f80e502ef046c15940e5840605dc142826b1e3102fe18380a781ca557c00580e502360394227840b059e0b341688089108206ac19592e301260acc05f818d014e0dcc19d418d9caa032461141739c92149c72540e5889e0dc40d5832b0622063407281730339063616681ab04520cac1b8831105960b441c0818d0d92034479581931a050e060d58009059e02fc00580f701e60dce75e82851d6d0dc6133935f01a10cfe217800886773e643858fa086631bac196c5bd0e0d01860208093011615742dd806086230744072411fa26e457c7f996c723c5034608f832b01a217ec2ff836307a10c3611590a2860f45ac0d5411f8656047c1e880d085fb149c29e84d50e263aa2179c2f32222087478b42f3846e087c77d42f185e244f410e8f4885e308dc28b427f84fe43e2144c2cd059e06ea133c2cf089d047e0d581f5065603441e792830012047c133427fa15608ac77842678cf2108c124916b045109364208008845308a41268289050a3dfa126d17321d5034600981ab049a489c068916b053509961f68072849b0cac0398265049a0ebc1d9839f192d09960c28212849b0bc465783a51921083604982b3000906c645d954282a3150cb3d413d824634da09cc39d042608340a68cd0823f486416c81568233478c4d191d881bb131400540d7839a112a069c1b12029033e43f86bf049903361fe8ac11daa326a062c19b0702066203ac05b0051002e062800b00ea1c64237815104ca2b1203ac0c5001611bc056889100ea05a40628075112203340de8f952432108406b80dc819b031455a80751546002c448846f015a292455f813d082a1b9c19d93a70ed61eac1b9839d030901d6062800b015a1b6c0628a3115461d94091800b15a617545a888050e6e02b436c807511220d440d482b3019e28c455187650246056a03ac0c514622a8c3b2812300162b4c2ea889108de02b41ce86d90e064b945a88a490ff61e9c004835100ea09fc55f851308a62b340668d3f156903361ce8a31029a587c56582b31d5501d655183eb157d002e06280750bb6051c38b80cd018a176c03a81470e2e2a8c00585bd2d76176c03a81470e2e0314524800b0db61d9455f85f1031e3a6c067c3b514c101d608d80c510822b34447869f00161bc42ed82f326ca4b8c36d87210a3e155456587650a4221ac4368acf0b42286467d85690e961fec4008c69246e37d49bf963d00a602643848689005a1c9c069813925d1002e2ed80c500ea051c08d800b019b557c5184075818a1c5c3878ad680170314133811b018a01d4524813515ae1b8c9718acb0772002c24b876480170ee40628075149204d42d886e325c62b2c4208acd111e0bcc94c96170a3e2b3c55f85f10906135c10a818f2332033c06692af0ed61db408c811f101a1f843f9800b24de15ac28286430bf1031617e804f018a4904004830d07920c1c36d80730eca0fac5178ac514be2acc0918a76861b0f9418681a7834e33fa186c3e5018a490400482fd009e0c1c039832b07d609645178a5f076a0a6a183cb6f07d62b1c38a8ac4818b03141b882ff839a013c0cd819922d6100453f40c5818a013c00482ff048e2b1217fc009009e1c4456483eb15610bf6027955f04ae0dc4004807307d6334a179c2f30bb61c64449804f0012220c1f5888a85e7228417e88ab0b7a0bccb5d887885e72284179889305fa22ac94188730db61d9444596e111050bf6179871311250bce45092411156031438788a6858f0b5c19a42c385860c5418c8e68858732a418d8cc6850f1de427d428380120bf49ff426f8e2a3012123c3eb00e508fe0e6800882d701cc1a5816a845343ec7d2828323a1009628f80252446070a105ca65080e32f429f8a6a83f7082c0fd4221a37e08a489b420b8096516a0f5c249232d05c67e9911f050a05c20bbcee904e63bda0b8c20b1fa5049e8f18f41047e46fa04bc0972b2e010422740d181a23d52062c1cd26aa210402783e52166031422780df81be0662062c0c5034d03461378f970506439a062c32b025d01f6093831680e70344027807d00e659ccb4d800f05fe3daa039c0d100e601f40278171058611c4062417181a2013c03e80e4817f07ac143407d81a20734039401f803e00447de407382e201f403980d1009e05dc1108247017e5a6c0048249849209cc13590fa849342f41429166848f05c4068804f0656090e00e8cfe844305dc0b880d104420cac67f804701a259cc027422180fa01cc213417782e201f403980d1009e0a5c1958249017f02fc5c88bf90822368a0b8c0d1009e45ac06883e502e20cac462417181a204be12c804e824f0c44196833081bf0114a0f8fbc80fb034403e8fc1025e013a03ec1bf01a101ce06887db00e601f40e680d080fb) (ReplayFast.packedGroup 6 0x460a018d1df21e619fc17d81010d6608bc01886cf14d900c6018802505f633fc01d846b226d00ee17d88c521e608bc8ef8101005e0c7424a849f23b21864024837108f900c617d88c519fe43cc11791df0d660404012833b23be04041708a59055a47440329094804b43cc7f98031004a460c67f82af00763d0411780a123be1404359916b16821e743cc924b101e17aca5e40a19fe6009401d8f4121e600c467f80a1034a460c11780530eea1e6c3588b4080a72f440f691e31d92476201dc025230600c4879803b00a607c4028805f226e08641a1877f0eea074c01e8cff014209347de41f180a600ec01880250cfe452a02bc573237d014e012867f0da200ee01291831fe619fc01d91df01f21404359851915dd00ee018802523063fcc879803b226e015c10c83430efe1dd402981d383da476425d83ad0125014e0128293006100ee018803d004a460c879904d2b2e478c24a84bb0c1e08c4a6f91d9105200ec3ba820323f500960188ff321e6014c7a0803d03a60a348af872b0f1e492c943802523be07c41609137209a565c2b991e3097646fc30791d9046a00ec8fd42c1a9b6099610d821f237e41c48f141f1801215748c7402583a63fcc018828d22be1cac3c98813057619d40298f410a023a5c8f180250d3e029c34595070c5244da012c0531e8200c40e986af1fe61404146915f0e561e4c40982bb0cea19fc3458629226e1de49ef955f0049074e0298f41077e06320c0c35f1e6a49ec821405380de014a08ec70104c9014e7f9803121e63d04017805303a6002c07b91df212a06548218159051a457c04e872b0f1e1e44925925717a2478c76491d908aa18540f681f10e5a01ec08e846882b3063406ac009039a4252018cff321e63e7c462844f006203540ac8f410302425c00441818d920cd402980ef006602641659137043a0ecca6d84ff0f0a1cfc04184950ac2136c3f54159918a0354364844f21e6131c83f80930756574c1df913702a61bc419a8057058218a41668d2b23a20d248d2836f040e1e0c3d98ad9237e3cd410d83c481ab113c46290f323c6035411a8237043e46fc7a09137077e0b2ca859509066a18ec00483850aba060206ac0d523b2478c31290f30c1e3e7c22788c502b23d040778053094226ec97f87390e824a2c408837329b6194489b869f0596071a0acd1e30c4a43cc7cf8033089e23140ac82cb2a120efc19a83b9001246fc2ae85551a4a06060c08092877f20f400443b98c1e063419a92f10d3e1fda0acd0f323c63e7c01988c5226e536c3bf8775070e4bc206ad1e301aa05647a084bb075f2d1484a4387831a0dce17f800882b33e7c07790f30132231484a8445031a40d206ad0f323c6183c7cf8033237e08d406a8f4101de014c0ac904306e607bc0414373a1e646fc11a8f9f00661cec3ba966f24f63cd20acc23500660d7c0ac89b12cdd07be24a857a81ab46fc87980430976565c89b81ef06be02ae2bd904280633fcc7cf867f23be03cc28080311e8202ac8f186b70a46476406a91bf046a08ce28c8a6681ab010cac6851914ce2bbc10f80a7226e31ac25f9596815700c47a08ff31f3e477c07985010066026483f913700ae0b0406a874d0e8a08cc8ec84e3015508ce1b894aa80633fcc8ef85011f3e03cc04c867f0772478c1198619006212541b9824d259644dc10e83ae84673fcc7cf91df01e6476427e8a1109c6488c5724031a3be18640188233043a46fc89b82cb0c62549ca828599070e00341b884ad0b7d00c67f985010cfe0ebc89b82cb0a1600c21dcc60f0c4a1aac11b84a310590ede2f480088767015c160874e875f015c1608aaa874b0654821439f80420ec402c438185524a4c19080070cfa1e721b9d23d06e34a64004433ba26e0aa47e28b1a8657088c11e8311a26e1f348f142098412433a17cc2f91fad0b1e36382c682cb189c836865080fb2314222914900f901d601e809f00e904c60988165009a234a025c04b21c90c1e27980490881003e17f8307034a003c0509673031a2312183c2ff060e5a6c0c68cfe860f0a5c17f818c85fb113c200819c829310940a442f182920d1a0bac175297d09b61368f4723d212848f6426d84da3d1425191ea84db127c13642c9a306478c35691e685133e3403b8f90850b1a1c6be840d1c3d006600c956728c64d4a13fc3fb177d09f6362833484d70b9c1dd4265814e17ba12ec95f171501660398058845318ac34a4209841240cc1b090d884130d5c1aa901a81a7034c02c420385f606d614988c4835736042068e22832f1a8c3549104831b09740538fb481cb0acc38983f681671a7c9fe870f0166557c42f40b38d3e4ff43878153031a1c5c72e875f0f9e002c03c80e5185a02cc66c84471cc903963af815f004607040cb8779016e0694072418d8e2e1a7c9fe870f02a6002c0c68c2d03824d549c48e6b0f9e065c0da418d8406174434f93fd0e1e06ac73292290f9e01e42d781351c46103c8cc87690ed61edc95c934b0319080e34f93fd0e1e06ac73292290f9e04d426d82031c4646643b4876b2ada4ae47358949022e1a7c9fe90290339080e0c78e22835714fc09a80c903ca388a0c9c7790ebe591421540e5880203920c6c70f0e2e371a0c4d1631e2212848b241398632002a06dc2f104fd03467d38fa30d423e9205fc27d1cc6)) (q (ReplayFast.packedGroup 6 0x1834a6f88110f3e2d0c7f98027027e0092043c00d00e20a3c7cf80432306021c3bf8745012e3fcc07880990069025e021800d00e2021c945879923060aa48df8041002219fc02d88b123a210c418f951d0591021e8c18629237e00443dd94db23a222c47f94071aaca0032021d095001a010c145823f0319010e021915e806b00d40064043a12a00242ef80711e82010c0054071801a425411f818d05223e7c04d8675002201c489b8629056a2e4c5e78ff30f1e016c4b89287167a4744100836b237d01c6006800903963fba021c00d212a08fc0c682911f3e014407791371fe60b542e38043035a03aa031c3e500190146008800d05221fe404d8f9e8023004484a4035815202bc01a84db296e4762008c0111fe601c405083bf031a00340298f9f0516457c03191df012e029c02840638e561e443a480990a0203cc05480011371014603880a1077e06340088ff3001a0a2c8af872b0f1e4a1c15d80530cfe02ac028805f226e18a4103836500c60d4c8f183cf0441018eaaf808700c502ae8a4819c812f0efc19a86c90012478c2ae8097168a0882050c071001a028405580b10516457a058c00d00e200447f980a101563d047cf872b0f221d244ad40ab831a08fc0ec81fb0c36049a050c159052101c600695f3230600340388f41014246fc11d93ad23c5028600680711e8207e400680111fe6460c7cf80f100e23d04ab2867f0c36478c164942d226e017c042cb3d212901c60088ff323063e7c0788297001a08e411e8223237e478c89b861b0c62194c0fa91d10b32004402781bb0cbd004600680571e820214008918306560a5a008c00d00ae3d0404280710ece44dc11391bf001a07640c68f410ece44dc02a80371f3e004414e82cf05b2457c8e886750136093c3c79287040e0d941b791a528b24392008c00d0c363d043b3913700aa3e7c01680a122be19d404d82b5054e0042050c49b0515004630d95d520861d9c89b81d501424394008834a8143457c8d29151021a094c4a996b080e3015c7a0800d010a3e7c01691e3024e08ac89b82d503ee163471382f522be17ec8e891a522a2075c33a809b2baa0ae4546825312a6410c03887290f1d02160429183070e0a42042c23d00ff34848f14057801a0104adc955f0011014e1df8031831a0a42012c2e118d500368798025006200340298f4100b6015c462844f077e028c167804301d1015e80591e3043e08d402b913680a708dc117821d014100360128031001a33fc462909500a63d048b5805b010a0b948e8807f226e18a48c190f30ef225748ec861503da1dcc3bd928b10221eec8df817b0296125426394df23c5014e03f9137001a06d40294085804a0034a678cfe80ff0094006912b19fd014e00688c5230600c48798b1b24fa014a006c0250162113c01b832f001900de314862500fd00360588f9f015600c401290f3001a478c3648767072644dc8df80370efe1dd4a6081ed06be47646369042806f46fc012808521e5003601b8f4121e62f443bd88110c1e0094058844f014602ac018800902221a7c2aa88410aba194407484a1001a4c848ec4111809e02ac19a40b1815600dc7a08031004a43cc058804f00a60a343b9915f064a44dc304804380860cd2058c373038e0024420855508b502ae01282d9228d00ee2798049099900de0128037237e019401d805880871554004403b877e009402d80310d3e00ec8f1900b04ce0cd201dc67f016100de1df8031004a43cc56e818d208600dc01d869f066a0b54167913722be113c19290710ee64bc48f1403ba1e6009456e9043006e0efc0c68031075e125426391e30c1e18945434031804a43cc33f91df00623d0402d803b022205fc1df8add0156063482191e30d6e00dc307862525e21dec4088651092a1274047804323b105fe01280311e8200ec46291771f6d04468798111230633fc1188219062104468798add0156478c10f913703ba0b54a8983790736533c22740ab80b61324055844f007a26841db40ab80b6028c1678bd72bbe0024914817f012500ee01290f3237e00ec1168235043602868c1807fa3c61d9c89b403b804a00c47a091bf21e601fc82180370142028c0558111034a00ea088c0311e8200943e6913721e61dcc94592df1b3902ae01280311e8246fc032867f01550286879807f208600dc01280311e8246fc032867f014202ae35b8058814333fc1df80a10ee6063401d407fa37e00940188f4100b643cc01f807f23c602ac3b9811119fe0efc047818d09824462088c0311e82009403291df0222460c359805882230efc1678073066902ae03f91e300623d0401291bf00ca477c879928b01421f3489b92df23a20b9402c80730d66460c1df83348143497c945802522be33fc1df8767226e0634922407f804a00c47a091bf00ca477c355805880cb016c8798f3506be004c821803f0222009c03a844e807746fc87981ed25e207a48ec91e306be13040554031804a43cc037802f0062460c01d807f0ece019489b91bf062e02840c081e8814343cc01287732516021696f82bc80ff477c33f91e30d6e183c5454065807600c48c191df004a43cc33f8767226e019403f915e80cb0874027802f00ca054ca63407f851a028c16793d300460022032c2b529d61e1439f867500aa021403f852d0a8a2b4201dc03102b2) (q (ReplayFast.packedGroup 6 0x29c00b819b033a0f9403e92bc80671a9c201827e80630fac38a8e1e805f0a5467f801d0319009602c8715078e016200ec2ff00260a542278cff001200742218445037e06540f5829b004a0a0c1b186e90db200b402c826f0e2a56cc1ef95c6805b0d741ad901d04e64042012c29519fe0074222829b088607ac0df81c90026029c0398ea317c203ac1da80dd02e1007653f829480230d3c1ad8263216d00360068a9520750036006901906ae4352006c361287d000e1e883368003002c004800d0006460c00091e72abe00447f980f501e23d0484a8f9f007a177c0ca801d0d3e1b0c42092e323c609e41998935011a476402f805d0c1a44dc49282a50de21bd421a86ef237e0e0c8e8401d803a00447f99095001a177caaf8003230603c47cf80f51e8200f4006800123ce1a5411486230c6e18cc8f1913700ba1c8c11286bf011a1e1c24a84bb102247643068650803b000c8c180111fe603d47a0955f2452024a008c01103824252008c00d0002479c288800325ee42d467f8297013e42542ef8d970c6640c434a400d8006460c8ef80ff01f204047cf8ff31e820024aaf8fb68007035400091e7004a3fcc0068f41003a000c8f1400d8002479c0128ff305ba00347cf80fd2142477a001c0251fe600048f390a5004a3fcc02d8003226e189c008800123ce0b740c6800d1f3e42544b8802d21e6113c019860f25e228343bd8811066a1a7c3288009092a0714049402d8082022c0be85e10011004600091e7004a3fcc16e800d1f3e000c89b8011066a43cc36386c5049a477c8f1800906e203f411086211e8242540bd8060804b00347cf80f301de477c7a089950002479c363844f05a20cd2006d095001a3d04012818d000644dc8df822700aa00048f3908b22be0a44879802d23c600bc7f9897123a20ac41b581ff0efe1dd405e835f074900be7ff80f723b23b248ef40258002479c01286c50c56047419a4025801a3d0401890f3005e425400091e72116457c001913723c608ac0168035003e00940ca869f2086071c14e88210efe1dd4b3783590696469201ac00d1e82000c89b800123ce136c12681c703060a747f9811901ee13cc8ef402d84562f443b9928b1066208415f8ff2804b000c89b800d1e8208ac84a800123ce422c8af802523be1b1c0168bd10ee61dec41988111fe62cd424a8bd2805b00048f39095001a3d0401291df0d8e000c89b81c703060a747f98e99092a01e42b38027aabe0082012c00123ce422c8af8003226e03dc2518ff312e2474415888210f0e204459a90f3008e0a42006d095000600048f3800d0d3e1b140048841004a4b8c5a2402580a6478c8df86f523c608848df91370c4e00f400091e72116457c879860f023e25c4266802723a1003684a8003226e0634004800123ce422c8af8291001a00949708b44804b43cc00091e7237e00b48e88433004a0dac7f9801d00ca0f0c8f1402d8002479c16d8334804f46fc87982b1004a0dac7f9820100ca538a012d0f3237e086c0c092e6803b0b7413e40118002479c10f83350d8a478a006c29121e600048f3908b22be1b1c0068ff30022024c1d691d904ca3ffa008c4c70976478c80091d8801b016c16e851128c5000e06a800300020b1c8f340038002479c4438f410c6e477c07b858d1fe50006001800b2306000400e91df001a19fc07f80f902020c3c2498f9f1fe63d0484a809f008e016c21d80250d9e078419e81c101ce4e0a001c00100c60632000c01d23be004400680031f3e009c00080ff01fa460c7a09095051600dc020805b167a25c48af95b9011e46fc8e886750136170c0b682b9049e171c3c79137250e539a000c027001a00b47a08041000244dc01a8fef2b2e460c2c685c305aa0d34ae64001801a00b47a08041004e000c7cf801d23be0044000828b22be56e415a832514b21d0c05780a7067a136c105400180063e7c00e91df0022460c35982a906421e743cd92870e8a0d0c0008b30805b000c7cf801d23be0044006802d008644dc02891830d660c741c08495093e136c93091d880a30034145805122bd010e0138011006a460c16a858d14b218ec344801d002219fc28a8a66806b009c001801105f60a5c63b82e114b20ab48e881af2129009e0018f9f003a477c008867f1fe614040798232800700748ef8011001a0a44147918322be1acc0018ff301f2534a001c00300ae3d02001c00d0522460c147915f054600748ef86b30022040493283210006001c3ce873d0106128c03f401d801a00747a080432306002c07d95f31f3d007606a801c804b013c02081db00ea027c023956f2cc65314a51841d037e077a00ec027226e007402d8043230600948af82a30cea0a5c0068041002219fc827900b092a12ec8f182c923b218340b2824509b6011a013c00d03b6010c0128297003a01d402d8041230600447f795970ae6170c09f84b3237e57c4635859b05d60e3c8e891510862326200ec043004a457c0068041230600447f9809d003a44dcacb806b092a12ec8f191d90c1a537c413925f2aca2cfa00ecff322be19d4008800d0c5200745c940258086460c008800d00e20a3c7cf8025226e18a404380271fe6431407880990efe1d1401a402780b60212012c00d051e3e7c02080432306004433f805f1fde565c03585c3092a12ec8f182c923b2) (ReplayFast.packedGroup 6 0x4660088e648223004472f410d802236fa080c0111cc503fe0088b8681fb004465340fb8022386a07cc011184903de0088e6081e7004470e40f180222e22075c0111ccd03a60088cac81cf00445e040df80222e1206ec011171d03660088b2281af004471140d580223262069c0111b5d030e0088df0817f004470c40bd80222dca059c0111c3d02c600883d6815f00446e040ab80221092054c011084102860088d6c813f0044616409d802230a204dc011185502660088c0c812f0044613409180223052047c01117f502360088b08811700447384087802239ba042c0111cd1020e0088e20810300446fe407fa5c60204053807d1082498403f408180fa155436a407f808e1554aaf8595012601aa03ed2e30c3615549b294ad0cd101d60538e7280e31a342c8406b8022109427a826c803b007428c4069852a0a3427c4065808e01ec0054061802205da02fc0430db6017c0ce941f04be020202fc013030a1c0437d819b02ea067202ec1b904d6097a02ac5e3008d01467a48f3f07b63c5a027c0110165011e023871700e2013c02387131d1a48cc028404f809e017c023805906362a92027c047009e0154028404f809e0194023806100ba046c36d87ae80cb011c032805f008e0c6c005405f808e017c0238069009e01ac61b4069808e01c40348047000a1c5c03182ef00b101c6023806b82360142034c7171c55019602880638236009a030c04700ba013c08d878a80bf0704028405d80a2011a02ac0470236070438b8c36809f1c5c023c011008e393402a804f0db61362023c0111b7600444e68055009e001426c8acb00ae010c6bb8047267e2e0a02bc01102a23a8c45d40478022015402784d9000a015c4e6816900a637e402384131595015e0088e17002201540028c211596013c4e684d9081e1b6c72688f7299a011c7518e49109a010c6bb405580222b2c008805f00ae392402e80472abe2e0c02a8c21026a05cc0308d770086017402b805f0b7a34f2030c0c927721a24931405f8022015c02e80472abe2e0c02a8c21026a394c565817318b21d6c9f38ca280bb0044aaf8b8300aa308409a8acb1c2e063c8cc840f0ed21dac3db92b900be394402e86db1c9a16946dd8f0b2695017e008955f1706015461081352d82155472985e10dc6163c13a405d80221f3a02bc01100ae210472880110a9a4d94059405780222b2c02a8c21008e032442080bf2abe2e0c728813503ca385a02ad6bd002202240598e5080a7055c4ce955d01b20da2028c719009f38a40088e4f00120f9c6e640478022392c0238e7f02361c5c740404780221c64725404384b6489c05388c504b6029c1494041802207445db403780260d8a01ac2e319fd00b6016835506c2087ca4d87ed201d00b6823835506c2417c3f69002804b00441e7401fa08233fa002c01127fa001401b801308ee10ac36d82870af60134b5a801a800b001400f8717080d007e38c80058022007c9fe86db1406004400293fd0b82007c01a80130db20d4432d81a9091200b4ace93cf1036195445f845d0ac6132a00fc011000a277c72c93fd0082007c0de8b8b004a1b640998042803f0044020800527fa277c00f81990336011409086d90746010e1208350808300446148041171604d400293fd1cb2009600889df0db21b6c733802506a217640aa81a88083004400293fd0b82277c01286d906a2010432d81a9091200b40bd856328d9010600886d906a2196c0d484891e5617342118679068e0034af9819e807b0044614884b171500162b38e1100224ff401b802500d200f40e180410c2e199c31780130752010c93d87010dfe0014a0a8011295e49fc023821322520874871404782ce04a4090837c800b004403493fd0faa0e5c0a68149000a11ba021c209068e082438086ff07160bc2020c0131c22078c36c86db075201040ce80b90d05010615b8090807b004401e8069004a4ff4004846f0386159c0208e11066a0b4c00292191e5619e41a391ab06aa43da020c01100264ff41b18011007a01a401293fd0c6e0104021813702724634354918a8087004423780690012024c00283f1039e0bd4182916f230e3c841ec80cc80830044471809324fe0a2438c82b2807b185c96540058022024c061820d000a008438f8288806f0044004803707da009201bc011003f007c0124035802206da016c011004a007c36d802c803f004400f8008805b004437d80130e02121c00d837b005a02e405a838d002a0f0426884230cf200c64ca9429001900b6243802d2df605bc0cf402d890e06740878130803f00c41304011803e013c008916b212d007e00f83e5009e33fc2228a7e803f00440e683e5028204bcaeb82cd01ad007605193d2802f3ff43548ff880230f940d383e5001200443d2802d0026013c0ce916b0332007400f8445088605ac1248283050233bc36c83a907bd004602780170022066c8b5801d05061b6c12b80de8023013c053803508e201cc016800924f6004414d843f06ea0a041244035814e013c12c844e802f065422781c9009e005c0d2402d809e00d401681a522d6066c0ce81c9002f507c36d8016805b013c1f281f3009e0f94227847507ca00bc0278009089e00d40cc84450886007c14d816b03d60d2c01680d304de103c6674035809e0a641214017809e09640d2916b0652)))) (q (q (ReplayFast.packedGroup 6 0x97c01480ab10e900a60cc80c501521bb436f857900cd00660cc81170336029402e800502da114c0bf86dd00e607142ec85a30aea1fec40086550f4e21743ab881b005207244019655021e00f40d986e3018a03041fa870d085a19fc04086cd00320becb7a8cb5020900a600286dd038a066408b845302fe176402e85a30aea1fec42e85690c3e17ec0cd8045024205b4092836901c21b8c03a809d02b2063c3868a790cfe03dc3658029091e02ac28e816b2012335406d4075818a014c07183f501ee563c0be405d82a20174032c00508a60e2430b8fe906a21b7c8b8863102d638440728093016206ec79986c90e690176002816d0016114c0bf80870bae054403a819d016a02e403280a707221b3436e861f0d22071457b81190b3e017409d809e80cb0294002800b00e6114c0bf80870bae05440be81ab01461b740e2816b0b3e4cfc0328a4f0392027c029818c814702e405a80a502a2021c002845302fe0d4436f80a305f605ac032809f1c0e3c0406e40a382a2021c00286cd0daa1a3431a86330abe046496388d10746027a03ac005001601cc043845302fe045c95b931f038a45c406e9655103a4ae469b816a80cb029400580c7060a25aa030c53d0bae0c2a01dc0d901fa0d140734039835a06a2000c149000100ae36d804e803f1344023400180ca00e405196a3000200ec0158047003e01d4b0e403bac8e028a000c06501465a8c01c800b000200ec279830705f203d403040a38526019203ac557001100e60da80652d46591c01c406580160c0c14b803f81460692000c03f000209a48b58f0e80c3000413b82692c3a3c3a025c559008d00fe189803f0012012c030875f008e01e4013406189861334aaf80450042057c03c94d12452011a025c03f001203d4189830f00720aac7f68ff10bbe1284023875f2b0a134409381010902557c0e080210136226c041403f81ea0c3c01c824d0986002400e855d2abe0224023902929a201e403a8fed08be03c2016cedd21261284847402b9e3a3b2c8c04025a5c60182001c009000a01cc1f680250016029c1f38013000e53bc02f8291051a00bc00180a900120fb400283e7000e017c36d83f902d2005438c8b7d003638c471e80770055000e0018005001201cc1f6802507ce001c02f80130db60a34148802f032a029c19f83f9001a02e405a83470e32053c1cc801b1c6238f45be80cd0057227c02340258012001403983ed07ce001c02183cc800f1c4c38c8e4480070024002807307da1a7c19f83f9042e000c00380250335001e004800500e60fb41f38003000e00ac19f802d02860a440cf402d800a002403983e7000e000c01594ef067e00b401f80651dbe0ddc76c835527023b4201fc005001201cc1f6802d000e004c33085c12702017c36d86d9051a0114017963f2b160d42016c00700060024002807307ce00ac1e586db072900ae37583f9000a49a402394ef001601ec76d80930d0600fc3c040078336000c004800500e60f9c1f6869f067e0fe410b802505220a345db8007213a416c1bb8355210d001e053836500e61a7c0588145005a19c40a1816702f2001c02586c90d8a00ac1bf838306ee055c768905702160474256905482af0d543098ed920be248c844402b9dbe414c84f802b0c26248c8324143a8720ddc82983612019012e82c909b06aa0ddc842402da0de41241bb835520d1001e3058365242a20c441a928b24be492c1288007005a012c5e8905306fe411a025ced306fe3b7a016c2052442087c768402586ca41d483c837706fe41cc82e835706aa4014825804b051e265483d906720fa3b5c338860b0e4a0812001c005067e0fe410b800320ea41e40ab80430151000e0018009000a01cc1f682912702067a001c009000a01cc1f3833f042e050c0538003004a53bc19b8701005a02a48294143a0960d841aa90050fda41ca012c073066e000c0f3802500861714107821102861ba42cd411d8c2213843e883408073133c01c804680ff073402c407d8b76011a03ac11d00f2037a00ec01d00d74b8c023401d892a463c03e840b011201fc02396170aaa210400e893300d5007600e807d081601d436283a080ff0074b0b80750aaa210424385bb2c1255c426980491189007603e840b0aaa022400e407d8aaa4a6403a844f0aaa210403e89350092121c5b54061aabe018203ec5550bc2163c6939609008e01d467f80a700d61b1428a40758112557c03f807d0aaa210494c807524521884ac38047270601aa008c0110361073600882608007004400141cb80220a120e4c01104b9071e00882c2815b004405640e5802203920d5c011035507160088d488387004429541bf80220aca0ddc01104f506de0088408835b004435c41a980220c9a0d3c01111ed06360088914830f004433c4033802200ca0c2c0110d79060e00886f883030044349417f8022061a0bec0112a2d05ee0088f7882ef00446bd4175802234320b9c0111eb905c60088fc682df00445d1416d802254d20b5c0111a05059e008934e8057004401541658022360a0acc0112be9055e00883d082ab00444f141518022279a0a5c01113bd0526008818c8283004419a413f8022071a09cc01103a104de0088ca48267004472a4131802236f2097c011184504a60088e5c824f004472d411f8022396208ec0111599) (q (ReplayFast.packedGroup 6 0xb3c1668033002d0126006800300860004020802b809200acb1f401b80ba0b440068003002a4a24227804300021a542fd802b00350176001800d00ae5aec0218001008e018c0558039025a0172031c00d0006010c00a869a80bb47cc35a91f480b741e476f80f51f6501561798ee9061a42fa006c61d03de0674024800c80a301243bc8068802f034400b812d01de3d32026d28909ba0d9c462404b814e0002022c043000100be79c84a12395006603980191b26003c3bc84fb00e2003c3bc819d001e1de4017801303de0134020804b00ca019c0a08255059e0b3416583bb008a01b41b440458272066a017cd93005d007600e8000807f033c014403d8daa0002014c6cd00010086010800a8047009c00140218006009c001802926ca00fc00a8029004602fc010845f0db603ca010c021007a030c01486eb01aa16f401f8015003a00040228091026a16bc1f187df0e6e496c06940459f620534287403f8a3e00a401080d500ee03ec01f8043000205bc18c96e92d7a024201fc0fb005216f4011803d01861bac01084e501121ec404840238042035403b80031082000418c800f0ef2008c0488135007e01042a6852901f500fe00193650051009e08d802680230044000403d807a00fc0448002807f00fc0488365030e000c01f803d0042210400e800b00d602fc07d80c9042900fe008803d804e00f40148083012100f6001800b00021c5c0149365004206841b2818700ba1b6c05f80f3007a03ec00a80791966034a01ec0c90b064df4b2f4029800600a406b803d009e000201ec02101120074035809101f61bcc00540298006013c08d8000804300c401040278e2e0002010c0030042018c05e40218e2e02f2006c77906d9000600180270002003401481c102be008cb5d8d272d7a4d5408b80a50b2601f428f81b300f2030408181910ea61d547578655257222e46fd8ea1058a11dc286803f027e3852000c0030002049c014815f022e557c01081c100b2003402280792d7a4d54045803d010a01442c48160808b01f42f240018052008c0af80452abe07040aa8477016e01fc1de800100b6489402a4083ad7a000a028c53900a102062d0816280eb17640d14073801e0bb200dc049003501c6007832280d3125423c40478972011a033c4bb008d0196255804680c3196c0234057896e011a029c489008d01462d78338805300a4006c00d028d00a60188029004204d402980510006020c0bd818f2a461da43db80570db6021402e81272bf20404914804702ba016202ec00f0325015e014802100a2022c029813527ce03a2029c75b01da014c150802080a70144014808302f6548a028c0290006557c010817b00a200a400185db028e557c010848b0ed64ae402986db00b23f840e382ee80a700a4001955f0042176c0a3805905de0c5466640518e26391c36d8e3f25020162014c0290db6312c04d8719028e0a840108c1d02f601641d883e7179204f418a8c5e8087157402340418aae011a01ec39f030900c6aaf80028053314c389809a801f003c001401b89e611fa00cd365000500562a880468023046c001400d8bb6000a004c2fb014e05dc0844007a5722f649c3815a800b46a479484a12359000e00380050016004c039804300061b6c004805f014a1b643bc80b501720d441c686e90cae00441f7800d00ae069c00c801507821c0c00d85c5012606fc1e6927f0abe1b1c038851d095e06bc422401b84be004c00583bb01820c2c17d847a802b0064003800500e61b6400983510dd200542cd87030b8a010200cc007000a01cc021800900be1b6400983510db61de41c68657001a123431a8094802b001c00480050db2004c1a886e900be02e436d85930b2e29ec0db81992df65a22006c0b9016a004c2e082412b1600541d181132852265405486d700190046003800500121b6400983510cae017c36d8779071a010c03981cb002202ac00c85c10482562c00a81130061006600280070086002400880ab0de21a7c001872110da205400986db01d6072c02f8779023e02d436c825f06a2195c1c680a50016011c0b88d0523d6458c30592148023000c002800700261b6c075800900be1de408f86d906a2195c05c80b5014a002c1d1801b008e05c400885a1143233ec40080f70eae0f5424680530d9a14740df82fb1dfd0026002807300120fac00386db0006010c0058259016603cc17e807307d60284180859f014a006405f8061269a03040e19391008d006601780bb2ce5001e00c8009000a001c123816c800f006400483e9000d006600180190a3e001401485fb0c2e187430f86d50d96002c05380690d3a00449c889651dea06e402d85c32682113a014c51f000a114c0bf800b015a14f40a582708033000c005805d00520194002805d005200f41a8816d00321c44371845302fe0e440ba806701ee1a3402886cc80cf135c34495b501964dd2028c16b02ea00a40b6800504e21a3424685530a3a011c4b894cf00f619340fe805115ea0204049812b038900f6002816d00ba00a400c871108a605fc30b86dd0c3e07142b485d9007a07240de809d02b2063c14f80f700ce05d41d080c7276a0bec3b495fd0caa202c26f962080cf029cb13403d800a114c0bf86dd038a01cc17b816a80531c440a5401980ca00140cc927b024205b400c83510722) (ReplayFast.packedGroup 5 0x9e34080008033006409b4025803204c200ec0190315006e00c812e802f14fc00040118c960002004c01901bd001e0278000800b185c03083508003004400c80030002557c00d8043011a16bc0058079025e005c296801d004a027c01385b3000a4c4c31f86f5000e1fc43aa937f001219fc01440058006010c00080170036557c046800b00f214b4002801d0fbe1d640048308804f0064097800b012e176422f80810ae100960028046803700640018001002e120c0058011003616bc09a893f0aee1bcc1ce863f0042063c44d85b502521b84196401b8032004400b80030002557c00580df1a82008200bc00500060004aaf801d002e011c010819d031e0594008811701fe16bc0c192ae802f000c021801d004900160018043003a005c00d8005004b004407c401b8032005c001801d002204ca002c0030002005c0028195004a5584aaf801d0042059400880ff02221e34a914017800a06540018001004a5584052955f001614b400b80c9004e006cb0580790fea1dc43ac810700ea03c42a58020804f006400580170192000c000852d014a557c0b996850ea2251401380de802f006405280030002010c00b802b002204ba015c5a1001614b429840178022005a012c01906cd005e00b8005032a000c0008043012e003c94c804d2ac1006eb0593112415005e00180012abe002c002800f16660a440258195008602ac01c801700363b34778836100b1006e001955f00f601e401380d8802f009479c400580060004aaf85e726aa003c0288005002e00d4599802c802f000c919935518ce0e8436f8617002d0016001923326aa5024002800f005e005e01f802b0496000c000955f1666003c91993550bce0d4463380b108f6005c239801a805f048412f847a800b000c0009355001e01442f3955f008600d4146804b166602ac01c8021033206241ee927b0009006e01e82e905ce0954025802f0612092c00580b9051e0eec0198003008a557c599801b00b6065436c81bb00b243841b09036807b012c00680410c3200f2020c04b04960102000c06b000100260048000804b0094000404780be0002021c0890001010654c8000806b1b24000402f8d860002015c68f0001006e01791ce802f0b5c01a400d80ba003400180430002005402380672512005c00d804100920b4c165811500aa00ac35a8f5f046e4422015d1f3005645a202ac70b0259012677c86a90d460b7c0cb404180360b5c16d82d1169a036c02a802b87b6008200dc001019e33fc25e882e802f003400180430002010494480170056231200bc05d0006003402b96bb00860004005804700ce4a2400d8049089e))) (q (ReplayFast.packedGroup 3 0x36004812300f24de40148cb3073a18fc19880988003002400c81c1000a023c9b286db0036002c00b80f9004e00043ad8c6910ba315c936400182a604f40004005a6ca003c00686db0036004c2de800b026a46643b4876b0056195495c801d002a0014086806f0961007650c80088037006400581c1012e060405781352332063c3b4876b00561edc95c811102ba005200cc0032466001a004c00b0012000cb5e80068013008c0188009003e007400d8135003201dc01684b1004900b6011803100121d6c07691990041007e36d800680230044b774005800a007c0298036800300ec000402b874e0002014d4110001) (q (ReplayFast.packedGroup 1 0x7040468021031e176414f80ff002a004406c40018006001c010800926ca1b6c00c800b0382006c2ec8005011e048c0068015000200cc09e84e70eb9) (ReplayFast.packedGroup 0 0x8c01880090002001c00186db01e24d9400c800b0ad2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37100 : (runProg 6 (evenMask 217) (s37100,get4 s37100 0) p37100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h63 h64 h72 h78 h84 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u125 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u118 118) 126) u128 128)
  have u122 := (R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128)
  have u111 := (R u125 (R u109 Z2320 109) 125)
  have u105 := (R u125 (R u109 Z2323 109) 125)
  have u101 := (R u125 (R u109 Z2325 109) 125)
  have u77 := (R u125 (R u109 Z2327 109) 125)
  have u121 := (R u125 (R u122 (R u113 Z2924 113) 122) 125)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u117 := (R u126 (R u125 (R u109 Z3139 109) 125) 126)
  have u93 := (R u126 (R u125 (R u109 Z3141 109) 125) 126)
  have good : Claims4 f s37100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R Z7173 u16 16),(R u1 Z3 1)⟩,⟨Z958,Z4626,Z958,Z958⟩,⟨(R u63 Z1581 63),(R Z5240 u90 90),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2513 113),Z5669,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z163,(R (R Z3998 u72 72) u90 90),(R (R Z7344 u16 16) u94 94),Z163⟩,⟨Z1111,(R Z4807 u72 72),Z1111,Z1111⟩,⟨Z1784,(R (R Z5342 u84 84) u90 90),Z1784,Z1784⟩,⟨(R u63 Z2795 63),Z5798,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z372,Z4232,(R Z7475 u118 118),Z372⟩,⟨Z1204,Z4922,Z1204,Z1204⟩,⟨Z2006,Z5450,Z2006,Z2006⟩,⟨(R u122 Z3093 122),(R Z6797 u94 94),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z611,(R Z4442 u90 90),(R Z7655 u94 94),Z611⟩,⟨Z1392,(R Z5009 u93 93),Z1392,Z1392⟩,⟨(R u43 Z2212 43),Z5548,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3501,Z6940,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7206 u94 94),(R u65 Z29 65)⟩,⟨Z994,Z4709,Z994,Z994⟩,⟨(R (R Z1620 u93 93) u127 127),Z5268,(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨(R u113 Z2558 113),(R Z5713 u93 93),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4031 u72 72),(R Z7377 u16 16),(R u65 Z226 65)⟩,⟨Z1150,(R (R (R Z4827 u72 72) u90 90) u93 93),Z1150,Z1150⟩,⟨Z1853,(R (R Z5370 u84 84) u93 93),Z1853,Z1853⟩,⟨Z2841,Z5832,Z2841,Z2841⟩⟩,⟨⟨Z474,(R Z4294 u84 84),(R Z7513 u94 94),Z474⟩,⟨Z1224,(R (R Z4941 u84 84) u93 93),Z1224,Z1224⟩,⟨Z2050,Z5470,Z2050,Z2050⟩,⟨(R u64 (R Z3290 u62 62) 64),Z6823,(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z724,Z4490,(R Z7697 u94 94),Z724⟩,⟨Z1415,Z5033,Z1415,Z1415⟩,⟨(R u43 Z2244 43),Z5581,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3553,(R Z7006 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R Z7260 u94 94),(R u65 Z64 65)⟩,⟨Z1014,(R (R Z4768 u72 72) u84 84),Z1014,Z1014⟩,⟨Z1657,Z5288,Z1657,Z1657⟩,⟨Z2637,(R Z5740 u93 93),Z2637,Z2637⟩⟩,⟨⟨Z300,Z4076,(R Z7419 u118 118),Z300⟩,⟨Z1167,(R (R Z4850 u72 72) u93 93),Z1167,Z1167⟩,⟨Z1879,(R Z5399 u84 84),Z1879,Z1879⟩,⟨(R u64 Z2860 64),Z6735,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4351,(R Z7557 u118 118),(R u107 Z545 107)⟩,⟨Z1278,Z4960,Z1278,Z1278⟩,⟨Z2066,Z5494,Z2066,Z2066⟩,⟨Z3359,(R (R Z6852 u94 94) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z807 78),(R Z4536 u93 93),(R Z7738 u94 94),(R u78 Z807 78)⟩,⟨Z1433,(R Z5198 u84 84),Z1433,Z1433⟩,⟨(R u107 Z2276 107),(R Z5611 u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3613,Z7082,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R Z7310 u16 16),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z4789 u72 72) u84 84),Z1095,Z1095⟩,⟨Z1746,(R Z5320 u84 84),Z1746,Z1746⟩,⟨Z2671,Z5769,Z2671,Z2671⟩⟩,⟨⟨Z345,Z4112,Z7445,Z345⟩,⟨Z1186,(R Z4872 u72 72),Z1186,Z1186⟩,⟨Z1955,Z5427,Z1955,Z1955⟩,⟨Z2999,(R Z6772 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z589,Z4392,(R Z7602 u94 94),Z589⟩,⟨Z1324,(R Z4985 u90 90),Z1324,Z1324⟩,⟨(R Z2098 u72 72),(R Z5521 u93 93),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z3436,Z6886,Z3436,Z3436⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R Z7784 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1489 u61 61),Z5218,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z5634 u90 90),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨Z3670,Z7125,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7178 u16 16),(R u1 Z9 1)⟩,⟨Z979,Z4636,Z979,Z979⟩,⟨(R u63 Z1585 63),(R Z5244 u90 90),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2522,Z5689,Z2522,Z2522⟩⟩,⟨⟨Z182,(R (R Z4006 u72 72) u93 93),(R Z7350 u16 16),Z182⟩,⟨Z1115,(R (R Z4813 u72 72) u90 90),Z1115,Z1115⟩,⟨(R u107 Z1818 107),(R (R Z5347 u84 84) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u63 Z2807 63),Z5807,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z378 u16 16),Z4240,(R Z7483 u118 118),(R Z378 u16 16)⟩,⟨Z1211,Z4927,Z1211,Z1211⟩,⟨(R Z2020 u47 47),(R Z5456 u93 93),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z6802 u118 118),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z615,(R Z4452 u90 90),(R Z7663 u118 118),Z615⟩,⟨Z1397,Z5015,Z1397,Z1397⟩,⟨(R u43 Z2223 43),Z5556,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3512,(R Z6962 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7228,(R u65 Z34 65)⟩,⟨Z998,(R Z4736 u72 72),Z998,Z998⟩,⟨Z1625,Z5272,Z1625,Z1625⟩,⟨(R u49 Z2588 49),(R Z5720 u93 93),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4036 u72 72),(R Z7402 u94 94),(R Z268 u14 14)⟩,⟨Z1155,(R (R Z4831 u72 72) u90 90),Z1155,Z1155⟩,⟨Z1863,(R Z5376 u84 84),Z1863,Z1863⟩,⟨(R u64 Z2845 64),Z5844,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4314,Z7525,(R u78 Z496 78)⟩,⟨Z1231,(R Z4946 u84 84),Z1231,Z1231⟩,⟨Z2054,Z5476,Z2054,Z2054⟩,⟨Z3321,Z6831,Z3321,Z3321⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4500,Z7705,(R (R Z749 u16 16) u47 47)⟩,⟨Z1421,Z5039,Z1421,Z1421⟩,⟨(R u43 Z2248 43),(R Z5593 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3574,(R Z7023 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7294 u16 16),(R u65 Z68 65)⟩,⟨Z1056,(R Z4774 u72 72),Z1056,Z1056⟩,⟨(R (R Z1673 u94 94) u128 128),Z5298,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2646,Z5753,Z2646,Z2646⟩⟩,⟨⟨Z309,Z4084,Z7426,Z309⟩,⟨Z1174,(R (R Z4856 u72 72) u93 93),Z1174,Z1174⟩,⟨Z1883,(R Z5408 u84 84),Z1883,Z1883⟩,⟨Z2885,Z6745,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z554 107),Z4358,Z7570,(R u107 Z554 107)⟩,⟨(R (R Z1304 u90 90) u121 121),(R Z4966 u90 90),(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,⟨Z2072,Z5500,Z2072,Z2072⟩,⟨Z3378,Z6858,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z815 78),(R Z4544 u93 93),(R Z7759 u118 118),(R u78 Z815 78)⟩,⟨Z1446,(R Z5204 u84 84),Z1446,Z1446⟩,⟨(R u45 Z2299 45),(R Z5617 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3617,Z7095,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R Z7321 u16 16),(R u65 Z128 65)⟩,⟨Z1099,(R (R Z4793 u72 72) u84 84),Z1099,Z1099⟩,⟨Z1755,(R Z5324 u84 84),Z1755,Z1755⟩,⟨(R Z2678 u84 84),Z5775,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z349 u72 72),Z4206,Z7450,(R Z349 u72 72)⟩,⟨Z1190,(R Z4879 u72 72),Z1190,Z1190⟩,⟨Z1962,(R Z5433 u90 90),Z1962,Z1962⟩,⟨(R u107 Z3033 107),Z6780,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z593,Z4402,Z7624,Z593⟩,⟨Z1362,Z4992,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5528,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3462,(R Z6917 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z904,Z4580,Z7797,Z904⟩,⟨Z1521,(R Z5224 u93 93),Z1521,Z1521⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z5640 u90 90),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨Z3675,Z7134,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7189,(R u65 Z21 65)⟩,⟨(R Z984 u84 84),Z4660,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1589,Z5254,Z1589,Z1589⟩,⟨(R u49 Z2528 49),Z5698,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4010 u72 72),(R (R Z7364 u16 16) u94 94),(R Z191 u84 84)⟩,⟨Z1133,(R Z4817 u72 72),Z1133,Z1133⟩,⟨(R u107 Z1830 107),(R Z5353 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2823,Z5818,Z2823,Z2823⟩⟩,⟨⟨(R u65 Z440 65),(R Z4256 u84 84),Z7496,(R u65 Z440 65)⟩,⟨Z1216,Z4931,Z1216,Z1216⟩,⟨Z2032,(R Z5460 u93 93),Z2032,Z2032⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6810,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4460 u90 90),Z7679,(R u45 Z637 45)⟩,⟨Z1407,Z5022,Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z5563,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3524,(R Z6978 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,Z7240,(R u1 Z39 1)⟩,⟨Z1002,(R Z4741 u72 72),Z1002,Z1002⟩,⟨Z1630,Z5278,Z1630,Z1630⟩,⟨(R u113 Z2605 113),(R Z5727 u93 93),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4056,(R Z7407 u118 118),(R Z272 u14 14)⟩,⟨Z1159,(R (R Z4835 u72 72) u90 90),Z1159,Z1159⟩,⟨Z1869,(R Z5383 u84 84),Z1869,Z1869⟩,⟨(R u64 Z2849 64),Z5863,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4328 u93 93),(R Z7532 u94 94),(R Z509 u90 90)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4952,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2058,Z5482,Z2058,Z2058⟩,⟨Z3328,Z6841,Z3328,Z3328⟩⟩,⟨⟨Z767,(R Z4520 u93 93),Z7712,Z767⟩,⟨Z1425,Z5047,Z1425,Z1425⟩,⟨(R u43 Z2252 43),(R (R Z5600 u90 90) u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3582,(R (R Z7059 u16 16) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R (R Z7298 u16 16) u94 94),Z88⟩,⟨Z1067,(R Z4779 u72 72),Z1067,Z1067⟩,⟨(R (R Z1677 u94 94) u128 128),Z5304,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2651,Z5757,Z2651,Z2651⟩⟩,⟨⟨Z320,Z4096,Z7434,Z320⟩,⟨Z1178,(R Z4862 u72 72),Z1178,Z1178⟩,⟨Z1887,Z5419,Z1887,Z1887⟩,⟨(R (R Z2890 u118 118) u128 128),(R Z6764 u16 16),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z559,(R Z4378 u93 93),(R Z7584 u118 118),Z559⟩,⟨Z1309,Z4972,Z1309,Z1309⟩,⟨Z2080,(R Z5511 u90 90),Z2080,Z2080⟩,⟨Z3392,Z6864,Z3392,Z3392⟩⟩,⟨⟨(R Z828 u72 72),Z4556,(R (R Z7772 u94 94) u118 118),(R Z828 u72 72)⟩,⟨(R (R Z1461 u84 84) u90 90),Z5210,(R (R Z1461 u84 84) u90 90),(R (R Z1461 u84 84) u90 90)⟩,⟨(R u45 Z2310 45),(R Z5622 u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3635,Z7102,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z147,(R Z3974 u72 72),(R (R Z7328 u16 16) u118 118),Z147⟩,⟨Z1103,(R Z4799 u72 72),Z1103,Z1103⟩,⟨Z1770,(R Z5330 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2688 49),Z5783,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z356,Z4214,(R Z7456 u94 94),Z356⟩,⟨Z1194,(R Z4886 u72 72),Z1194,Z1194⟩,⟨Z1969,(R Z5437 u90 90),Z1969,Z1969⟩,⟨Z3052,Z6785,Z3052,Z3052⟩⟩,⟨⟨Z599,Z4412,(R Z7639 u118 118),Z599⟩,⟨Z1382,Z4999,Z1382,Z1382⟩,⟨(R Z2176 u58 58),(R Z5537 u93 93),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3467,(R Z6925 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z908,Z4600,(R Z7808 u118 118),Z908⟩,⟨(R Z1541 u62 62),Z5229,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u49 Z2495 49),(R Z5653 u93 93),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3683,(R Z7140 u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7194,(R u65 Z25 65)⟩,⟨Z990,Z4682,Z990,Z990⟩,⟨Z1603,(R Z5260 u93 93),Z1603,Z1603⟩,⟨(R u113 Z2551 113),(R Z5709 u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4022 u72 72),(R Z7370 u16 16),(R u1 Z195 1)⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z4821 u72 72),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1841,(R (R Z5363 u84 84) u93 93),Z1841,Z1841⟩,⟨(R Z2836 u117 117),Z5824,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z462,(R Z4274 u84 84),Z7506,Z462⟩,⟨Z1220,(R Z4937 u84 84),Z1220,Z1220⟩,⟨(R (R Z2046 u101 101) u111 111),Z5466,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z6814 u118 118),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4476,Z7690,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1411,Z5026,Z1411,Z1411⟩,⟨(R u107 Z2240 107),Z5573,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3545,(R Z7001 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,Z7251,(R u1 Z44 1)⟩,⟨Z1006,(R Z4745 u72 72),Z1006,Z1006⟩,⟨(R u64 Z1640 64),Z5282,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2616 113),(R Z5734 u93 93),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4066,Z7413,(R u78 Z290 78)⟩,⟨Z1163,(R Z4844 u72 72),Z1163,Z1163⟩,⟨Z1875,(R Z5387 u84 84),Z1875,Z1875⟩,⟨(R u64 Z2854 64),(R Z6722 u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4336,(R Z7536 u94 94),(R u43 Z525 43)⟩,⟨Z1254,Z4956,Z1254,Z1254⟩,⟨Z2062,Z5488,Z2062,Z2062⟩,⟨Z3351,(R Z6848 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z775 u111 111),(R Z4528 u93 93),(R Z7734 u94 94),(R Z775 u111 111)⟩,⟨Z1429,(R Z5194 u84 84),Z1429,Z1429⟩,⟨(R u107 Z2272 107),(R (R Z5605 u90 90) u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3596,Z7069,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R Z7302 u16 16),(R u1 Z101 1)⟩,⟨(R (R Z1090 u93 93) u117 117),(R (R Z4785 u72 72) u84 84),(R (R Z1090 u93 93) u117 117),(R (R Z1090 u93 93) u117 117)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5315 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2660,Z5763,Z2660,Z2660⟩⟩,⟨⟨Z341,Z4106,Z7438,Z341⟩,⟨Z1182,(R Z4868 u72 72),Z1182,Z1182⟩,⟨Z1913,Z5423,Z1913,Z1913⟩,⟨(R u126 (R u122 Z2983 122) 126),(R Z6768 u16 16),(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨Z579,Z4384,(R Z7598 u94 94),Z579⟩,⟨Z1315,Z4976,Z1315,Z1315⟩,⟨Z2087,(R Z5515 u90 90),Z2087,Z2087⟩,⟨Z3399,Z6871,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,(R (R Z7778 u94 94) u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1467,Z5214,Z1467,Z1467⟩,⟨(R u45 Z2334 45),(R Z5628 u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3653,Z7112,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z159,(R Z3983 u72 72),(R Z7335 u16 16),Z159⟩,⟨Z1107,(R Z4803 u72 72),Z1107,Z1107⟩,⟨Z1779,(R Z5335 u84 84),Z1779,Z1779⟩,⟨(R Z2755 u62 62),Z5792,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z363,Z4222,Z7463,Z363⟩,⟨Z1200,(R Z4894 u72 72),Z1200,Z1200⟩,⟨(R (R (R Z1993 u101 101) u110 110) u118 118),(R Z5443 u93 93),(R (R (R Z1993 u101 101) u110 110) u118 118),(R (R (R Z1993 u101 101) u110 110) u118 118)⟩,⟨(R u122 Z3080 122),Z6790,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z607,(R Z4430 u90 90),Z7647,Z607⟩,⟨Z1388,(R Z5005 u93 93),Z1388,Z1388⟩,⟨(R u122 Z2197 122),Z5543,(R u122 Z2197 122),(R u122 Z2197 122)⟩,⟨Z3495,Z6934,Z3495,Z3495⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4610,(R Z7843 u118 118),(R (R Z933 u84 84) u90 90)⟩,⟨Z1575,(R (R Z5236 u90 90) u93 93),Z1575,Z1575⟩,⟨(R u49 Z2505 49),Z5663,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3691,Z7147,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R Z7174 u16 16),(R u1 Z4 1)⟩,⟨Z959,Z4628,Z959,Z959⟩,⟨(R u63 Z1582 63),(R Z5241 u90 90),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2514 113),Z5676,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z164,(R (R Z3999 u72 72) u90 90),(R Z7345 u16 16),Z164⟩,⟨Z1112,(R Z4808 u72 72),Z1112,Z1112⟩,⟨(R u43 Z1789 43),(R (R Z5343 u84 84) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u63 Z2796 63),Z5799,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z375 u16 16),Z4234,Z7476,(R Z375 u16 16)⟩,⟨Z1206,Z4923,Z1206,Z1206⟩,⟨Z2015,Z5451,Z2015,Z2015⟩,⟨(R u122 Z3094 122),Z6798,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z612,(R Z4444 u90 90),(R (R Z7656 u94 94) u118 118),Z612⟩,⟨Z1393,Z5012,Z1393,Z1393⟩,⟨(R u43 Z2214 43),Z5553,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3503,(R Z6942 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,Z7215,(R u65 Z30 65)⟩,⟨Z995,Z4711,Z995,Z995⟩,⟨(R (R Z1621 u93 93) u127 127),Z5269,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨Z2575,(R Z5714 u93 93),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),(R Z4032 u72 72),Z7398,(R u65 Z232 65)⟩,⟨Z1152,(R (R Z4828 u72 72) u90 90),Z1152,Z1152⟩,⟨Z1856,(R Z5373 u84 84),Z1856,Z1856⟩,⟨(R u64 Z2842 64),Z5839,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z475,(R Z4296 u84 84),Z7514,Z475⟩,⟨Z1225,(R Z4942 u84 84),Z1225,Z1225⟩,⟨Z2051,Z5473,Z2051,Z2051⟩,⟨Z3317,Z6824,Z3317,Z3317⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4494,(R Z7699 u94 94),(R (R Z746 u16 16) u47 47)⟩,⟨Z1416,Z5036,Z1416,Z1416⟩,⟨(R u43 Z2245 43),(R (R Z5587 u90 90) u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3557,Z7011,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R (R Z7261 u94 94) u118 118),(R u65 Z65 65)⟩,⟨Z1015,(R Z4769 u72 72),Z1015,Z1015⟩,⟨Z1659,Z5289,Z1659,Z1659⟩,⟨Z2642,(R Z5743 u93 93),Z2642,Z2642⟩⟩,⟨⟨Z302,(R Z4078 u93 93),Z7423,Z302⟩,⟨Z1168,(R (R Z4853 u72 72) u93 93),Z1168,Z1168⟩,⟨Z1880,(R Z5400 u84 84),Z1880,Z1880⟩,⟨Z2872,Z6738,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z547 107),Z4352,Z7558,(R u107 Z547 107)⟩,⟨Z1279,Z4961,Z1279,Z1279⟩,⟨Z2067,Z5495,Z2067,Z2067⟩,⟨Z3372,(R Z6853 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z809,(R Z4538 u93 93),Z7742,Z809⟩,⟨Z1435,(R Z5199 u84 84),Z1435,Z1435⟩,⟨(R u107 Z2277 107),(R Z5612 u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3614,(R Z7086 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R (R Z7311 u16 16) u94 94),(R u65 Z125 65)⟩,⟨Z1096,(R (R Z4790 u72 72) u84 84),Z1096,Z1096⟩,⟨Z1748,(R Z5321 u84 84),Z1748,Z1748⟩,⟨Z2675,Z5770,Z2675,Z2675⟩⟩,⟨⟨Z346,(R Z4192 u84 84),Z7447,Z346⟩,⟨Z1187,(R Z4873 u72 72),Z1187,Z1187⟩,⟨Z1956,Z5428,Z1956,Z1956⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z6773 u16 16),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z590 u16 16),Z4394,Z7605,(R Z590 u16 16)⟩,⟨(R Z1330 u58 58),(R Z4986 u90 90),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R Z2099 u72 72),Z5522,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z3437,(R Z6892 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z883,Z4574,(R (R Z7787 u94 94) u118 118),Z883⟩,⟨(R Z1490 u61 61),Z5219,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z5635 u90 90),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨Z3671,(R Z7128 u94 94),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R (R Z7179 u16 16) u94 94),(R u1 Z18 1)⟩,⟨Z980,Z4640,Z980,Z980⟩,⟨Z1586,(R Z5247 u93 93),Z1586,Z1586⟩,⟨(R u49 Z2523 49),Z5690,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4007 u72 72) u93 93),(R (R Z7353 u16 16) u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨Z1122,(R Z4814 u72 72),Z1122,Z1122⟩,⟨(R u107 Z1819 107),(R (R Z5348 u84 84) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2810,Z5808,Z2810,Z2810⟩⟩,⟨⟨(R Z379 u16 16),Z4242,Z7491,(R Z379 u16 16)⟩,⟨Z1212,Z4928,Z1212,Z1212⟩,⟨(R Z2021 u47 47),(R Z5457 u93 93),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z6803,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨Z616,(R Z4454 u90 90),Z7673,Z616⟩,⟨Z1398,Z5016,Z1398,Z1398⟩,⟨(R u43 Z2224 43),Z5559,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3517,Z6963,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3795,(R Z7229 u94 94),Z35⟩,⟨Z999,(R Z4737 u72 72),Z999,Z999⟩,⟨Z1626,Z5273,Z1626,Z1626⟩,⟨(R u113 Z2602 113),(R Z5721 u93 93),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4039 u72 72),Z7403,(R Z269 u14 14)⟩,⟨Z1156,(R (R Z4832 u72 72) u90 90),Z1156,Z1156⟩,⟨Z1864,(R Z5377 u84 84),Z1864,Z1864⟩,⟨Z2846,Z5847,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z498 78),Z4322,Z7526,(R u78 Z498 78)⟩,⟨Z1236,(R Z4947 u84 84),Z1236,Z1236⟩,⟨Z2055,Z5477,Z2055,Z2055⟩,⟨Z3322,Z6833,Z3322,Z3322⟩⟩,⟨⟨(R Z750 u47 47),(R Z4514 u93 93),Z7706,(R Z750 u47 47)⟩,⟨Z1422,Z5042,Z1422,Z1422⟩,⟨(R u43 Z2249 43),(R Z5594 u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3575,Z7042,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R Z7295 u16 16),(R u65 Z69 65)⟩,⟨Z1063,(R Z4775 u72 72),Z1063,Z1063⟩,⟨(R (R Z1674 u94 94) u128 128),Z5299,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2647,Z5754,Z2647,Z2647⟩⟩,⟨⟨Z310,Z4090,Z7428,Z310⟩,⟨Z1175,(R Z4859 u72 72),Z1175,Z1175⟩,⟨Z1884,(R Z5409 u84 84),Z1884,Z1884⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z6755 u94 94),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4360,(R Z7574 u118 118),(R u107 Z556 107)⟩,⟨(R (R (R Z1305 u90 90) u93 93) u121 121),Z4967,(R (R (R Z1305 u90 90) u93 93) u121 121),(R (R (R Z1305 u90 90) u93 93) u121 121)⟩,⟨Z2076,Z5503,Z2076,Z2076⟩,⟨Z3382,(R Z6859 u118 118),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z816 78),Z4553,(R Z7769 u94 94),(R u78 Z816 78)⟩,⟨Z1449,(R Z5205 u84 84),Z1449,Z1449⟩,⟨(R u45 Z2301 45),(R Z5618 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3618,Z7097,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3887,(R Z7322 u16 16),(R u65 Z130 65)⟩,⟨Z1100,(R (R Z4794 u72 72) u84 84),Z1100,Z1100⟩,⟨Z1756,(R (R Z5327 u84 84) u90 90),Z1756,Z1756⟩,⟨(R Z2679 u84 84),Z5776,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z350 u72 72),Z4208,(R Z7453 u94 94),(R Z350 u72 72)⟩,⟨Z1191,(R Z4880 u72 72),Z1191,Z1191⟩,⟨Z1965,(R Z5434 u90 90),Z1965,Z1965⟩,⟨(R u107 Z3035 107),Z6781,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z594,Z4404,Z7633,Z594⟩,⟨Z1365,Z4995,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5529,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3463,(R Z6919 u16 16),Z3463,Z3463⟩⟩,⟨⟨Z905,Z4592,Z7798,Z905⟩,⟨Z1524,Z5225,Z1524,Z1524⟩,⟨(R u49 Z2490 49),(R Z5643 u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3679,(R Z7137 u94 94),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7191,(R u65 Z22 65)⟩,⟨(R Z985 u84 84),Z4664,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u63 Z1590 63),Z5255,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u49 Z2529 49),Z5699,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4011 u72 72),(R (R Z7365 u16 16) u94 94),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1142 u94 94),(R Z4818 u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1833,(R Z5358 u84 84),Z1833,Z1833⟩,⟨Z2832,Z5819,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4262 u84 84) u90 90),Z7501,(R u65 Z446 65)⟩,⟨Z1217,Z4932,Z1217,Z1217⟩,⟨Z2041,(R Z5461 u93 93),Z2041,Z2041⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6811,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4470 u93 93),(R Z7682 u118 118),(R u45 Z638 45)⟩,⟨Z1408,Z5023,Z1408,Z1408⟩,⟨(R u107 Z2230 107),Z5568,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3525,(R Z6992 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,Z7242,(R u1 Z41 1)⟩,⟨Z1003,(R Z4742 u72 72),Z1003,Z1003⟩,⟨(R u64 Z1632 64),Z5279,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2612 113),(R Z5728 u93 93),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4058 u84 84),Z7408,(R Z273 u14 14)⟩,⟨Z1160,(R (R Z4838 u72 72) u93 93),Z1160,Z1160⟩,⟨Z1870,(R Z5384 u84 84),Z1870,Z1870⟩,⟨Z2850,Z5997,Z2850,Z2850⟩⟩,⟨⟨Z512,Z4330,(R Z7533 u94 94),Z512⟩,⟨(R Z1251 u72 72),(R Z4953 u90 90),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2059,Z5483,Z2059,Z2059⟩,⟨Z3335,Z6842,Z3335,Z3335⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R Z4522 u93 93),Z7713,(R (R Z772 u77 77) u111 111)⟩,⟨Z1426,Z5048,Z1426,Z1426⟩,⟨(R u107 Z2269 107),(R (R Z5601 u90 90) u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3585,(R Z7060 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R Z7299 u16 16),(R u1 Z89 1)⟩,⟨Z1068,(R Z4780 u72 72),Z1068,Z1068⟩,⟨Z1678,Z5307,Z1678,Z1678⟩,⟨Z2653,Z5758,Z2653,Z2653⟩⟩,⟨⟨Z321,Z4100,(R Z7435 u94 94),Z321⟩,⟨Z1179,(R Z4863 u72 72),Z1179,Z1179⟩,⟨Z1888,(R Z5420 u93 93),Z1888,Z1888⟩,⟨(R Z2891 u128 128),(R Z6765 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z565,(R Z4379 u93 93),(R Z7588 u94 94),Z565⟩,⟨Z1310,Z4973,Z1310,Z1310⟩,⟨Z2081,(R Z5512 u90 90),Z2081,Z2081⟩,⟨Z3393,Z6866,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4558,(R Z7773 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z5211 u93 93),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z5625 u90 90),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3639,(R Z7103 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z154,(R Z3975 u72 72),(R Z7332 u16 16),Z154⟩,⟨Z1104,(R (R Z4800 u72 72) u90 90),Z1104,Z1104⟩,⟨Z1772,(R Z5331 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2693 49),Z5789,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z357,Z4216,(R (R Z7457 u94 94) u118 118),Z357⟩,⟨Z1197,(R Z4889 u72 72),Z1197,Z1197⟩,⟨Z1982,(R Z5438 u90 90),Z1982,Z1982⟩,⟨(R u64 Z3057 64),Z6787,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z602,(R Z4422 u90 90),(R Z7643 u94 94),Z602⟩,⟨Z1383,(R Z5002 u93 93),Z1383,Z1383⟩,⟨Z2177,(R Z5538 u93 93),Z2177,Z2177⟩,⟨Z3488,(R (R Z6928 u16 16) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4604,Z7809,(R (R Z930 u84 84) u90 90)⟩,⟨(R (R Z1545 u14 14) u62 62),Z5230,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u49 Z2497 49),(R Z5658 u93 93),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3684,(R (R Z7141 u94 94) u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7196,(R u65 Z26 65)⟩,⟨Z991,Z4684,Z991,Z991⟩,⟨Z1604,(R Z5263 u93 93),Z1604,Z1604⟩,⟨(R u113 Z2552 113),(R Z5710 u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4024 u72 72),(R Z7372 u16 16),(R u1 Z200 1)⟩,⟨(R (R Z1147 u94 94) u118 118),(R Z4822 u72 72),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1847,(R (R Z5364 u84 84) u93 93),Z1847,Z1847⟩,⟨(R (R Z2837 u117 117) u127 127),Z5825,(R (R Z2837 u117 117) u127 127),(R (R Z2837 u117 117) u127 127)⟩⟩,⟨⟨Z463,(R Z4276 u84 84),Z7507,Z463⟩,⟨Z1221,(R Z4938 u84 84),Z1221,Z1221⟩,⟨(R Z2047 u111 111),Z5467,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z3281 64),Z6819,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z4480,Z7691,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1412,Z5030,Z1412,Z1412⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z5574,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3546,(R Z7003 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R Z7257 u94 94),(R u1 Z45 1)⟩,⟨Z1007,(R Z4746 u72 72),Z1007,Z1007⟩,⟨(R u64 Z1643 64),Z5285,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2617 113),(R Z5735 u93 93),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4068,(R Z7414 u94 94),(R u78 Z291 78)⟩,⟨Z1164,(R Z4845 u72 72),Z1164,Z1164⟩,⟨Z1876,(R Z5391 u84 84),Z1876,Z1876⟩,⟨(R u64 Z2855 64),Z6725,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4346,Z7540,(R u43 Z530 43)⟩,⟨Z1255,Z4957,Z1255,Z1255⟩,⟨Z2063,Z5489,Z2063,Z2063⟩,⟨Z3352,(R Z6849 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4530 u93 93),(R Z7735 u94 94),(R (R Z776 u77 77) u111 111)⟩,⟨Z1430,(R (R Z5195 u84 84) u90 90),Z1430,Z1430⟩,⟨(R u107 Z2273 107),(R Z5608 u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3598,(R Z7073 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R (R Z7303 u16 16) u118 118),(R u65 Z115 65)⟩,⟨(R Z1091 u117 117),(R (R (R Z4786 u72 72) u84 84) u90 90),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5316 u84 84) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2662,Z5764,Z2662,Z2662⟩⟩,⟨⟨Z342,Z4107,(R Z7440 u118 118),Z342⟩,⟨Z1183,(R Z4869 u72 72),Z1183,Z1183⟩,⟨Z1943,Z5424,Z1943,Z1943⟩,⟨(R u126 (R u122 Z2984 122) 126),(R Z6769 u16 16),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4386,(R Z7599 u94 94),(R Z586 u16 16)⟩,⟨Z1318,(R Z4981 u90 90),Z1318,Z1318⟩,⟨Z2089,(R Z5516 u90 90),Z2089,Z2089⟩,⟨Z3432,(R Z6874 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4566,(R Z7779 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1468,Z5215,Z1468,Z1468⟩,⟨Z2435,(R Z5629 u90 90),Z2435,Z2435⟩,⟨Z3654,Z7118,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z160,(R Z3984 u72 72),(R Z7338 u16 16),Z160⟩,⟨Z1108,(R Z4804 u72 72),Z1108,Z1108⟩,⟨Z1780,(R Z5336 u84 84),Z1780,Z1780⟩,⟨(R Z2756 u62 62),Z5793,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z365,Z4224,(R Z7464 u118 118),Z365⟩,⟨Z1201,(R Z4895 u72 72),Z1201,Z1201⟩,⟨(R (R (R Z1994 u101 101) u110 110) u118 118),Z5444,(R (R (R Z1994 u101 101) u110 110) u118 118),(R (R (R Z1994 u101 101) u110 110) u118 118)⟩,⟨(R u122 Z3082 122),Z6793,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z608,(R Z4432 u90 90),(R Z7652 u94 94),Z608⟩,⟨Z1389,(R Z5006 u93 93),Z1389,Z1389⟩,⟨(R u122 Z2201 122),Z5544,(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨Z3496,Z6936,Z3496,Z3496⟩⟩,⟨⟨(R Z934 u90 90),Z4611,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u63 Z1576 63),(R Z5237 u90 90),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2506 113),Z5665,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3707,(R Z7148 u118 118),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R Z7176 u16 16),(R u1 Z5 1)⟩,⟨Z960,Z4632,Z960,Z960⟩,⟨Z1583,(R Z5242 u90 90),Z1583,Z1583⟩,⟨(R u113 Z2520 113),Z5681,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z165,(R (R Z4000 u72 72) u90 90),(R Z7348 u16 16),Z165⟩,⟨Z1113,(R Z4809 u72 72),Z1113,Z1113⟩,⟨(R u43 Z1802 43),(R (R Z5344 u84 84) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u63 Z2801 63),Z5803,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z376,Z4236,(R Z7479 u118 118),Z376⟩,⟨Z1207,(R Z4924 u90 90),Z1207,Z1207⟩,⟨(R Z2017 u47 47),(R Z5454 u93 93),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z3098,Z6800,Z3098,Z3098⟩⟩,⟨⟨Z613,(R Z4446 u90 90),(R Z7657 u94 94),Z613⟩,⟨Z1394,Z5013,Z1394,Z1394⟩,⟨(R u43 Z2216 43),Z5554,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3505,(R Z6950 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7218 u94 94),(R u65 Z31 65)⟩,⟨Z996,Z4712,Z996,Z996⟩,⟨(R (R Z1622 u93 93) u127 127),Z5270,(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨(R u49 Z2576 49),(R Z5718 u93 93),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,(R Z4034 u72 72),Z7399,Z247⟩,⟨Z1153,(R (R Z4829 u72 72) u90 90),Z1153,Z1153⟩,⟨Z1859,(R Z5374 u84 84),Z1859,Z1859⟩,⟨Z2843,Z5840,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z486 78),(R Z4298 u84 84),(R Z7522 u94 94),(R u78 Z486 78)⟩,⟨Z1227,(R Z4943 u84 84),Z1227,Z1227⟩,⟨Z2052,Z5474,Z2052,Z2052⟩,⟨Z3318,(R Z6825 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4496,(R (R Z7701 u94 94) u118 118),(R (R Z747 u16 16) u47 47)⟩,⟨Z1417,Z5037,Z1417,Z1417⟩,⟨(R u43 Z2246 43),(R Z5588 u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3569,(R Z7012 u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,Z7266,(R u65 Z66 65)⟩,⟨Z1042,(R (R Z4771 u72 72) u90 90),Z1042,Z1042⟩,⟨Z1668,Z5292,Z1668,Z1668⟩,⟨Z2643,(R Z5744 u93 93),Z2643,Z2643⟩⟩,⟨⟨Z305,(R Z4080 u93 93),Z7424,Z305⟩,⟨Z1172,(R (R Z4854 u72 72) u93 93),Z1172,Z1172⟩,⟨Z1881,(R Z5403 u84 84),Z1881,Z1881⟩,⟨Z2873,(R Z6739 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z548 107),Z4354,Z7567,(R u107 Z548 107)⟩,⟨(R (R Z1301 u90 90) u93 93),Z4962,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2068,Z5496,Z2068,Z2068⟩,⟨Z3373,Z6856,Z3373,Z3373⟩⟩,⟨⟨Z810,(R Z4540 u93 93),Z7754,Z810⟩,⟨Z1437,(R Z5200 u84 84),Z1437,Z1437⟩,⟨(R u107 Z2278 107),(R Z5613 u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3615,Z7087,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R Z7312 u16 16),(R u65 Z126 65)⟩,⟨Z1097,(R (R Z4791 u72 72) u84 84),Z1097,Z1097⟩,⟨Z1749,(R Z5322 u84 84),Z1749,Z1749⟩,⟨(R Z2676 u84 84),Z5771,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4202 u90 90),Z7448,(R Z347 u72 72)⟩,⟨Z1188,(R Z4876 u72 72),Z1188,Z1188⟩,⟨Z1959,(R Z5431 u90 90),Z1959,Z1959⟩,⟨(R u43 Z3009 43),(R Z6774 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4398,Z7607,(R Z591 u16 16)⟩,⟨Z1360,(R Z4987 u90 90),Z1360,Z1360⟩,⟨(R Z2100 u72 72),Z5526,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z3439,Z6895,Z3439,Z3439⟩⟩,⟨⟨Z894,Z4576,(R Z7788 u94 94),Z894⟩,⟨(R Z1492 u61 61),(R Z5222 u90 90),(R Z1492 u61 61),(R Z1492 u61 61)⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z5638 u90 90),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,⟨Z3672,Z7129,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z7180 u16 16),(R u65 Z19 65)⟩,⟨Z982,Z4652,Z982,Z982⟩,⟨(R u63 Z1587 63),Z5248,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u49 Z2525 49),Z5693,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4008 u72 72) u93 93),(R (R Z7362 u16 16) u94 94),(R Z189 u72 72)⟩,⟨Z1124,(R (R Z4815 u72 72) u93 93),Z1124,Z1124⟩,⟨(R u107 Z1827 107),(R (R Z5349 u84 84) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2819,Z5811,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R Z7492 u94 94),(R u1 Z414 1)⟩,⟨Z1213,Z4929,Z1213,Z1213⟩,⟨(R Z2022 u47 47),(R Z5458 u93 93),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6806,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z617,(R Z4456 u90 90),Z7675,Z617⟩,⟨Z1399,Z5017,Z1399,Z1399⟩,⟨(R (R u43 Z2225 43) u47 47),Z5561,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3519,(R Z6967 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7238,(R u1 Z36 1)⟩,⟨Z1000,(R (R Z4738 u72 72) u90 90),Z1000,Z1000⟩,⟨Z1627,Z5274,Z1627,Z1627⟩,⟨(R u113 Z2603 113),(R Z5722 u93 93),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z270,(R Z4040 u72 72),Z7405,Z270⟩,⟨Z1157,(R (R Z4833 u72 72) u90 90),Z1157,Z1157⟩,⟨Z1866,(R Z5378 u84 84),Z1866,Z1866⟩,⟨Z2847,Z5854,Z2847,Z2847⟩⟩,⟨⟨Z500,Z4324,(R Z7527 u118 118),Z500⟩,⟨Z1242,(R Z4948 u84 84),Z1242,Z1242⟩,⟨Z2056,Z5478,Z2056,Z2056⟩,⟨Z3325,(R Z6839 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z755,(R Z4516 u93 93),Z7707,Z755⟩,⟨Z1423,Z5043,Z1423,Z1423⟩,⟨(R u43 Z2250 43),(R Z5595 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3578,(R Z7044 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7296 u16 16),(R u65 Z70 65)⟩,⟨Z1064,(R Z4776 u72 72),Z1064,Z1064⟩,⟨(R (R Z1675 u94 94) u128 128),Z5300,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2648,Z5755,Z2648,Z2648⟩⟩,⟨⟨Z315,Z4092,Z7429,Z315⟩,⟨Z1176,(R Z4860 u72 72),Z1176,Z1176⟩,⟨Z1885,(R Z5412 u84 84),Z1885,Z1885⟩,⟨(R (R Z2888 u118 118) u128 128),Z6756,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4370 u90 90),(R Z7579 u94 94),(R u107 Z557 107)⟩,⟨(R (R Z1306 u93 93) u121 121),(R Z4968 u93 93),(R (R Z1306 u93 93) u121 121),(R (R Z1306 u93 93) u121 121)⟩,⟨Z2077,(R Z5509 u90 90),Z2077,Z2077⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z819 78),Z4554,(R Z7770 u94 94),(R u78 Z819 78)⟩,⟨Z1458,Z5208,Z1458,Z1458⟩,⟨(R u45 Z2306 45),(R Z5620 u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3620,(R Z7098 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3888,(R (R Z7323 u16 16) u94 94),Z139⟩,⟨Z1101,(R (R Z4795 u72 72) u84 84),Z1101,Z1101⟩,⟨Z1768,(R Z5328 u84 84),Z1768,Z1768⟩,⟨(R Z2680 u84 84),Z5779,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z351 u72 72),(R Z4210 u93 93),(R Z7454 u94 94),(R Z351 u72 72)⟩,⟨Z1192,(R Z4884 u72 72),Z1192,Z1192⟩,⟨Z1966,(R Z5435 u90 90),Z1966,Z1966⟩,⟨(R u107 Z3045 107),Z6783,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z596,Z4406,(R Z7634 u94 94),Z596⟩,⟨Z1366,Z4997,Z1366,Z1366⟩,⟨Z2155,(R Z5532 u93 93),Z2155,Z2155⟩,⟨Z3464,(R Z6922 u16 16),Z3464,Z3464⟩⟩,⟨⟨Z906,Z4596,Z7803,Z906⟩,⟨Z1530,Z5226,Z1530,Z1530⟩,⟨(R u49 Z2491 49),(R Z5644 u90 90),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3680,(R Z7138 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7192,(R u65 Z23 65)⟩,⟨(R Z986 u84 84),Z4676,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u63 Z1591 63),(R Z5258 u93 93),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2532 49),Z5702,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4012 u72 72),(R (R (R Z7366 u16 16) u94 94) u118 118),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z4819 u72 72),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1837,(R Z5359 u84 84),Z1837,Z1837⟩,⟨(R (R Z2834 u117 117) u127 127),Z5820,(R (R Z2834 u117 117) u127 127),(R (R Z2834 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z4268 u84 84),Z7502,(R (R Z455 u77 77) u105 105)⟩,⟨Z1218,Z4933,Z1218,Z1218⟩,⟨(R (R Z2043 u101 101) u111 111),Z5464,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6812,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4472 u93 93),(R Z7688 u94 94),(R u78 Z708 78)⟩,⟨Z1409,Z5024,Z1409,Z1409⟩,⟨(R u107 Z2238 107),Z5569,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3536,Z6995,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7248 u94 94),(R u1 Z42 1)⟩,⟨Z1004,(R Z4743 u72 72),Z1004,Z1004⟩,⟨(R u64 Z1634 64),Z5280,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2613 113),(R Z5729 u93 93),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4062,Z7411,(R u78 Z281 78)⟩,⟨Z1161,(R Z4839 u72 72),Z1161,Z1161⟩,⟨Z1873,(R Z5385 u84 84),Z1873,Z1873⟩,⟨(R u64 Z2851 64),(R Z6533 u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4332,(R Z7534 u94 94),(R u43 Z519 43)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4954,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2060,Z5484,Z2060,Z2060⟩,⟨Z3337,Z6843,Z3337,Z3337⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z4524 u93 93),(R Z7723 u118 118),(R (R Z773 u77 77) u111 111)⟩,⟨Z1427,Z5051,Z1427,Z1427⟩,⟨(R u107 Z2270 107),(R (R Z5603 u90 90) u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3589,(R Z7062 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R Z7300 u16 16),(R u1 Z91 1)⟩,⟨Z1071,(R Z4781 u72 72),Z1071,Z1071⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5313 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2654,Z5761,Z2654,Z2654⟩⟩,⟨⟨Z323,Z4104,Z7436,Z323⟩,⟨Z1180,(R Z4864 u72 72),Z1180,Z1180⟩,⟨Z1889,Z5421,Z1889,Z1889⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z6766 u16 16),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z567,(R Z4380 u93 93),(R Z7593 u118 118),Z567⟩,⟨Z1312,Z4974,Z1312,Z1312⟩,⟨Z2083,(R Z5513 u90 90),Z2083,Z2083⟩,⟨Z3394,Z6869,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4560,(R Z7776 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1464 u84 84),Z5212,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2330 45),(R Z5626 u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3641,Z7108,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,(R Z3976 u72 72),(R Z7333 u16 16),Z156⟩,⟨Z1105,(R Z4801 u72 72),Z1105,Z1105⟩,⟨Z1774,(R Z5333 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2694 49),Z5790,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z359,Z4218,(R Z7458 u94 94),Z359⟩,⟨Z1198,(R Z4890 u72 72),Z1198,Z1198⟩,⟨(R (R (R Z1990 u101 101) u110 110) u118 118),(R Z5439 u90 90),(R (R (R Z1990 u101 101) u110 110) u118 118),(R (R (R Z1990 u101 101) u110 110) u118 118)⟩,⟨(R u64 Z3070 64),Z6788,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z603,(R (R Z4426 u90 90) u93 93),Z7644,Z603⟩,⟨Z1385,(R Z5003 u93 93),Z1385,Z1385⟩,⟨(R Z2178 u58 58),(R Z5539 u93 93),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3489,Z6932,Z3489,Z3489⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z4608,(R Z7812 u118 118),(R (R Z931 u84 84) u90 90)⟩,⟨Z1572,Z5232,Z1572,Z1572⟩,⟨(R u49 Z2499 49),(R Z5659 u93 93),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3688,(R Z7142 u94 94),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7198 u118 118),(R u65 Z27 65)⟩,⟨Z992,Z4696,Z992,Z992⟩,⟨Z1606,(R Z5264 u93 93),Z1606,Z1606⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z5711 u93 93),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4026 u72 72),(R (R Z7373 u16 16) u118 118),(R u1 Z206 1)⟩,⟨Z1148,(R Z4823 u72 72),Z1148,Z1148⟩,⟨Z1849,(R (R Z5368 u84 84) u93 93),Z1849,Z1849⟩,⟨(R (R Z2839 u117 117) u127 127),Z5828,(R (R Z2839 u117 117) u127 127),(R (R Z2839 u117 117) u127 127)⟩⟩,⟨⟨Z469,(R Z4280 u84 84),Z7509,Z469⟩,⟨Z1222,(R (R Z4939 u84 84) u90 90),Z1222,Z1222⟩,⟨(R (R Z2048 u101 101) u111 111),Z5468,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R u64 Z3282 64),(R Z6820 u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4484,(R Z7693 u118 118),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1413,Z5031,Z1413,Z1413⟩,⟨Z2242,Z5577,Z2242,Z2242⟩,⟨Z3547,(R Z7004 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R Z7258 u94 94),(R u65 Z62 65)⟩,⟨Z1008,(R Z4747 u72 72),Z1008,Z1008⟩,⟨(R Z1646 u16 16),Z5286,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2626,(R Z5738 u93 93),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z293 78),(R Z4070 u90 90),Z7415,(R u78 Z293 78)⟩,⟨Z1165,(R Z4846 u72 72),Z1165,Z1165⟩,⟨Z1877,(R Z5392 u84 84),Z1877,Z1877⟩,⟨(R u64 Z2857 64),(R Z6727 u118 118),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4349,Z7541,(R u43 Z531 43)⟩,⟨Z1275,Z4958,Z1275,Z1275⟩,⟨Z2064,Z5490,Z2064,Z2064⟩,⟨Z3353,(R Z6850 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z804 78),(R Z4532 u93 93),(R Z7736 u94 94),(R u78 Z804 78)⟩,⟨Z1431,(R Z5196 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2274 107),(R Z5609 u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3601,Z7076,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R Z7308 u16 16),(R u65 Z116 65)⟩,⟨(R (R Z1093 u93 93) u117 117),(R (R Z4787 u72 72) u84 84),(R (R Z1093 u93 93) u117 117),(R (R Z1093 u93 93) u117 117)⟩,⟨Z1731,(R Z5317 u84 84),Z1731,Z1731⟩,⟨Z2666,Z5765,Z2666,Z2666⟩⟩,⟨⟨Z343,Z4108,Z7441,Z343⟩,⟨Z1184,(R Z4870 u72 72),Z1184,Z1184⟩,⟨Z1949,Z5425,Z1949,Z1949⟩,⟨(R u126 (R u122 Z2989 122) 126),(R (R Z6770 u16 16) u94 94),(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4388,(R Z7600 u94 94),(R Z587 u16 16)⟩,⟨Z1319,(R Z4983 u90 90),Z1319,Z1319⟩,⟨Z2092,(R Z5517 u90 90),Z2092,Z2092⟩,⟨Z3433,Z6875,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R Z7782 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1471,Z5216,Z1471,Z1471⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5632 u90 90),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3656,(R Z7119 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,(R Z3994 u72 72),(R (R Z7339 u16 16) u118 118),Z161⟩,⟨Z1109,(R Z4805 u72 72),Z1109,Z1109⟩,⟨Z1781,(R Z5337 u84 84),Z1781,Z1781⟩,⟨Z2757,Z5796,Z2757,Z2757⟩⟩,⟨⟨Z366,Z4228,Z7468,Z366⟩,⟨Z1202,(R Z4898 u72 72),Z1202,Z1202⟩,⟨(R (R Z1995 u110 110) u118 118),Z5448,(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨Z3087,Z6794,Z3087,Z3087⟩⟩,⟨⟨Z609,(R Z4434 u90 90),(R Z7653 u94 94),Z609⟩,⟨Z1390,(R Z5007 u93 93),Z1390,Z1390⟩,⟨(R (R Z2203 u105 105) u110 110),Z5546,(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,⟨Z3498,(R Z6937 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z941,Z4612,Z941,Z941⟩,⟨Z1578,(R Z5238 u90 90),Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z5667,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3708,Z7149,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R Z7177 u16 16),(R u1 Z8 1)⟩,⟨Z962,Z4634,Z962,Z962⟩,⟨Z1584,(R Z5243 u90 90),Z1584,Z1584⟩,⟨(R (R (R u113 Z2521 113) u117 117) u121 121),Z5683,(R (R (R u113 Z2521 113) u117 117) u121 121),(R (R (R u113 Z2521 113) u117 117) u121 121)⟩⟩,⟨⟨Z176,(R Z4004 u72 72),(R (R Z7349 u16 16) u118 118),Z176⟩,⟨Z1114,(R Z4810 u72 72),Z1114,Z1114⟩,⟨(R u107 Z1815 107),(R (R Z5345 u84 84) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u63 Z2804 63),Z5804,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z377 u16 16),Z4238,Z7480,(R Z377 u16 16)⟩,⟨Z1209,(R Z4926 u93 93),Z1209,Z1209⟩,⟨(R Z2018 u47 47),(R Z5455 u93 93),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z3103 u128 128),Z6801,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z614,(R Z4450 u90 90),Z7661,Z614⟩,⟨Z1395,Z5014,Z1395,Z1395⟩,⟨(R u43 Z2222 43),Z5555,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3506,Z6959,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7227,(R u65 Z32 65)⟩,⟨Z997,(R Z4734 u72 72),Z997,Z997⟩,⟨(R (R Z1624 u93 93) u127 127),Z5271,(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨(R u49 Z2579 49),(R Z5719 u93 93),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,(R Z4035 u72 72),Z7401,Z263⟩,⟨Z1154,(R (R Z4830 u72 72) u90 90),Z1154,Z1154⟩,⟨Z1862,(R Z5375 u84 84),Z1862,Z1862⟩,⟨Z2844,Z5843,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z492 78),(R Z4300 u84 84),Z7523,(R u78 Z492 78)⟩,⟨Z1229,(R Z4944 u84 84),Z1229,Z1229⟩,⟨Z2053,Z5475,Z2053,Z2053⟩,⟨Z3319,Z6829,Z3319,Z3319⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4498,(R Z7702 u94 94),(R (R Z748 u16 16) u47 47)⟩,⟨Z1419,Z5038,Z1419,Z1419⟩,⟨(R u43 Z2247 43),(R Z5590 u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3572,Z7013,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7293 u16 16),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z4773 u72 72) u93 93),Z1044,Z1044⟩,⟨(R Z1672 u94 94),Z5295,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2645,(R Z5747 u93 93),Z2645,Z2645⟩⟩,⟨⟨Z308,Z4082,(R Z7425 u94 94),Z308⟩,⟨Z1173,(R (R Z4855 u72 72) u93 93),Z1173,Z1173⟩,⟨Z1882,(R Z5404 u84 84),Z1882,Z1882⟩,⟨Z2876,Z6742,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z551 107),Z4356,(R Z7569 u94 94),(R u107 Z551 107)⟩,⟨(R (R (R Z1302 u90 90) u93 93) u121 121),Z4963,(R (R (R Z1302 u90 90) u93 93) u121 121),(R (R (R Z1302 u90 90) u93 93) u121 121)⟩,⟨Z2069,Z5499,Z2069,Z2069⟩,⟨Z3375,Z6857,Z3375,Z3375⟩⟩,⟨⟨Z813,(R Z4542 u93 93),(R Z7755 u118 118),Z813⟩,⟨Z1445,(R Z5203 u84 84),Z1445,Z1445⟩,⟨Z2294,(R Z5614 u90 90),Z2294,Z2294⟩,⟨Z3616,Z7092,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R Z7320 u16 16),(R u65 Z127 65)⟩,⟨Z1098,(R (R Z4792 u72 72) u84 84),Z1098,Z1098⟩,⟨Z1754,(R Z5323 u84 84),Z1754,Z1754⟩,⟨(R Z2677 u84 84),Z5774,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4204 u90 90),(R Z7449 u118 118),(R Z348 u72 72)⟩,⟨Z1189,(R Z4878 u72 72),Z1189,Z1189⟩,⟨Z1960,(R (R Z5432 u90 90) u93 93),Z1960,Z1960⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6779,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z592,Z4400,(R Z7608 u118 118),Z592⟩,⟨Z1361,(R Z4988 u90 90),Z1361,Z1361⟩,⟨(R Z2101 u72 72),Z5527,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z3460,(R Z6897 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z898,Z4578,(R (R Z7791 u94 94) u118 118),Z898⟩,⟨Z1520,Z5223,Z1520,Z1520⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z5639 u90 90),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,⟨Z3674,Z7131,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z7183 u16 16),(R u65 Z20 65)⟩,⟨(R Z983 u84 84),Z4656,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u63 Z1588 63),Z5253,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2526 49),Z5694,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4009 u72 72),(R (R Z7363 u16 16) u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨Z1127,(R Z4816 u72 72),Z1127,Z1127⟩,⟨(R u107 Z1828 107),(R (R Z5352 u84 84) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2820,Z5817,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u84 84),Z7495,(R u65 Z434 65)⟩,⟨Z1215,Z4930,Z1215,Z1215⟩,⟨Z2029,(R Z5459 u93 93),Z2029,Z2029⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z6809 u94 94),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4458 u90 90),(R Z7678 u118 118),(R u45 Z634 45)⟩,⟨Z1401,Z5018,Z1401,Z1401⟩,⟨(R u107 Z2228 107),Z5562,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3521,(R Z6973 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R Z7239 u94 94),(R u1 Z38 1)⟩,⟨Z1001,(R (R Z4740 u72 72) u93 93),Z1001,Z1001⟩,⟨(R u64 Z1629 64),Z5277,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2604 113),(R Z5726 u93 93),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4054,Z7406,(R Z271 u14 14)⟩,⟨Z1158,(R (R Z4834 u72 72) u90 90),Z1158,Z1158⟩,⟨Z1867,(R Z5379 u84 84),Z1867,Z1867⟩,⟨(R u64 Z2848 64),Z5857,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4326 u93 93),(R Z7531 u94 94),(R u78 Z503 78)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4949 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2057,Z5481,Z2057,Z2057⟩,⟨Z3327,Z6840,Z3327,Z3327⟩⟩,⟨⟨Z758,(R Z4518 u93 93),(R Z7708 u118 118),Z758⟩,⟨Z1424,Z5044,Z1424,Z1424⟩,⟨(R u43 Z2251 43),(R (R Z5598 u90 90) u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3579,(R Z7058 u16 16),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7297 u16 16),(R u65 Z71 65)⟩,⟨Z1065,(R Z4778 u72 72),Z1065,Z1065⟩,⟨(R Z1676 u128 128),Z5303,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨Z2650,Z5756,Z2650,Z2650⟩⟩,⟨⟨Z318,Z4094,(R Z7430 u118 118),Z318⟩,⟨Z1177,(R Z4861 u72 72),Z1177,Z1177⟩,⟨Z1886,(R Z5418 u90 90),Z1886,Z1886⟩,⟨(R Z2889 u118 118),Z6758,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u107 Z558 107),Z4374,Z7580,(R u107 Z558 107)⟩,⟨Z1308,Z4970,Z1308,Z1308⟩,⟨Z2078,(R (R Z5510 u90 90) u93 93),Z2078,Z2078⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨Z822,Z4555,(R Z7771 u94 94),Z822⟩,⟨(R (R Z1460 u84 84) u90 90),(R Z5209 u90 90),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u45 Z2308 45),(R Z5621 u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3633,Z7099,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3958,(R Z7324 u16 16),Z141⟩,⟨Z1102,(R (R Z4796 u72 72) u84 84),Z1102,Z1102⟩,⟨Z1769,(R (R Z5329 u84 84) u93 93),Z1769,Z1769⟩,⟨(R u49 Z2682 49),Z5780,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,(R Z4212 u93 93),(R Z7455 u94 94),Z354⟩,⟨Z1193,(R Z4885 u72 72),Z1193,Z1193⟩,⟨Z1967,(R Z5436 u90 90),Z1967,Z1967⟩,⟨(R (R Z3047 u121 121) u127 127),(R Z6784 u94 94),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨Z597,Z4408,Z7637,Z597⟩,⟨Z1371,Z4998,Z1371,Z1371⟩,⟨Z2173,(R Z5536 u93 93),Z2173,Z2173⟩,⟨Z3465,(R (R Z6923 u16 16) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z907,Z4598,Z7805,Z907⟩,⟨(R Z1540 u14 14),Z5227,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u49 Z2492 49),(R Z5647 u90 90),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3682,(R Z7139 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7193 u94 94),(R u65 Z24 65)⟩,⟨Z988,Z4680,Z988,Z988⟩,⟨(R u63 Z1592 63),(R Z5259 u93 93),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z5708 u93 93),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z194,(R Z4020 u72 72),(R (R Z7367 u16 16) u94 94),Z194⟩,⟨(R (R Z1145 u94 94) u118 118),(R Z4820 u72 72),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1840,(R Z5360 u84 84),Z1840,Z1840⟩,⟨(R (R Z2835 u117 117) u127 127),Z5823,(R (R Z2835 u117 117) u127 127),(R (R Z2835 u117 117) u127 127)⟩⟩,⟨⟨Z459,(R (R Z4270 u84 84) u93 93),(R Z7503 u94 94),Z459⟩,⟨Z1219,Z4934,Z1219,Z1219⟩,⟨(R (R Z2044 u101 101) u111 111),Z5465,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6813,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4474,Z7689,(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1410,Z5025,Z1410,Z1410⟩,⟨(R u107 Z2239 107),Z5572,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3540,(R Z6997 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,Z7249,(R u1 Z43 1)⟩,⟨Z1005,(R Z4744 u72 72),Z1005,Z1005⟩,⟨(R u64 Z1638 64),Z5281,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2614 113),(R Z5732 u93 93),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z282 78),Z4064,Z7412,(R u78 Z282 78)⟩,⟨Z1162,(R Z4843 u72 72),Z1162,Z1162⟩,⟨Z1874,(R Z5386 u84 84),Z1874,Z1874⟩,⟨Z2852,Z6716,Z2852,Z2852⟩⟩,⟨⟨(R u43 Z522 43),Z4334,(R (R Z7535 u94 94) u118 118),(R u43 Z522 43)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4955 u93 93),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2061,Z5485,Z2061,Z2061⟩,⟨Z3339,(R Z6844 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R Z4526 u93 93),(R Z7733 u94 94),(R (R Z774 u77 77) u111 111)⟩,⟨Z1428,(R Z5193 u84 84),Z1428,Z1428⟩,⟨(R u107 Z2271 107),(R (R Z5604 u90 90) u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3591,(R Z7065 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R Z7301 u16 16),(R u1 Z100 1)⟩,⟨(R Z1089 u93 93),(R (R Z4784 u72 72) u84 84),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5314 u84 84) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2659,Z5762,Z2659,Z2659⟩⟩,⟨⟨Z340,Z4105,Z7437,Z340⟩,⟨Z1181,(R Z4865 u72 72),Z1181,Z1181⟩,⟨(R u45 Z1892 45),Z5422,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2916 u58 58) u61 61),(R Z6767 u16 16),(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨Z568,Z4382,(R Z7597 u94 94),Z568⟩,⟨Z1313,Z4975,Z1313,Z1313⟩,⟨Z2086,(R Z5514 u90 90),Z2086,Z2086⟩,⟨Z3395,(R Z6870 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4562,(R Z7777 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1465 u84 84) u90 90),Z5213,(R (R Z1465 u84 84) u90 90),(R (R Z1465 u84 84) u90 90)⟩,⟨(R u45 Z2331 45),(R Z5627 u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3652,(R Z7109 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z158,(R Z3982 u72 72),(R (R Z7334 u16 16) u94 94),Z158⟩,⟨Z1106,(R (R Z4802 u72 72) u93 93),Z1106,Z1106⟩,⟨Z1778,(R Z5334 u84 84),Z1778,Z1778⟩,⟨Z2750,Z5791,Z2750,Z2750⟩⟩,⟨⟨Z360,Z4220,Z7462,Z360⟩,⟨Z1199,(R Z4891 u72 72),Z1199,Z1199⟩,⟨(R (R Z1991 u101 101) u110 110),(R Z5440 u90 90),(R (R Z1991 u101 101) u110 110),(R (R Z1991 u101 101) u110 110)⟩,⟨(R Z3076 u58 58),(R Z6789 u118 118),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z605,(R (R Z4428 u90 90) u93 93),Z7646,Z605⟩,⟨Z1387,(R Z5004 u93 93),Z1387,Z1387⟩,⟨(R Z2179 u58 58),Z5542,(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨Z3491,Z6933,Z3491,Z3491⟩⟩,⟨⟨(R Z932 u84 84),Z4609,(R Z7819 u118 118),(R Z932 u84 84)⟩,⟨Z1573,(R Z5235 u90 90),Z1573,Z1573⟩,⟨(R u49 Z2502 49),(R Z5660 u93 93),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3690,Z7145,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,Z7204,(R u65 Z28 65)⟩,⟨Z993,Z4700,Z993,Z993⟩,⟨Z1615,(R Z5265 u93 93),Z1615,Z1615⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z5712 u93 93),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4028 u72 72),(R Z7374 u16 16),(R u65 Z221 65)⟩,⟨Z1149,(R (R Z4826 u72 72) u90 90),Z1149,Z1149⟩,⟨Z1850,(R (R Z5369 u84 84) u93 93),Z1850,Z1850⟩,⟨Z2840,Z5829,Z2840,Z2840⟩⟩,⟨⟨Z473,(R Z4288 u84 84),Z7512,Z473⟩,⟨Z1223,(R Z4940 u84 84),Z1223,Z1223⟩,⟨Z2049,Z5469,Z2049,Z2049⟩,⟨(R u64 Z3284 64),Z6822,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4488,Z7694,(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1414,Z5032,Z1414,Z1414⟩,⟨(R u43 Z2243 43),Z5578,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3551,(R (R Z7005 u94 94) u118 118),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z7259 u94 94),(R u65 Z63 65)⟩,⟨Z1009,(R Z4748 u72 72),Z1009,Z1009⟩,⟨Z1656,Z5287,Z1656,Z1656⟩,⟨Z2628,(R Z5739 u93 93),Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z4074,Z7418,(R Z296 u72 72)⟩,⟨Z1166,(R (R Z4849 u72 72) u93 93),Z1166,Z1166⟩,⟨Z1878,(R Z5393 u84 84),Z1878,Z1878⟩,⟨(R u64 Z2858 64),(R Z6732 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4350,Z7552,(R u107 Z542 107)⟩,⟨Z1276,Z4959,Z1276,Z1276⟩,⟨Z2065,Z5491,Z2065,Z2065⟩,⟨Z3357,(R Z6851 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z806 78),(R Z4534 u93 93),(R (R Z7737 u94 94) u118 118),(R u78 Z806 78)⟩,⟨Z1432,(R (R Z5197 u84 84) u93 93),Z1432,Z1432⟩,⟨(R u107 Z2275 107),(R Z5610 u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3604,(R Z7078 u118 118),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R Z7309 u16 16),(R u65 Z117 65)⟩,⟨(R (R Z1094 u93 93) u117 117),(R (R (R Z4788 u72 72) u84 84) u93 93),(R (R Z1094 u93 93) u117 117),(R (R Z1094 u93 93) u117 117)⟩,⟨Z1742,(R Z5318 u84 84),Z1742,Z1742⟩,⟨Z2668,Z5768,Z2668,Z2668⟩⟩,⟨⟨Z344,Z4110,(R Z7444 u94 94),Z344⟩,⟨Z1185,(R Z4871 u72 72),Z1185,Z1185⟩,⟨Z1950,Z5426,Z1950,Z1950⟩,⟨(R u122 (R (R Z2996 u90 90) u121 121) 122),(R Z6771 u16 16),(R u122 (R (R Z2996 u90 90) u121 121) 122),(R u122 (R (R Z2996 u90 90) u121 121) 122)⟩⟩,⟨⟨(R Z588 u16 16),Z4390,(R (R Z7601 u94 94) u118 118),(R Z588 u16 16)⟩,⟨Z1321,(R Z4984 u90 90),Z1321,Z1321⟩,⟨(R Z2097 u72 72),(R Z5518 u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z3434,(R Z6878 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4570,(R (R Z7783 u94 94) u118 118),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1477,Z5217,Z1477,Z1477⟩,⟨Z2479,(R Z5633 u90 90),Z2479,Z2479⟩,⟨Z3660,Z7120,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z162,(R Z3996 u72 72),(R Z7343 u16 16),Z162⟩,⟨Z1110,(R Z4806 u72 72),Z1110,Z1110⟩,⟨Z1782,(R (R (R Z5341 u84 84) u90 90) u93 93),Z1782,Z1782⟩,⟨Z2787,Z5797,Z2787,Z2787⟩⟩,⟨⟨Z369,Z4230,Z7474,Z369⟩,⟨Z1203,(R Z4921 u84 84),Z1203,Z1203⟩,⟨Z1996,Z5449,Z1996,Z1996⟩,⟨(R u122 Z3092 122),Z6796,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z610,(R Z4438 u90 90),(R Z7654 u94 94),Z610⟩,⟨Z1391,(R Z5008 u93 93),Z1391,Z1391⟩,⟨(R u43 Z2210 43),Z5547,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3500,Z6938,Z3500,Z3500⟩⟩,⟨⟨Z957,Z4624,Z957,Z957⟩,⟨(R u63 Z1579 63),(R Z5239 u90 90),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2510 113),Z5668,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3710,Z7152,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37100 ok37100)
